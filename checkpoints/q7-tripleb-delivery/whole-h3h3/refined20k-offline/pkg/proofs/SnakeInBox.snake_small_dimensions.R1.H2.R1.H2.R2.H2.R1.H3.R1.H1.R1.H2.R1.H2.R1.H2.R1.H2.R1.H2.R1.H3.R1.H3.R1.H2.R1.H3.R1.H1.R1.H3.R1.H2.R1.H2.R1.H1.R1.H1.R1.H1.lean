import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822c457831)) (.fork (leaf 0x1ae17c2b817) (leaf 0xb6565234))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d85d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346584d)) (.fork (leaf 0x1d21e434867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3945686d)) (.fork (leaf 0x12e25449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d44a835)) (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ce31c53867)) (.fork (leaf 0x19623445883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac3284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722644b889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2b45288d) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b819) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x20220438841) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61bc35863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d439855) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde1ac33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842e859) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11318d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1131c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1be36c6b8d3)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c456831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f87d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432849) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1ba2744681d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a2d45689d)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1131ef)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744688b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1cc33857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xc21642a819) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c69893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2402803004003004)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x18e31461883)) (.fork (leaf 0xd219422825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xce19431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239464869)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c434831) (leaf 0x105e04406))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16629451883) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b234464889)) (.fork (leaf 0xd219c32849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d2394718c5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822c4568a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea39452865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21c434865) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f460881)) (.fork (leaf 0x17a2844e81d) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1a625c49883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1e61dc39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43284d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xba1340e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x18622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61ac3182b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x73066)) (.fork (leaf 0x1be2844f88f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xea1b434865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x114195) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b45582b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021c437869) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62744d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1ee3cc738e3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x2022043e879) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61b435863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219431845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa25449815) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426849) (leaf 0x20238440861)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1be17c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f899) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ee39c6b8c7)) (leaf 0x1de2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de39c53867)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11620c05803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1d432845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x110197) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d432835) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1be35c4f897)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a433829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea394718a5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb4561234)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae15c23817) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021f43a86d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2844e895) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1c61ac33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1a625449883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742681d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19623c45883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422644a889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39857) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642b849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b635469893)) (.fork (leaf 0xf61bc3584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x6d05a)) (.fork (leaf 0x14227c4b88f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca19431845) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc568ab) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842c851) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ee37c6b857)) (.fork (leaf 0x108a0f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a232463889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce39471863)) (.fork (leaf 0x1021e43b875) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622b448831)) (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043f861) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234466891)) (.fork (leaf 0xde1b435863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x10c163) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc2b853)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1bc35867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844f89d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d88b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023846f8d9)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1da394668c5)) (.fork (leaf 0x1de2fc588af) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc5582b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14224446889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1662ac51883) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d81b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a432829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e460881)) (.fork (leaf 0x17a2744a81d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3703005c8b61682a04c038)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2444688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39857) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17e2ec578ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1161b3)) (.fork (leaf 0x1b21642b819) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2844f81f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0x12689c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2644b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762b45588b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c436831) (leaf 0x105603262))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e891) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433865) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x2022043c871) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61b43584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4e01c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1a432863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22a452889) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842f859) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a2744680d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4c821) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce19c23827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x2023846c8a1)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c63867)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba35462895)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4781f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10413f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13225c4a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1942a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619431823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61ec3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xf21a433849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ca38c52865)) (.fork (leaf 0x102a03) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xb5563234)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239452865)) (.fork (leaf 0x1021f43d83d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21a433849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2744d895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16625449883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19426845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfa1742a81d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3544a855)) (.fork (leaf 0x1da1b435865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22644b889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x20220430841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1ac3182b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5d03a)) (.fork (leaf 0x14227c4d897) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2744a815) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d439835) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842e821) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c48821) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce394718a3)) (.fork (leaf 0x106a0b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c456891)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043f879) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a432829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x20238460881)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x103163) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1101d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x116a2b)) (.fork (leaf 0xee1cc33837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1722d459835)) (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c53867)) (.fork (leaf 0x15224444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x640a813024043084)) (.fork (leaf 0x13e25c4781f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19631461883)) (.fork (leaf 0x1ca1a432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d432835) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762bc5588b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c428831) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x16629c51883) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d234464889)) (.fork (leaf 0xd219c32829) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e470881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a62cc49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a899)) (.fork (leaf 0xf61cc31853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2444688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c31827) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10f1b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c71867)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xf61ac2582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x79072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1a432825) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x115195) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1cc32835) (leaf 0x110619430))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23a472869)) (.fork (leaf 0x13e23c4580f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021c436851) (leaf 0x131832))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e891) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639471863)) (.fork (leaf 0x1021e42c839) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2022043e841) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3182b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x87)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219431825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744c895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd219c32863)) (.fork (leaf 0x1622a452889) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5989b)) (.fork (leaf 0x10aa13) (leaf 0x121892))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1bc3584f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ba36c668cb)) (leaf 0x15e2ac5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea2d459835)) (.fork (leaf 0xc21742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x114197) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2b45588d) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619431843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c64859)) (.fork (leaf 0xf61d439853) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0x12a824))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da39462865)) (.fork (leaf 0x1021f42e83d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1131ed)) (.fork (leaf 0x16625c49883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc217c2b84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1962ac45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21dc39837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635469853)) (.fork (leaf 0xf61bc3582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x72064)) (.fork (leaf 0x17e2844f897) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19431825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45588b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x122814))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4888f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e434859) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3cc728e3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c456831)) (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043f841) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x85)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1a432863) (leaf 0x12589a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1b235c2c857)) (.fork (leaf 0x1131a7) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5989b)) (.fork (leaf 0xfe17c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be3646b857)) (.fork (leaf 0xde1ac3384f) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e821) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x128820))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3946a8c5)) (leaf 0x17e2c45782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x16a2cc52835)) (.fork (leaf 0x105159) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15226444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1b432825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c62cc51883) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433849) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da39471865)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11a804)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822c456891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21e434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1822f45689d)) (.fork (leaf 0x1c61cc35863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x16a2644a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61ec39853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1141b9)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2744688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722d459895)) (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2844f81f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1a432845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a472869)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c434851) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xea1941a825)) (.fork (leaf 0x14227448821) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3a473867)) (.fork (leaf 0x2022043c861) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ae35469853)) (.fork (leaf 0xf61b43582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4f01e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822fc5789f)) (.fork (leaf 0xea19431845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea1cc32863)) (.fork (leaf 0x1d22c454889) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1021842f851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f891) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742a84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c53867)) (.fork (leaf 0x13623445883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1b435865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10f1cb)) (.fork (leaf 0xf21a433829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1422744d895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xb5d64234)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bea179c88b11262cda178c71b16390bbe4e489cd166d0b9e4b882e685db26cc4d68b3685d7052c4a582e792ea0632172c71f16390b86192817a85b71e444f7877885b32c843f68bc70fcd0b5e594848f164e2b8416742d58baa028411442d396f6210a168c5d50b250b3e4678a55141d0b3648c891d02f90b2e2c982c9876a0ecc0bd414b928e052c4a542c787020e1c0c542c59f8a3f520f4c1e91c0d0b0e0f48e04858307a470142b983d2380215bc1e91bfd06b60d68d22856706b469042b1835a347a157c1ad1a390aa60d68d1a836706cc68a42a58366344a151c1b31a210a7e0d98d0e852706cc68641bf837e33e2148c1bf19ed0a3e0df8cf484f306fc6794275837e33c2138c00b19d1099e0f58c9084cb07ac647426183d6323212fc1eb1915097607b8c6e83ab075462f424f83aa31720efc1df18a107e60ef8c4e836b31040fc81b51865092e0fc8c2e848b2c6c46e423596361ada0cdcb19033505fe58a817e811f2c54047405596320152115c9b71649089e4698b26844b1bcc43942239642157c594821b8f1e1faa107c7ef0f061f2a104c75f0ec22cda102cb27119a2954508420383261a5c492868c83e3386c1838e1c83d337ec0008dfc839b0784590403186b200c41b041cb8f962eb43e441c398ce1a8c63441bf99da065467741b39a12342c0cbc1970f262ca20cbc197164106c66928d27035f06fc3d48b20835b345c0d18d1881f3336466b8cab16d632b2005c00b19a63302005c20301f207ac64981c9190a07a463a81d518ca06c40d781b30386072c0d6800b1fa63f445fa400b8016300a0d6c1ad1821072e0e58c1a8387070c61441b3836630e20d7c1af189106c60e68c5681f307ac0e480f703aa077c6538ca9192e32446408c8318f231c462f8c5103e206d40d88c31186630b461080f9183d07c66208c3d03e1080e0f581c901ee32f465f8cab195a07ec6518c91190631bc6338b5518d107ee6568cab192a2d9464b41f983f230740c88c1e83f306c461041f18e622c7a0f5cc87033232220e4c0f703d231ca07bc1eb03e207240da81b11886311461e8c31186630b461080f7183d07c60ef8c5283d7075463041e983d2077c0e68c5483d3075463141df9896000c62641d598b2064c62d41cd835e072462341af836606bc61b41b3838606cc61341c38396070c60c41cb839607347e88fcf17e507360058c00839706b460741c9835e06d461a41af836606bc61241b3838606cc60b41c3838607247e78fcd17e107260058bfe838706b460641b5835e06c461141af836606bc60a41b3836606d47e68fcb17dd06d60058bfc836706b460541b1835e304c0d881b31f923f1c5f541b380162fe20d8c1ad180d06be0d781b11f963f245f641b180162fea0d7cc09035b2c64602400b962a2fda004c0091756002a0d5c0091752002a0d4c009174e002a0d3c009174a002a0d2c0091732002a003c00916fe002a002c005168e001a0d1c005168a001a0ccc0051686001a001c0051682001a000c001167e000a0cac001167a000a0c9c0011676000a0c8c0011672000a0c6cb1b162e2cca0c5cb19162a2cc20becb1716362cba0bdcb1516322cb20bcc00b162600220bbc00b162200220b8c00b161e00220b7c00b161a00220b6c00b161600220b5c00b161200220b4c00b160e00220b2caff0015054654c800a829f23c4003414d91de001a0a5c8ed000d05264748006828f239c003414591ca001a0a1c8e3000d050645e8002827f22e4001413d916e000a09dc8b3000504e64588002826f1e7400341358f32001a099c777000504c63b88002825f1b3c003412d8d9a001a095c6cb000d04a63648006824f1b1c00341258d8a001a091c6c3000d04863608006823f1afc003411d8d7a001a08dc68b000504663438002822f1a0c00141158cfa001a089c67b000d044633b8006821f19c4003410d8c8e000a085c645000503f6321800281f7190400140f98c7e000a07bc63d000503d6003863b000903ce0038639000903c60038637000903be00386350009039e00386330009038e003863100090386001862f0001037e001862d0001037600186290001036e00186270001035600186250001033e3068008819b181400440cb8bd60022064c5730011030e2b680088183159c00440bf88ce002205ec465001102e62308008816f117400440b5862e0012059c315000902c61898004815f0c4400240ad861a0012055c30b000902a61848004814f0b6400040a385ae000204fc2d500010276169800081330b3400440978592002204ac2c700110206160800880f706d4002407583620012039c1af000901c60d6800480df06a4002406d834e0012035c1a5000901a60d1800480cf05c4000406582de0002031c16b000101860b4800080bf02e4002405d816e001202dc0b50009015e059800480a302bc002404f81560012025c0a9000901260538004808b01d4000404380e6000201fc071000100ce03680048063019c002402f80c60012016c061000900ae02f80048053016c002402780620002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x5ca235c1a508d514ee0d187a08a73064c03b40ff81fe2c72080c1011639040e0818b1c820f041c58e4035832200d229ac9a716490c76002831c8a53069c2ba4523933e2c92290ca11164d144e5098b268a232854593450f83562bea286cabd1655142e0048b028a132ad4595450794162c9a282cabf1655140e55d8b2a8a032adc59544ff8b2a2caa27ec28116450a0e1418b2289f71d1c58f44f983261a3227bc74b163d13d63a08b1e89e71d2458f44f18e8a2c7a277c86b16450a3e4338b2284c3002430741df851e09846708ce301f22c7c6608cc71962077c276cc95192e13ae37b8b2484c3098466044e99ba222146e744e7964621a45e6886c89cb2c840dc818f0399138e58e865b06d51386592899f17b6118a263cb25098e14ca047cb1d0d46023a26fcd570fee356218ac315164d137600485f90c1d086e59087ef043504d659082d9026a1fcc0c644c5898a30fa130c261199512e625c8f9889b712e47cb41c3838631aa259c4b318f5136673683891cdd135e75e89771d7d135659289a10276251a269c005031513466f0825d1bbd133e6d98d8f1b2d13364c28b368997228443344c98de6219a263c32d133d0e561b08b4906b9079e0f38b20855b14d45c6852c84e32c94176846282132c740848b490209099611b823084bb09744548b1e84bb0ab459141fb8b262caa0f5c30d088507263368378837f064432441b3924a24840be41ad8832105459a40f79cda0e5473740d9964a268c5ee899e8017131c26481ad0366075468381bf04ca097400580f7039207ac6748ceb03f609c464b8c9519b2335c6338c6901b21bfc58e427198de320c1388c9719b231e43918b1e84e3324463f8c8f194a32e46608cce84bb097464f827101f232d2132c27101f2099465c8cd1001633aa264c1b11a61131e6998d40852306c469741d58522131c1308cd103aa099465d44c799ce09846658cc084c3075465b8cb503f6077e0da8c9a83ab06d412e8ca0836b098426384c903aa077c26281b48993070c63644c7896631f2262c4c5163e30f43368c3a898b2c8461e80531875130e6f680071bdd130671480051c5512fe71b832d1c7112f677b84511df112ee5938f6915023daa25ccf9509123e4a25bcfb503563eda133cfbd00123efa132c25d194a099c25981c91901097613284b70386097225bc4b318fd070e63381c3163a022c63441b19a4a06c459187af1a4d12d611d8215010626d458e44b398ee029463c44b18c9e1c5a194c2ff06520b72257cb2b12461202256c6550f9912ae3c787e882932c9c0a48143141512a639382f0894f065c0528228874b2c9c5088bd7142504d6590843b026a1f9a1cdc3a50736062a252c45f0947026c0c544a19d7a263475f449f845e08a4036819a893b0124027821289131224593449b8b322caa24ccb1f0de6125e4508740880f101c056840c835f06bc3d78b22891f249c592448995a216c45954487963e1d1408f84858ea20632241c237047208f40c5839708ee2cd2240cacd13be2afa23fcacd164d11f629e8545166911ee38e8b1c88f316d411e821488ef14f41cc836088eb08e40ba821888e70314063817a88e31234245817a88df11441be446d91a226c44918acd128d11a64a58bd71299047e58f8745023e1d02233c2c706b511965068b2688c726945924461847208c222fc229045e01b422ec23b031511663b5876d166d115e52b8a5314a229540c687650ece2cda22acf4d14b23d3a229c2e70812113e4c4898f0319112e4d48b24889326244c2898f031a1ffc59b444384262d4410b443f865a14ca21dc7e3164110e629a8b8f0a5d10a62ea859c884b1a5438b43b19022205c59b41e196420ec42ae833506e60784055806b80d6062a188c93906210da62fd836911022c8a210c5fb164a2c8c37288810f4a2294435441d91f205f21fbcb25126e0fda1fecf9b0bc23e721fbc8f913410fbe591888107dd0fc63f58bb30fd10fbe59187a50dae228443541e596e207921ecc9d107b10fb66ae8d6e87d3368c11f8da487cf1d4c3aa839287cb045c098817c87c70c1c52343df84fe2c8a1eec7ab0efe1de21ecc8ab1605088e2ae822287ab0474092874687a33df40d38f7e879b3af420e8ebe87970ea42cc43c79d223a921e2cf05034a3c1a1d7cf9f075d0ef65c9859a87732c8c372886c876315741bb43698bf62c8c36b87a506250d9e381870506d20d9a198c3311f510ebe1988fa6875b294c5288b36874f1b6438c43038f461e44181439395d22b8c59b437f94922ca21b8c3690e8d0dbe49b832e86d72c7444086d70e310da65d9874886cf1c0c382874686b32ba44538b0286ab2ca45228be914910d4e369868c86931e140c643478aba0de21a1c5af0b310d0640c8778867f16bc2cc433b964a1b944d243378f4a226c3f887ea866b2c842ae81e286671fc43fa8b3686633e8c0d48fa4865f2094411817c863f24d418f432b963a220436b8716863f24cc0be431b8fc62f243f243198f8a2f243e14317963a2204182431591a22b34506427d84fa2c8a189c8a110d50c4649b817c861f06a42f6430d8f162c9a185c28516450c262cb8b2a860b2c744dd86e50e2d0b8619382e08607065440f877d0ef10c065698ab685fb2c8c146828085f7106c20b818a85b71e8c16d41e383c62c8217bcacb1506)) (q (ReplayFast.packedGroup 6 0x19763d987b102f9194e05284f48a432c9c59b83ad14ee1482324c2a7050d191e3d687ab02f9191659082d90fea1fc41c946438ca606fa320c23b0c7f026c116463d8d2e2b8431b463b950200c231cc121025613ea31bc8d10bb118d658e869d0e9e0bc2319c6f3163a26d434e874f11020bc2318cb270a22144c4668787031918be4f089e302f918b6463856a8c5705cc0bd462994aa295c0c645a98d5a16a2046c08d0c4f1a8c58e41e584622d7c11941e3964207940f1462585420ad459a4623913a21dc2c5434386862caa310cb2b0baa15ca30fc25d054e0a3a30ec18f0a7d1206050807d0901186e4ef8b268bff00e40e080348bfb1bac27c456193ce27a40be4141827a05042b045e39d963b341e68eb11d2a3a722ecc9b1128d0bde4dc81ab11260bda2e5cf291e8517267948f3c85733c6477682b88b873b0c76b45c19d323aca2dfce991d5916f67398e888b7307c472e45b79c923972261ce491cc512fe26184be8b6b36a46df45b39b523712149c2931b2513466bf8d92898335fc6cc427584ea35ba25dcd371a9d01fe03f8d48856f34dc6a4429f849e172c762424f849e1724757424f849e170c74d424f849e1704745424f849e134473a424f83e2130472f41f183e2093c14f82b71c2107c60f88e4a849f12e412785bf1bad12e625b85bd1b8112de15485b91b550aa614985b71b290a4e14985b51b010a4e13a85b31ae109d60d882a91abd06c603f82931a9501fe13a81b11a7101de0c980c500fe01da1a0c7b113c606543c8878106810f760ca89e910460f7222dca9311c10afe57b88de81230afc04840d788b6035a21bc5e3086d0af62ff82bc833f17fc0cf40598bfe01620c0c5fd030106d60da85d883f306d466381f90976337a13ac1b504ea12dc66443d187a212e22e7c5cf0971174e1e885d28c33173c2e946179e963d6a30acf491eb5184e7a58f588c233d247ac460f9e423cda306cf211e69182e77182c28c133aec76846079d723b42302cebb1d9d180e75c8ece8c033a4475345f79d263a922f8ce691cfd17b67358e7e8bd739ac74045e9856239520f4cdcb03d1179e6e681e88bcb367c6da45df9b4236da2eecd771b15002e0058d688bb3331c13a41b58bb206d464e45d9993232ca133cfad04cd0ace7d58266854b3eb47d842919f563ec20eac1d51aa5092e0ea8d50801707540058d5483bf092c69d41d58bb20a4415982a503be075468245d9849634fa2ebc24b1a79099e7d7826686633e8419844b99f2212e22e9cf8f0971136e7c684da8ba33e2c26d43d19ece0f422e7cf6507a113167b184c4897b3d8426244b39ebe12ca161cef505850b0677982c0878b3bc41e284bd1dfd0f161e28f0c8b973aac2e4ce970b873a1c2e0ce7109a3396c260c1f11c8d0ac670b82b0855f385415742a39c260a8a25fce0f053d07c615b84bf098238340f88e1e8983130471644bf897e38ea0f4cddd03d109e66ed827884bf376412f44c39baa093a15bc5bf056e130c6e984d11bc5130e2618df08b7f36f42decda70b7336442dbcd7d0b6b35b42d9cd5b0553351c149c1b11a6909d666e81f8836312ec0d882a9052633fc66d8274836306c469444bb998a12de64c8cae838730b40e142c59856070a133c2c504ce12dc7dd426784ce3f0a162c2c5097612dc7dc44bb84ce3f021e8c3d11ef612ec7b843d187a23e12262c4c51ef212ec7b744c587a23e0a259c4b31eee12ec7b644b387a23e02161c2c3097a3c0a161c3c51e210b0616084bd1e010b061e28f0e85730ae425e8efc85730f1478542b185620ae40f88e268573130471a42b1897e390a157c2af056207c471242b1898238ca157c4bf1c810a8e15182af03e2388a157c4c11c610a8e25f8e3e853f0a7c15181f11c410a8e2608e2e853f12fc71e41e983d20a7c2688dea853f130c6fc4279858609e42688de884f3130c6fb425f8582097c2688de684bf130c6fa424f8572093c2688de4849f130c6f9424b84960ac40ef8d030545092e0d88d2c83f307e4157829f04f234020fcc1b11a55070e12f84b30386093c0fc824b098916c632e803d163916b659489e5164d16ae7b9855f1ee91336774822b1dcd120e11d84828893263422442cb965617541654173832a06e40c7817289433af475f84a1099916a60c986910d1912ae59087ef095516960c9807d00ed132659188a109910ca60008328895b1fcc256447f85c6089c23f89488b3f064c05080768903064c03b446189022caa22cc18908c1115e5288a5308b2115a2cdc19300fe0eac03b436786ce2c7a212cb1d0dba10921ecc00907b10d4e0c9835286b300241ac459980122c0a15dc25d05750ede59583b705a10a16591828d05090b6e0ca82da8b2f1be440d82028b2b2c7438c8bb505c9164e59289a1178226a2140cb2307be2dd414043d587aa2c7a181c9ef06050cde19b8b208b1721ac59140bb833202ea2c4c7e7164115de3f68b208aeb166c59545738b262caa2b8c007115d15be3f48b208adb1fac590456b800222fa0d3c1a7153515a65078b268acf29345944565948e2ca22b1c1a915e915865218b288ab3292c594455783561822082c1051639155638b8b1c8aa71c5458e454d8e322c722a5c86d164515264348b228337065c0cd42dd80020b7211ac0a50469150e001867e8a832684592453f832a) (q (ReplayFast.packedGroup 6 0x6941d64159963a056414a80fe8103020404685fb0afa1634190875e8edf279c316421382ea14fc03682128edb288450b476b964a1b944dd85408c5b23e43164769835e14ca3afcb2516461d7c29981b900c62c843b08211110a133458f47619646207443d84e68ebf2c8c59286f3163d1b1e14c8210812f00ec1ad4081811a2c942fd8b230bde17d42be858d0b0a147c28b80970ebe020436386610de62c7a3afc415083211f2363c6cf01321b1a367c25d03ce228458f4081903a099411b80810429025e030809700c22c94591881d10f61d8204bc2130422025c29e81ac899b2c8c0b98b210f4a0c4a219c03b03150f3e593817d0ac21b3a1e4cb23103a21ec273813916410c160c382fa827301840b9408d860a145c28f83c9079e2c942fd8b230bde17d42be858d0b0a1ba409c8b23011a2c940448316827314f45938a8101122c743af8433164a17ec591808d0dd22c9c0448b1d0dca2ac45568aa7099a065c0c78b2116521e9427788a311361da428885590aca1f5409c876b0e6913360448b1d0bde17d42c685850a7e07fc118842116420a840d644338772133412e8b21031e2c8429f81e7039a0c34015818b016a10cc2178357166a16c40f987c28ed7193c1974769963a19c4178850f08ad1d863b084e702e62c823b0cb230de62c7a182c5fb16461d843748b23011a2c940448b1d0cb60c1218bcb1d0cb60c5a3b3caed16511d964ef8aed15811d8659285fb0afa16342c2832107920f3c1b08031016a062c3af808916391d7e59186e50ec220740ba81730472061c59082170a7e1ed4363875e8ec32c8c440854909ce06bc0c28b208ebf2214277418582ea061429f475b880e062a275c4eb163d0c7e576831f158119ee376867a8d7f2c8444f86be85a30b4459544858e9e12123aac21100e208523a9c2e906c119be450866e8b3702842cd474d95020c84298474b84ba13ea3a4cb1d0db60bc236fc0f919811b1e12e823086af0d5c5c6835e86271bcc18946b7834606322d5c6c71291133659186e509cd01fe1628d43163a1adc656807f1642137c1f6415d8b56133436f8e7d1d1e39dc0ae46858b561a122e7c5ab0b9d182e266860a85731b7c26682b8896716ac25943c5899a0f122ebc2c50bad12fe34984be83e30b1434981c303e2398a151c693054512de16281c3096e3712157c693055d17a634985e884970b1412541df858a077a0eac2c503a916e60e182c50d2616e2149c2c503860a4a154c2c503860aa2127c1c30d260b14127474783860b1403f44b9858a070c25c474583860b1425b8dbe84eb0b140e1827483630b140e181b081f30b140e180f88bbb002c2ee46198b5618621e8c5ab07a1174e2d585d2898b16ac26244bd8b5612f2307c6df0c1d183636f860c8583133416042c3899a3b9416147438dbe3c7236ec6df1e3d06ee36e86e102f906de0db81bb02f5132e2658b228e8307140e3817a8e7f14cc5bb85368e7b0fa46d84487963e03bc33384868e7726542824733895a19543f987328e73212c424818c8e6f1c442358b348e6b1f34399cbc50f8d1cc62ae81c10a591b264da86c88e5f0e1c01d835e85032c8c14682808e5b33643ab8cd68e530c343c482188aef2c8445085768e4f277c31485128e471584373817c8e3f2c8c0de82a705051c767aa8f5708aa3cec7a0471b919e063238cc64f11221f1238bc1c3058a06c41f6827509be351238ac9b50dc61502389c35b0e230e0c1c28b348e1f022404589468e1b23ec385c9b10a811c26041823b04311c16153830a8e07136473d47019022355a37fc4d91ced1bf619885d10de30ebc36a444994b22ca20a8c15108911bae22883728dd322040448b1c8dcf2c9c56686d391921192005c2c51a661b4c00546df9e2616b478a42c599f60c3467e41c3838616c416246d59f66099a369c1df03a9010637886690c8500de020803700691b4622889cf082106fe3788669037d1b3e4638464821f13ec08784f48d9b1d4c3aa8b368d97089c364c6a1128d1b1e5da894e8d8b29fc3c4831886370c6c59046c38eb61d6459b415d9d1a3a8c75a815c871f0e3c0c540938fde1e0c1078bb10f9901e604980788d1b2c8c153868c8d831fbc0c646bf8fe216220facd5703ea356235ecd611ac61ae626f81f99a8a0ada0daceb11d8d03e60da80f903f11ade162803d03851ad673b86af9c9a3982082cd57101a3562017c105005e0402355cebd085a3afa354cf2d1e811a9e14882b28d170c1c208444f9d7a113c75f411d824604744a54129929e04a44a3415d8c12178c3058edf0c1a0b04345415799b2335c0ab815d03151a9675086a39d6a3b2a03cc0790a711a667658ede8d2738241138e0a8d1b06f413e41118f8a04443e5468b8c223c7c34286899e621a1e7a28f548d0b186425e83310ba20a441d782b28d071e8c3d3817c8d03360c6cb413788ca04dc288464d8c9a06fa33fcb1f0e9e1ac427d467d965616bc27f467b8d6613e233ccb1d1386196c33bcb1d0d4222442aa4675837a1574296428b96460a2c14d84fc895322042544631964e18a43184673964e1e2454085128ce326bc4de83ac845b08b45b8822e8cdf21ec254c7a510e507ee59585d503f5057e0b0815f16690d4e58e869509520d4a331cacd0912126a330c28f1796152a328c651037d197e11c818903c9) (ReplayFast.packedGroup 6 0x3d147aa84bd07a20cc436a83af09b612cc7a88f411e5a3c8a09ccb1d01ba03545928b230c8e220432784ef136a1654231872b163d032e33086470a9204e40658b230cc2097403081ff0461032e06581b91642132c58f4139964a248c3868881163a221412e8211042a0184132823d0e220c840a8410d81ba03543af8b22819714fc591813916421ecc2658b1e817311041ed8227016f119c593409983be12ec2ee85e503d217a42f883c70c06182c26f8d651aea361c6cd8db11b8e09e41578e511cca39ec7478ea11d6a3b2c76f82c10dba183c30886bd07da35cc2688d850b6a365c25f8dad0b6e370c2de825f0b7e0a8c2e18e4d0572130c73b8e8d1d3a17047638edb078a1d0c7998f2f1e8a3d047aa8f51097a12cc1e884db06621bc2038cb290ace2f1c2b240298bf62c8c2fa857d0b1a0564109802900e22ac440e8aad154e0cbc05b8159164a17ec5918923042601c4197870d154e2ac401485ef0bea16342c28715065a0434065806300c20c340ba8881164e15a428982c709de089c540825d06c214cc11882650172153c04c40cb8bf616340b98b2107de2c7a05bcb1d011a2c94491870d06420b1c0a88443019608dc19a851f0a2e11f429f80b7032e2ca41f1837c866b0c8404682c702a22c944918081031600ec1ae81ad044e26dc38786c7099a2c7a0a8c30d164e15a4289822715020e52038c07102b217ec2c68b230cc205cc59088a1163d047612e8451164602f44508b1e817b2c84023855d06ee00cc19a40ad964e2b344ef84668133032c59a408b883e11f2038c02902b22c942fd858d015a26dc4da89b1163a2c9c5668071013205d45938acd163a01c4591866100c2018c0c5808b044e119c4ef8b28815b2c9c1868acd00c62c944918b230a820cb459489df1582144c54085330aba2c843d2851c81330c84040408b806200ec292835700661b3a038cb27061a2a0428989df165100a60148b2917ca2c9a014c32102b22c942fd8b230b1a00a4594808b136e26d44d889b3135a2c7404c8b2900c2056459280710bf62c8c2f785f50afa207422180cb00da08dc0c78b21058e047401d818b016202b423b8081166a145c05e411d86ae2c9c11384328133198408e8b211146226c1d68b26811717ec5928b2302b200a40308b29032e084c03889230afa15042b08825103a2a9c19786470216063c590809909de0b6421d88851102220c3f78a8b04222c740a8808b1295158601480610b1a15842fd8b2302b21e942658b1e8ac305cc59043558116189a08ec06102e503ee3b08139164102f605b837c81332c8c4508b1e8053056459289230bf6163459480990a7e06e40d78b210a3a00a42fd8b2502b2163404c853f03722c843b0851f0bde17d42be89b7136a26c458e84430102032c2b58237031600ec1ad80bd07422cd2014c0fb164a01c449181590bf62c8c23184510a82163429f81b916421d840d785270a3e084c553832f0ad61c3408582c707920ddc056818b00520d7458f8227114213344e8894f05b2220c3f7815081f72b045668b2681332ca41098159164a01c449185fb164617bc2fa858500c603ec5568ae90cc20974114823107d62c7c450889d164202644d989ad075a2c9a04cc0cb0aba1b3c1e48099017a158207dcb2512462c8c1868175164e10645668ac1104a0cbc323870d023a145c07d8b2512461c345298a51136a2c74040818b00060d5431440fb8a82253c07d822713fe0b1c3e2835d06c222045a48b1c823b2c94491870d164e294c5288419061a2c8c3b88b23164a248c5938acd14a6294418680030c520d542a0894f023a11a407d810b13fe04943e2885109ed1dc60c580b1015a02d41e489b7136a0d841af8b1d150200f43e287c910a211bc291810b06aa13c408986288ebf21ec32385488ac3032459a43c988de118a1aacb2512462c8c58f862305da274445385230216047a109cb290bf62c940ac858d0afa01c459383c906aa06e459087610a3e0cb403288f9159a232406e80df0ac2248c2b5821308cd15ae2be85850472023411884211639147655684cb163d119e2b48bc50a210d5609e832d159a232406e80df0ac22ca41aa88f9065a2b3446480dd01be15844918195061a1c8c2b48a8102ea084a1aac53f032e061c0c78b2108660d54546853315021442219cacd12462c8c5288a53083216ac4a78949163a022c3b087a50d8e13bc44d88a305d9084e20c85ab129e2c744db8081042510664c78629082b000c213818a87932b3446480dd01be158459289231646148c2a0856b08a226dc4da89b1163a0f240dc852b0a4e2c843b0830708de023416343c987922ca418688c901ba037c0ca8321159a15843918569150229dc5138a1d14a614cc2ae833705da274458f43c981ba037c2b0853f0832147428b8a8108ca0f240f5806d060e105220cc53f064202040c38212882b0b1c1be4305936e00ec0d64213886606b6190846682b32c942fd8b230de62c7a046c1750472110a040c0b1016a0e52038cb250bf62c8c03886f3163d01c60408527011a17ec591857d0b1a01c4040808d0bde17d40ac841508322c942fd8b230bde17d42c6858511022c7c1b484cd164201842a881ad0c4a09920accb1d088200ec0ac854f035901c610982fb16460c1429f80710cc209740f24213903a084c17d4295966a)))) (q (q (ReplayFast.packedGroup 6 0x147e4da84628a3b012402782148a2f2c74041810889d73b1c273c7431db60f12135c58304d6139a274c3ad0749139e1868021003e0064252864100c22dc40bf8183033e066a0fbcd5703ee356202dc05700be0852028c05100b6085224ecb1d05e22eb423d445d8fe61b0220ecb271e463cb47a386170c320cc436a83af0ba21c7425e426b88ba15ec24e80210032160c18f821708862c7444c84e704d610743d2822d1641139e2fd8b22899b2b6c28744c79d6a119e34c82c088bb15ec592823b08862c7437285fb16450e8e73683a31cdd0e7e737839f1cd910ce2e182b88843241c722441d89de097411743f7964a1dac1f1c8fb08390ee659584ff172a15d21b8c4eb192e1b7a05ac0b503150d766cb8dac866b1b74344431f84721172189cb27159e1c9a182c1c7001a0c9c01c811c852b2c94379829485df2c944d889230e1a0fdc0be427d85062d8c13e4295964a24bc4e784e084970de45c2837684430dc458f41ff95da118209ccb2512461c2a08ec17b08e600d207dc9b50a81035614c828d00cb0c4c59140639b461ce46d2403186ba2e041ad4029964e16342fd802900ca03ec06a803116522c944918b23164a2c7c3798a5914a629445f2811d0aba2c7c1908b23164a1bcc1868063159a05d416381ff164a118c26389b715021194113872f0272062a08ecb210f4a14741898623110604744e8821393960eb20ffc45108de0ddc17c8047031504e617c831c823b2c8c59286f311421e94311821304e1026636e8f3080632c942fd8b230b1a05cc59080310de62c7a018c0fb192e1b7c06a8065005217ec2f785f50b1e15f42c6858504422ab45598b23103a110c09c81ff0a3e14ac29380311eba2ca459181731a8634cc15b87a5103a0fa42748d8f1af604e42eb81d51c8a2b3475e8ed3164a36e47cd8d6b1d06294452984551cb213641638099058e089c591811d08de13bc05486c703160c14387409988c626dc0d6803b03160ba40548e9506fa3ce404c8b1f1d521334200824a84432c8c33088a1163d07fe59187a5103a110c5668b250a7e08845948a5114a6092c277889b114609c40ff8a7d1366143a125cb2510a221dc44181ff04e2084e545859883ff11440ff40d5964a0a5406a830d164e29fc18a40d59246035208ec8a1163d03561258213164a065417782130bf60a542c785850b1a15f401480fb159a0354270845102390bbe0be88fb1362150214acb2713be2ca2125c213164a26c41fb4213964a17ec59186f3163d054659283f70a8223ec19740fd811211b207dc065005217ec591858d0b0a163c58e815101fa2a9c593829500c60184440830d01f62a0453e824a81f72c8c58e8881164a1b94232821301f50a562c685fb16462c745928881099a2c7a125cb250bf62c8c37285ef0bea16342c283210a662ca42ae854f164210843d2823104ca13bc11e88a311360a52109c7ad0c9e1f120b2c69d031903f65938b1d01fa059458e8881164507fe177840c82cb2c9459186e509ce05cc59040fd959a2c9458e815101fa05945918003165218a43198b1e82cb05d40c540fd964a2c8c37288810a9609742a48061032a00145948a5705f207fc07e8311063e2b04208816508a22c7c109846283ff1b94125892f082207fc205424b95822bb4114841103fd084e44e867083ff02942288b1f090a13ca0acca591651054659389df165104ee37d86f902f9043604483550bb102e6186850680cb019459489df164d019659285fb164601943798b1e80cb17ec05c806501f602dc5668b2681f72c8c58e8881032a2c941888b27021a2c745928b23136a232423182f1065e03ea086c695119205f207dc3b90e562c7a065c40d170a102a032c10d00ca089c05b4065827604340ca80b9005217ec59185ef0bea15f42c685850b1e0194030810d032a2c9405c83110bf62c8c2c281ff164e02dc46488d1065e05f4330825d0452029427c893d0a820cb4163815080cb03ec221811d03fe00c429f8197165208842068767063e1594065832e8063019428f852b00622d24163835c823b2c945918195062203ec27089b107ee1504197832d15821984046811d035e2c9c2a488d1042504763b3811d02b1084e38786c682b3104417c818a827704340ca8b2501720c4401485fb164616342c2858f08a213842918463065a26dc0ac81ff042605cc5908b230f4a02dc09d832f09962c7a109c195061a05442898b27016e18ec09d893d03160cbc0be84f901562b04052840b15da2ca2018c53f0a3e0d84018848281f703ec3b0853f03722c820ffc5fb164615f42c68139030e023443d81750a9206bc29f4159821a089c05b4139903a0232086cacd164d032e46c868a817302e45668b26817317ec59180b9103a043205cc0dd01aa17ec59185ef0bea16142be858d019600a42fd857d0b1a16142c78ab302723af47418159011202e20acc08d164a3a543868321058e054459181731a86092c5908e591b7213a46b58d7b0bba363c1f485e503d239142f484d90be20f1c64b8f4f1da63e6c7ae8d3309be1b7c0ef8d6509760adc35e8d7507da35cc6c384d11b0a366c2da8d97099e12fc6d68dc70b6e370c13c85bd04be0abc1518e511c9a39942618e7b1cee3a3c7468ea11d3a181475b85c10c163b2c7638edf1db60b041e286dd0e86183c79986131e72) (q (ReplayFast.packedGroup 6 0x70c1278ea909ae10ca415c65f0949207e57185048cab19543a88594853b0f1c40f413584362c840c6866702690a2614e8289050520a62428594904f1fcc32a87c6903f180c1d14815880e117a35ace591c8a136435a4555936a155208bc11702f9204e0cb830d0a7d1a4e1e884db0d252046355818b084f3af42138ebe8ecb246c3b246ff9cb2393c73086fe882b3af475f86ab082a113a2d5cb27119e1f820b2c5ab02c9203e2f085d508c1202e3b581e4901312142438667177213da119c0a50465201e24282f08dc306640c646d58b7216f2367cebd08463afa364c8c90d911a9e1e68e948d270cc41d786a68ba30b24194438f96523ce47a0838e89db17441d743fd8ab61c4219ac9cf0a690b1648b89cf0bb10ae637083fd06690a7e1fe86d483871b842768d6b0d9e0ae434981c3058a0a7c76b441d87fa10720aec6e107fa057203fc4ed1ad601fa38bcd6b09da1c5a342c3fd0d0916f637085bc83e335ac27686cf03e112de2768d6b096d18063708600878f1b841e345b989da35ac2dc429389da35ac14942a989da35ac154424f8dc235ac27686cf049d1d1e2768746897313b46b584b88e8b13b46b5874484eb13b46b5827481f313b407c43ed9ad60fb22eecd6b0bb9002e6b5800b1aee3632198c3fd06610ebe1fe83ae900b1b8474648039ad635d2400cd6b1ae51ffe3708e8e8dfb2ca43c78a570f3918de1fe85d30df904c659388d1026205f40d981170c6d04c6098813308c91ff611383948ff735ac2768d3304e91fe64e587728fdb13442d9c5b304bd1fae5958acf0b19098622682608fd323443d844cf9b3a133a32ec65d114221ca12dc2f1175e0b9212bc25b04ae062a39ecd8f1b361cf208dc11b022e25221c4ce6d071239ba3f3c19703c91f9604c8f448fc720dc3eb47e1964e2954288414d829a2ca43ec436388820d8a3efc4470ed50eae2da84be80ef02841d580768fbb05ec23982c90b3d01ee1908711166a153c1be406f80de01ec0f2436380760d8a3eccb2714aa02da207c40f16be104231fc5d50c7d09266d182491b491f5e6bd83e91b060d723eac5470a611f4e2ae832106e51f461968674836313b458f8cc10e5a06c236fc6df09db13b458f47759b0a365c3ba414d8286053403843cb8baa0f2a3e7cb25136206cc2c947cd8d7a39921a1c5d5075216bc1848ba306851f0640c881b02f9094e16382530e211ed64a28bdd12911ec64d8894e808323ec02047af85f211341be47a982be13c23d0c1bd0c911e7e1aa808912911e761bf8bd90ab11ade21389890d6d0e6e736839b1cdd1e6e12f8dad1b851e6603a818a84bf1b3c12f44bf8d9e12fa13cc6cf04f1179e36785e683d31b3c0f445b98d9e16e23cbcac30d991e563c384848d6f1adc0c542f585ea0b723c9cb230bf61de23c6c2c9061117de0218228866b3934733878b0bd63a3c2fb8ea10c063ad41d18ecb0c22158419a86848f17399c38143019656248c1804783965624bc28446d59d3a3adc30483a30c22186419886d5075e174425e8f551e8a02642b08ecb0bc61e0626b8ea88efb122456782108ca319a4328477b8a8e0e923bccb230e3e2d8c34647779aae20546ac477587d236b2283c5470a0d155e2d38556871f3d447a984551e4a172207bce6d1cde03dc1c74765959a1d923b9c87711062cda069c76b03d5016602c80d28ee300140c64517903a19ba028c0510a2d1dbe3f9864b0e6905960b282ea8b5725c42d54347858e0d1a3b5c23d046e2cd23b3c82104051d7e40f882102f91d0e0f28239094911ee58e847b175a18d2367cdd10532373a0eac6cf03aa1ce46a641d583aa359239ccd571ab235145bc8d428dc33a142478e828ca31b84328472b964e1e2446887278a0e1c8e5f284648e3b044c0c6471b8eba1d8c0c647158abe14b2326c8fb0c991c4e593856917aa144a28ec18b063e021c02dc05100b6147405d427f84fe2c8a07dcb25036603ea386cb250d160c44291470b9ea23d04796870589ce1c067638ec909ae3aa42df46fb96460a3423983de8df31fbc3c287ca80a7014c58f46f7811208422d5c8cf0b5519ae335837688f72c7434e874f08f51a265938acd0c521a2405687850e351bd610b8b5704311bc6592892f139e148a36ec4890421177e2ef8d8f1b351b6e5938acf08c904962a681250aa90a1e14682868c1f2c8c0de87048c1b11f438942c38586183a151c2c30c19097e12f82a28d9f07546b3460f8dba183a1e2c6dd1e650ac61e28ec31db90abe15786930562395a360c2af1ca51af61578e50878b0f143a142c19dc20b0234cc6db163d1a2e37b8b1e85330a6444c8b1c83c31bd458f40bd817a07822a5c0e70a951a263938b268cf71c8c593467188a2176458f40418f4e0102243c0e7090d19b63868b248bfb206c34b85fc8c47188c59145ff96562b344ef8ab6864f0c9c2ff42cf859e2c9a330c9310cf518ee49b876e84fb09f459146278cc22c8a305c7011ab112ee2eb84ba8bb32c944da86d908c5170e1d68457111a0bc22cccaed0a09163640e850089ff2cac23884fe8ad72cac2fd84fe8acf11c416e4565959a2caa2b0cedf0581152e2a58b26806b013401a454b8c521e1c2b4452b9652295446b85648a4f2b7c2874525851a0852083c10716c603fa1d1c60b0c190e7e1cf83a31669014e029866d1641) (ReplayFast.packedGroup 6 0x14b2160c55d0e6223dc296421396522c9410985fb0afa17d419082270aba2c9c0568acd13be23f416087690a8e11943c481eb047a08dc19c847d0a17111c480854906f90b065938227015a29445298b2511fa277c22a8acd1e461bcc1f48d8f1b723d744918ed30c460a3c4838aad103a39146bd84d90bba34cc2f281df066207546c38d9b1b62223435e85ed11ea0bb44e888a70a161b7c2778a8b0976396414c8f391a8a399415b8e7b0f6618043eb883b1c9a212440187bf1ab20fb426883ab114a3a7c75b86090746184416084d71d96158404c8f451eaa12f41e88267109e12cc7a88f411e5a139c76385c11d2a240404482e90eaa1472160cea90ba2178c27382c111611efe3df87bd08c923d65288a53164a1bcc23189cb13a20eb43b988f490a31164428490f92021292428c4a501621042109c3210aba19d429685370a8e2ca45938acd164a1bcc0d786231246089c05689df11fa294c52884650baa0ce41478213159a2c9437989230532214448882ed13a2092c02981d703b6243a488c2270e1e0f2448085490e51084e2c588a705da09c42878212921f194c114454981520c7a147cb250de6188c4918549051e2b0444188a7072624364e58270920f2c943798923136213840a889cb13a21dcc2a44901808e0e1c12548fd963a1b9444086330caa18a247bc1b902f523d653e850e91e7140c5f4850091ab36b413c475184020c22352c6bd11a9195e73286a48a9b2c7432b87510a9923be36f88ee91e311cc143415d96522c9c22a8f231e7205743428ea90ac2135c76548359cf61802159c835056523be25d888a91473934429ce651cc2214a233c44f08cd214e3c58852827f04fc0be487f9e46200475a8607074621fa424ce5909b2228a152ce4d1091099e152826691db1754164859c88170294205425f9b1e097a25bc279055d039e07384b691d73b1c160467d875219f221dcb21114210ea474c6c11cc91a9673d86a491cf3b2416048e588e2155a316c62f0c5a05f222bcb1d10f2115a471c125031910a62d783a9085122d64018601116923862448acd07710ace1d58e4e807f00fc238429185220aca310c2c90c41237e07c8cc0867f0ea419f48dd8d2a251a2dacb1f16521bf44e785b5096e19fc31448db99b21c6c66b48d781f20ada46ace6511a739ec400483f907e3a7244cccd902be335a382c5c10e0918de4018636898335ec6c184c11131232e75b8eca873b35ec15483e90755094e3b5839d072d094612982510e2121fe74e887e8f0f1e1c29d48958cce16223ffc473163e0b1458e45e793762c92182c011001e0c12157c5e7055d07a60f482ae8bd3179c2f4433183d217a2152c33105490a4619882908c031ffc30048038ffe3a8a400c7ff1d4107560ea880284f3372413c47b39ac62002359c6b31655195632a8b1c8b7b16f459145758aea2caa1a1c343165519463d986508a2f1bcc28b454b81e2152a3cec32d11f912462d684908a4f225429342c5858a2c9212dc25b163916d63ce8b2882ff0c340bf4245860e091220ec099083912fe2da84be90cb363c39e87751b8e370c13c8864918b199c27848c380fa0842457ccd919ae22bc0ab4457963a115c314869d04b523064e284cc8e8b1d1425f487f9d963ac443f4087810e02ea43cc88710f20eb2293c9c50a4d22fe0fe8230849f2bbc12748bd9b5a16ca45dceb708cd22e66c78774872f0e5c18f4765865e1d92404c30d042112de58f80ef1011097e25b825e916f175441548b58c063ad41d18ecb0ac21a1679c8b29164e3c8c22a868491670fb4260422b8456110423445b585260fa42da45c38b862c7221dc66908751a4e7a08f551ea212f42598692916302647968f451e823d547a883af897a0eba352c7ff0d4a15820dac1b5058121be05284fa900b39e4402483f9c9a228a35ac6b5107d136e66c8cd710de055a1d7c3d109660cc426d82a5075e099a429c7ff10a522a645484be915f001438d48ad890e0632455c3c51e8922a642d85b4914b391472c84d91059228e730887491330fa46d648938afa0842447cebd1d7e10ae211842b166909961508264911b371c13c46b79e9a11247a7442d885a1ada445cd61100122261c08752910b168c2ce487f8ac23b1c04c84e7083921d673b880490e3336466b8157131221be0d1871a90db08243144397872e1daa435c2b707d921a6027805f0195219e4d8859290cb1af412f82b8863b0e0418e486187da361242fc22d080e0c7a250c4a10571216e1f684d090af0bec20848559d7a3afc35586b690a718040ae484f89b60eba426ce4f1cc11ade4c786b6909713441d548499cc2211675888419cee20fe4028e9c8dff1bfc402483d85f20e041bd44a39d6213aa208c411081a0be4251483b9b86097a41bc3ed1b0a365a41accab163a2c7c660872d052518de75a86090bc60e8c2b0861101323d147aa84bd0c6d20c6595875f060120be16e817a80ab014c02a42dd85fe0b72359c5c50b46126a343c6b5100912e625c84be8d0b184404c86870d091a9e4688acd025119963f787850f91174674f8eb10e021a9c76345578ba205ea222c297088a155a326c6650c9917f60be86b30bf916f645084cb179e13ba2dcc5b909b216f22bac5c70b4615d2416c5b70b7916365958ad30b1909366d1824d1b49093e451850a8387))) (q (ReplayFast.packedGroup 6 0xb2204ec07b06420024247809d0aba0ed45ca80b308e2013407f84510dd60ddc1fc822d047208ec16340ff8bb22c72059c32105810026593807b163a1b5c4408009044e157459289b506420ad42fd8ba3058a2ca447e857b0baa0d0c24480b713c20cf41bc8b2500120c8415a8ba30af603fc0594379928e1a5432385f704ba13ba19ec07b163a2c9419082b500122e8c2bd85d901fe02ca15acb25164e01ec0048227165223f40fd85d50b5a198c05b407b80f62c92150c0a9015e0de202dc08300b5057e593852114fa2c9c2908adb08c9027e23283e5128d01ee03d809f01ff24844928647091e097476986f3044e0a9c15a8b7105421754660864101f2057c228899b13962744277888310ee03fc2d68ba316522c9c331844481ff0fa46c785d703aa248449286470de613bc43d8d7b1b0e366c6d8800b0bca36e444682af10ee220c72c891700120d0c74a8ea9091e3e2411381fb0af62ca42f784890b462c9c1cf83ad0be202dc1e3862f044e1574190820101fe39120afc91700120d0c24786f3067a245c2ea8bdd091e089c2d68ba316522c9c33180b70b9a2c9c2ae8191038206cc3a6815e8b9b11c4050822d019608e405884190316251400183d50c510cf619085d5001215740fd857b0bde168c38889010496014c329822d067a032a222c3ad016d0cf6058831e853f173459a409f813e2e8c061807b04ba002411382a7056a0a8414f85d517460c842ae826512020c7c11680a108e20134375824b07f20cf214fcf8906863a5414f433d8d661c4214fc8df174616b46dc8d8f0bae075400583e90bca1bcc2708e450662189c5938b2908aa3c8c79c84d91da615747ae8d330426362439e888d0d7a17b41e38e591cca39ec400829f1092393441d87d70fc621ec57084ef08ca06bc3a6409f867a0c84004809e883b3a7c79185d11d62139c76685610546107219ec07b0de617ec0048f8906863a5419e84e10bb2391465685fb00120d0c74a8d8f07d201ec66080f90bae075400585e51b720cc426c8e590be20f1c5948b27064209747698f89044e15747ae8d33042611146c4873d107609e472686c1164e2ca422a8f2309b239647328e7b1002212414f8f38888b03e410986f30c4e1f5c3f1877510f62b8440d88390e2e13bc3da8cd919ae1eb43b4812d0ec618bc314877a867b363c1f48cc101f2175c0ea800b0bca36e419084d904ba3b4c37982270aba273c7548e59088a0d3c19e853303b6092a222ce45066217c41e382019cb22c9c59484550bae07546c78db90c4e0c8426c855d1eba34cc1098d890e7a223435e8e651cf611144248e4d10761f5c3f1887b15c2206c10084ee888b3c8c31b8f3884031eb43b4862f0a8e119203dc32100f61114100449980a6092a222c9170aba111424c42018642002403d848f03f602cc2bd40ff867a19ac32140b38b4617542ae8901093222dc02680b1016602a405782df01fe05ec315818f040117de228890110a115ee2ea830880f70c8403d45358e9a1192209ca5114a621b203dc07b0012157420984988a17173413044f380a613d2209cba30aba1754130848d008e013445b8471059202c405482d501421acc0eb822d082614c411b844708f91266480824b015e22da222c5d5091a011c02688b708e20b2405880a101950d762ea866280f70c8403d420184020792147c6850d7a195a03dc07b0aba197c1478901116d0a3e01080a9068d09ae4d883e30a69099605480af08dd06166c1835d107505ce164826b037206140c5407b801201ec04f40c38a8a111204fc1fb013a0ed4160407b8baa00240618047001211444e7807b0af6214203dc4510bde17d40268047013e05cc0c781750aba12940f28265015202bc11e850b00f5084e25d888b0d721eca0afc77f08c9030e02680470cbe129405880b305be02a405780c30b4615ec07f817b0c56063c3a881e48187197c2f785f5009a1574184809f0372063c3798463136e011c02984a50452079413280b1014a0fcc11e849909e6079c29980c302be1cda07fc5ef0bea157416a80a1039e08b42098237088e1dac23e8528813f17543c64009963e2c941098b29164e16b41138acd1746157400481af0e9a11943c4857f015a23f40f58237047a0c84298809f056a0ce4285847c813f2c941098b29164e16b41138acd1746157400481af0e9a11943c4857f015a23f40f583210a620ce411b823d0b0e2e8c2ae850b04c211f2004c21317462c9c1138b29015a294c5288b25124623f4379832114aa295c566857f0b5a1574004825d054e187c2778623103a0a6444088f505da12d44db89d1013e09745d1855d00a601340ed84f108e214c438d807d01fd027e48982390eaa07ac03e846508e207043a640098426027c5d1848d164e089c59480ad14a62944592892311fa1bcc1908acd0b0e15fc2d6855d08b20a3c592821316522c9c2c38ba3044e02b45298a5111fa0c842c8855d008e0134238807d116211442cf8b2512461bcc23189b70bb201f402980c50bee010c31181d7045a09c4298823d0012229c1a6853d0a8a1ea448384ee916301f42cf804311e2117a147c8b1051e188c40e88f505da229c2778299096a2442489c55d122103fe1a680fe92230b1c1254907853203fa478c0a9015e0df2458c1bd11e1178e540853684272c7c1094549835e) (q (ReplayFast.packedGroup 6 0x36e444682af09b239642f8872d136a3b4c5938f8906863a541e380fb19561b7c2eb80c903aa362439e800b0bbe36e444682af09b239642f883c7120221541f48d8f163a22043388cc1124a24843fd86470eea13bc41d825d0d8222dc73280051cf606340828f5d10fe34cc159884881f706e445b831f04ba2dc431f84ef03161eb43d581a301f6063446782011c8a108421283e283730e042ed40b3963e01cc58e817302ea2204593855d0caa06e45948b250c6602cc34489230e9a17640e089010e4502ce03986df0bae07542ae8d330426362439e8f5d07d2002c6c785e5164a18cc7698b2703722ca422a8f39091a16b458e817302ea220432a8ea902163c8c7c483431d2a076c2ae80b3059214c402685450d65076e1ae834914fe29dc3a68e45037a06bc2f48db909de190c41d888d113a229c36084a083af0f1c30141b980e62c740ba88810caa2c9c2ae85e316522c9431986890bed05d63728b2482e701cc58e82c5163d042e53e88c080e70e5c5d185f5164a2c7c37985d500121574480807304ba22dc010838105f2092c237837d009a036422381d701420fcc2ab81b9031e18740f280290ea101ce2ae8901072e2e8c2fd85f5164a2c7c37985d50012189c08589cf00e6013439581b9031e18743208175058e142c0c5407388a2157448085d50186092c375883d070a0e0c1c888b7045a189404d873107d6168c163857b061e20740398442821715744808b25163e1bcc2ea80c301b2042c029804d09e6194c08c822d046e08f40b9831f05f20df4223876b08fa1ae41f1843f032a076c2ab410b8aba24045948b25163e1bcc2ea80c3164e092c1c2838307020e4445b822d0c4a028432985a302161cc416e857b04aa2b3440e832f03d60de220fc653045a08f40b9876b0f52111c21e872f08d6107c18f41d78aba08b41148657046e075c23e843e8a170be4237437991920de21cbc6cb0baa1574480839704ba142c45b838105f2092c1be804d088e11c405081db045a195c11b847d0a610e5e2ae89010d96122c24683970b5a2c9458f86f301862c9c313873708a2273c3918191009a1acc41e8acd0afe0cbc18f81c1103a23240f585348e6f1b2c245848d072e2c9458f86f30c4e157448085d501862c9c06c87630aba24042ea8053009a194c238822d03b608ec11c831f0a620b1c17c87af0a7a1cda3b1c24b0d660e042bf881d104a208c18f81eb045a0284329825502161d8a391c451091a175439184708ec71d3433d47378fbe0df2359c55d12021754125838507060e0445b831f0c4a08b4359873187f20fcc3e946cb80121b2a395c4510baa155c391c2c90142217a365c55d1202175439882c1055a155c0ed80a1049608b41c0831e8d8f248c1db46b98a7a0e141ca40c38bde030a335cb270efe278c23246578b8e08f411742c18026005c160417387020e1c0b946439b1e084c59387d703f21e2457081050eee0b3c0c645bd928224fc05b41f99b1e1dd43eb83ed0b7a07e2160c48d058118860c4818a87230c7c1c8876a856b245c15a461f90f61e243e545fd964e1e1452b83a4872f06f423982a7050d057e593815f15ae0e5a0b9c17304a117de595855d0e6214b40dc86208bb70be41be4301963a1b5c5938acd11021eac18086468ba3084c36f45218fe61f22180c67b11921e143dc80b7060214842ca409d95c202721a4cb270c52144c2d583488b171c4423e836086032c74440882880130c840048b1e815f2cac40e8300813b2c9c53f872a801302742d680090aba162c153865f164a2cac4918227164e2b3405b85050bc2240459484a515d20a8402980ae8b17002404e85ad1b7213646c783e916562c94491858d1af617742f286f31da63e1c5938f23159a1404411882505de396472283310be22ca40ff84551d523ce47ae8cc101f2175c0ea8d871b3636c444686bd1cca39ec30086371092393441d80c90fad09862ed8260813b2c7c04e4583901e08b2132cb2b103a2b4c479409d8ba20134029855d00122cac2c18b25104a24044918b29044e2c9c0568a5314a212bc4078ae9015e0c7c2c5822d0c8e026c0508001013a062a057ca5114a62c9437980a9015e09941e4827113662274278811f0825162e379831f045a029404d818b0cbe0974153858b0ff213ca2e8c55d0012240459482270542092c18f83390ed217365958b250de6248c59380ad159a294c52884af101e2ba4116809b058e197c153862305da23d22c1cb2500122cac4918b290bfe2c9a02dc31f00b6062a299c8491e7218da18acb2714fe1dfc4f483148a530c7c0ad876a8a4329a4366448f83de062a1cfc25d054e0e7a222c15502b6062a1f2c4e7108a3b1a0ffcb2b123607fa1dfc7d710750e7e44086d70b150e5e59380b714a6057a1bccb270a66151c19ec7230a0d0b36120871083b7075c0ed82d482bb39ec4008e591e4621247308e9d1d6e18241d1815c856b2c944e786f309c1096616685fc84ab070447b41ed90f61b1a0b9c25904aa062a004c009163d03fe0f68528819334cc109409d8c5605d40bd407b9eba12f2004c07b163a2c9c004848f077e2c944da817300f62c7436b8009013a02cc2ae8b25136a0c84247846304ca160c1b485ef0bea03fc375824b03c60fe401980c9072e08b20b9cae10d9503fe5d18047009a05ca059c1c10372) (ReplayFast.packedGroup 6 0xc84030857d0bde17d400d801d070e1cbc01d8227035a151c29e8465061a07ac449876b0a521e7c211844708d509463df82d8827717ec5918b25163e1bcc09d85fb16462c7c4508009164104ee3138ab10275018601080190bf62c8c5928b1f0de6018440e87610c4e2c8412e88b680c3008400f80190bf62c8c5928b1f0afa1614030823b013608b2030cb210f4a0da40328b1d0532016a014cb1f0b0a00a412880290bf62c8c5928b1f0de6161411d8061103a1d843138b2104ba063c1184061805208ec2be844300c218fa128cb1d06d22c840c7864083db0e7c41d41839d92139a09dcb1f02760c340c18b210bf60954591413b82762c7c0c18b210bf6095459140758312079c03a81e4830715f42fd8b23164a1e941b48065163a1ba40f6413b80d615f42fd8b23164a17bc2fa83a1103a2094411825516421e9409d80dd030617ec1d88b1e83072c740448b1f01aa05cc1908755042a11e411d8251088219ec2a381ad0ea600ec18f413b8bf62c8c1cc83a104aa208c0358b25065e04ec336832103060ec458f4183832217ec5918b210f4a2074553858f0afa161459285ef0bea2c740448441163e019433480d50eaa085423c823b046e00a40bf817b03060af415d843d032e15dc3df822707b6162c21783ae887b028411443a18bf60e843138b23163e22840048b20874317ec5918b250de62c7a1cccba305c6005c00880150aad01ae4918b24806700cc0354253847208ec12983990742062a212c9230bb1107e1c5876a882f105c17c86d0883b1e2436d43f3816202a436843af85321ba44408755163a1474220872e871f0eb4194ca7d056506de79c8f2f1e820e3c7ab83ae80af122c194404980ae01242064035836e00d21e4c19704510efe58e86a1136a0bc20f7c7f703de2c821d8cb2307de0954590439f8dbe175c6a6888b11710e5e59589230a01024e3d28092870b3c8c45a43798aa214c21bacd8f0e890d7658e89c308490d1e1ba8b8f06f50cc6492863c864f169429c8b1d06aa26d423441f59aae356426f8b2103ea123a187cb2b15da1e0a180cd7b1b1e0fa442542b393661332154c6df0bae353444582b707da13046bd82a907d216ca132c6590e6900261908008813b0274593425586420022100cb1d1386196c2a941db8cbe06e448741c193960ec20bac8a1095105ce4d883e30b2503a6434822e815f22942df40ab86ee02ac1b94073860e0dca004cb1f164e00240398b2b159a3e1c26c8f230aba1b5c07485ad164a3b4c16289b5124602bc75485010a0a363c6bd86710bc2396448081b902a20fa42ee831f1c8a17941168f5d0136330435b818b01f2197c2eb82a703aa36e46c383311b3617c46d880c9111a1f5c35e883b1cca393473d86010a65042e59388cf0fb103a600486d7164e2204085807316562b342ae8b25136a248c2318671120206e44e88b29063e277c23085ff02ea160c5718823104a068c32f80a5014209741cf87ad0ed2191c0b98547000223242d5867b0e1e1214186872909ee18ac0748053064d05ce3d687690a8e0c0207dc485093900260048b1e81670cbc2804009964e01cc5958acd09b2157407d85ad164a1bcc49180af0a02208c41282ef12023914594800905f205d479c8172801301cc5938b1d01f616b45928b2b159a248c28085050bc22094379882305de2ca40ff8ea915d211541f48d8f195a1b7c2eb81d5015e35ec6c38d9b1b62002c2f28e450bd2002435c855d12023b4c7c384d91e46330479c8173102205d4010800507021ebc1a383c9072a11bc02989ad136614642a385451a663d742fe841f0426236c44e885d0e2e0eb46dc80b310c905d618f818b0136160a0b9cb2703fe3aa422a8e5907d2363c36f85d703aa35ec6c38d9b1b62002c2f285e90be23b4c7c38f230cbe0a9c6dc8f5d111a1af47328e7b0c0218dc4248e4d10761f5c699821281f71b7c2eb81d5001601cc7c38b2b09b23c8c593855d164a3b4c379892307d22ca422a81ff0bfe09946c78ea9104620946bd85e505de361c72c89011c8a366c6d885e90be203ec17c831f1e72160c04d818b0cbe0a9c6dc888d0d7a399473d86011eba18dc699884904260efc72640fb80122c740398b2b164a1bcc5938923165217fc411882505de1ae42ae8901101e03ec5b88189031e1294010838103721ebc1a38395088e01342a2876b0b0602841f9882e81f701cc5958b27164a248c59485ff10461bcc4128cc11cb213641778e4507d232b436f85d703aa002c6c785e504ca35ec6c38d9b1b6217a42f8855d120207fc754880f1da62c747c380091a66084c3eb82790d7a399473d860101f601cc5958b27164a248c59485ff10461bcc4128e5909b20bbc72283e9195a1b7c2eb81d50016363c2f282651af6361c6cd8db10bd217c469982130fae09e435e8e651cf6180466081ff1d52277c22a8ed3159a3e1c79185470b5617f446d871709a216cc72688491eba18dc79c40fb8ed20e541c0831f0e86173415388cf1b72136c41d87171c9a134442483ab1006229475a86091eba1072059c5bd1d2901ce58f8073163a05d40598ba3164a2ca431988810caa157448080fb0d12248c2a386710ed206e41cf88b681f701cc58e888102e605d405985fb0caa2c943198ea917460da46a2855d12021b7c2eb80c903aa362439e800b0bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x175425341418eca00040a0817b032e14fc18686e6830f0b2c0c381e4868f014c1a3457b9cb21b0473285eb0e060f1c4008eb50c120e8c3088ecb0ac202647a28f55097a0f44148884f09663d447a08f2d09ce3b1c2bd8eb084b721f412d458f8012094c590458b854205f2295cb1d04a6220432d88e2896b10e45c68674880b039c13d8277055a2c7c073827b171e10062af86750a922c8459488a104350c3e21c8547055a1574187437b8dfa2c82187c3b11641039e00480e682bb39340ae40e781ce2ca207bce5901ee17c2073c58b061e07841908b2515da2c842d68b2704f609dc0cb80670a562c7c45089cf0b0a122c2398b1d01ce16d433f855f031a14c42a383b0861f0c3c2c38584861f2c840f08321061e16b41398269163e22841bd848b091a1ffa1bdcb25125e2c7c4e78463087a08c41148489096a08e405282c709ea014c200840506f5162e595848b091a1ffa2c2c1ff164d15ee726857a861f0c3c40e8b2b091a122c3ff45838aba1d32187c583163a031c0628b2508e20c3a2c1cb25136a160a187c5ad061e2ca22c1cb25122e2c7c0f08b25139e118a149c29307d216ca2becb2715c216ac3ca83a48af7212474e45779b1e1dd2269c4cd0fd9079e0f381e488131dac11740a7814e009c0bd42498492134c031425b8d36096a1b2c65b0f89090e163809b045e090c02f871104c211341b28408807f084401f859c8a930c843d28b210aba15222b9c1af0a59045608f84f1022a063228dc51b091611cc13f4557849a155a2b7cbcb0f85159e49185fe811f04a44a7898703190126024808e84032c7433c88910d422eec100433d9656277c3f5415782ae0cf22acc65b0d89155e03180030492062a1acca8b06b1154e59086670fe60b6201ac0c7007200d22a8c1050dc207d2299c92f0a650a3e13c828e80cb0224032441d94fe107229cc25d046114d66c78774883b1074593453395da10f45e885088a1f02241088acd0b5e1412043c09b010d058e00f801b03462c7c38d8162824b1654092871c8a17270c56d8a7b110e143a172c5b105c90a7e2e2829e89f3175420844f7963a26d434a80fa89e71a3c35684f8899b1b7c04044a9851a1c22250c0e301e20b9c48d8948892f03cc07888db163d123e0ea8d3303bd034658e869901a10e7e190858a839b0734590427584ea0e7a01ac011006907b613a81ec82e705cc592426b84d62c9215dc881057511be19086b8856b0ad459241758dae05d219fc33f1655110e19f8b2a849f2a2c12743bd96560ef42b9443f957e2caa02bc3b300ad01ce2288072887b1664595442f803a00640fa44238046007c0fa41d9832e07642b743ed807a0402016c37d005a0dca1edcb2713be2b3c31843b1910209421d7c5131026156215eca7d158e0af21d0ca8b0d990e664ef859882272c8458f88a1163e2c8433384f102260b645944397958e1e5a059c0b31655079e0f3802b0f310c061bd8b4f06f90bd63a0852c85bf23cc59542db865a04ea15ec8970a1d04ce16f82f4822f04cc08b42bb85321c7a0f7ccad163a330458f83ed0e2e355c6ac810503de22ba150cb1f0cd21bbc24b41e3964206f42ae82a7039b078c0f380470c4100ae0f3802b0399095622884e084a722043d2873284a31e9437c423d959a0e5a0fcc56702f5070e3bf82da836f11442378b4f06f5055e5408b268277151c297408b835e14ba040cd43164234cc26f886a80d70a342d786f680cb16bc3aa406180820c0c0be40298bf62c8c5928b1f0de60fa403080291a66077c0ea8cc101f2084c6c4873d0016177c6dc888d055e363c035858f0afa161476985f51746396409d8e9504aa0c841d88b211a862c7465684df0f4a145c15b80d507da07e42648d7b060220ec41288231c9e1bfc36082ef0f16399c4018e9d1c8a22942f58eb709b217041e386091d9a1c042b084e705860f140408ed30bf636e469981df03aa330407c82131b122c8c5928b1f0de61cf4446813b04aa2c8426f87a503f220ec36085171a860adc1f683011c9e1e2c37f88031d2a3a7475b84c91046209417788a50b823b342b0870109ce0f1400585df055e399c2f583c70c120b0c26c8e4515622a9c6bd83b1195a2c7472c83e91b1e01940118b271e461adc79686131e8e2ca47aa810b09b6070c2e58f51098a0f44133884f1eba12ca032c2bb164a04ec4d689b71da617ec6dc8d3303be075466080f9042636245918b1f0de61cf444682551642137c3d281f910761b0428b8d43056e0fb41808e4f0f161bfc4018e951d3a3adc2648823104a0bbc45285c11d9a158438084e7078a002c2ef82af1cce17ac1e38609058613647228aad15622a9c6bd80650c460ec458e80d5114232b41908e5907d201840148d8f0afa17bc2fa82c70316001404585471eba2c9c79186b71e5a184c7a38f55097a0f44133884f09663d447a085cb1e76070c2fe88da8117022c0ab8361061a157c11383d902be2ca20abc2c703160d84150822700a60944594408b8886230c11c8253035a0d8401d803903160b7c0bd408188c611444e78f5d01022a9c1aa807d0e1e1354113832f0322155a040c755042a08dc11e8081003a055c0e18f2f1e8e185c0db408183161044045808085772c944db85fb16462c7c379825516421e9428b84c9104620941778ab1154e0ec458e80d500d6) (q (ReplayFast.packedGroup 6 0xcb433a8715046a2c7c450806b076e1382035c54900d62c7c09e80f3023e091433482bf11fe1e72035c553164e04d43148349028e050c0a480b9145e1e2421d856d00d618bc3de811b10e508d613d8225065a09dc28f8715022607e458f8b1d065a19d45928b290772122459388a10a9218cc09a814702861f64517843b080a18bc34a87b4844b078406c4223831a11741d882230e9907e608981f91046096c0fc8825164e039c59489df0a3e2c7c450811303c20cbc1508669023e08d435d845b048a2b3408541f983f2248c59241f983c22c941898b1d164e044c28f8b1f165222843d2822510ee0d6423181f914a2294c17641f9963e0c84112887711062c9c59489df018a031c183827703f22c9c59489df14ee26b427a41f986ba089c5668ac10a02144c51a8a3b08e20c343de81f90ad90d765938acd0a210cee2d6852e8627078424c42e58eee154214ecacd164d07e630e82c903f109ae238842884b7037409e870c83df35ec1f484b8833f0adc0f741998caa18cc0c641139652002408941419e46361426785e9028217c414e411383322c940638113018a11c459580e71da6147c58f8f5d164e3aa40f0825b0c76067c270425b998203e42eb81d5001603246c485df16563e1c79c8b1f164e11547918e4509b2020428b8d850a6a35ec267827907d239642f486bd0be2399473d86010c6e212472685b31b1e134204bc097063d08164d989ad0665070e59289b71246118a0cfc041065e070c1884199963e147c4508f5d022616b4593827b04ee07841348b1d090e067c59280f103323914190825b163a067c089851f0b5a2c7c45081e1090e2c9c7ae827301e218a40cc855f06fe1e44102866911022c745928e45137606cc225826b08420d7212dc5310a8e0ec4172818c83330784139827b01ce3aa408985ad0a3e2c9c58e819f163e22842438f5d01e218a412d8071164a3964660833b0abe15741bf84cd0f1e08143ed818d06ca0664383831286cb03e42eb81d500162c740648d890bbe1cf42f483890be201c42f08b2702162b840d0433b963a2c7c0f0827304ee09ec0738ea9022616b428f8b27033e22842438f5d01e218a412d80710bc22c9472c8cc101f2175c0ea800b19561cb40648d890bbe0c8426c85311a66151c3d288810e2e0ec46c284cf0bd217c4189857d03433e2426c8ed31e4613040d08279078e1af47328e7b10023ad430483a308ce1a12189caad04490b9658e88810f4a2c9c2ac8365062e233418683550dba1f6212dc0710bc22c7c450822109e2029402983c906fe157c2f0832104960e1c1c0845e83332aac19d40f1963a2c7c45080e71e462c9c13d827303c206643a783d50442113405285d5045e01b4078887d04b61d2417289c706420c4c28a81ac81e32c7458f874f0442048c75f85d5114203cc0788b251e7211547548493137614aa249ccc101f2175c0ea800b163e03246c485df0e7a363c3eb8279055e35ec31c8da51da63914190831303421574269857a83433a54212833e833f2c740f084991655035e0d0819f01ae124c24880150022034228fc009164113d61c98b3715862b02272c48506d5078e590855d04ee09cc023802b09ca029c590855d0032007402381e30066092a24ccb251246147a226c5d5045221ba18ecd8f052505ae0b5875908250ba617d82e9063910962128b24870b113459a43138332047c1638498840b047c27a8629094e1784038412b8b521a22090cb2713be233410287e1061a1df2089c1131c8a2c9413d81e10d8e1382089c27704f6039c2c282ad1b1e350c247800b1642137c69981df1a9a222c6c485df0ab610e42a2853d09b23d7475481130b0a2c8413d887b0a9209dc21c8547164e1e240888b2904e607841c28313159e20743c4887b0d3e210c090812b04410e1659383410f122cac1dc85d50912081c5928157045e232405285970b15044e6bd873d0bd20fa43eb82790d7a17b42048113079a10a41b88f87010213442d98e4d0f163b4c4248384822709dc13d8b29164e277c2a484390a8e3d7474a85fd1a86123c0058b2109be34cc0ef8d4d111636242ef873d0bd209e41f48d8f1e722ca41b8808109a216cc073827b164e11547548f2303c23b4c089844f0af5102659084df1a8634cc0ef8d4d1116123c6c4873d04f21af41f4800b0bbe17a46c78b271652115479c80e71d523c8c13d827316563e2420281fb0baa3a547698371010213442d982b91d7a1b3c1f084088b0b09ec13b855d0559143658f86290826231225ac4290a01101633e8b2a877b2cac1688b9507790a3e2f085d50a19057611d81e482833e1c29a828e81cf09ec13b80e7096a1014073827b04e605042c28b1d195a3b4c0ae8b21163e228459585491652154c2ca85d5077916565928b27122e16520aece451a86123c00586df019236242ef873d0bd22c8458f8cc11f122cac7ae8d8f09b234cc04082d10baa0ffc26f8775075208a411782791d2a01b435e8e59115e17b47328293078e05722cacb251362234417388e1129d16160a08b2b16421014073827b0b0a17541de4585964a2c9c48b89b504a623840b241418282031c2c241418282161658e82c5163d050613d80e703c20c8413b813b055a157c13980c5163e2c8437887a5164e2ca44ef8aed02822ca45928b1f139e2c84150843b0b0a) (ReplayFast.packedGroup 6 0xac1d2830d04220d5418b40338012123c36f80c91b1213346c284cf164e15dc13c8e5909b200cc73d8e650d7a29fc7224033803a2cac245848d163e396426c80091a86123c005847319561b7c66080c91b12177c2668d85099e15dc13c82af0be200fc3008d3300660074595827b01ce3aa47c48f5d1da601ac7918451085e108c408860307461a142b08ecb1d6a20040128e94807f0024247800b0dbe03246c485df099a3614267857704f20abc360822309b2007472c8009091e1b7c0648d89099a361426780e7164e2ca42bb82790d823b4c7ae8f8908aa3ce47918ea904f6214c7268a7f1c8900ce396831c80572c7422b88790a9900962ea83a910ad007659285ad003a2c9c11e8009091612345908473163e05d458e401d805639146c783710bae0754005881d07d217946bd8d871b3636c42f48025065e0644593801d0abe218c190885d09b216b459484551e723c8c0738ea900d609cc2ae85151eba0324590821b0fae09e435e8223006603147698b1f198211c44e589d10cd210ec7c38e5902921afc732823b047239ec45782c70c020e5431b82270d0e0a742d980b709a2288c1d6807f0e760af2019c8631652217410d8b21164e16b442c806b163a193c58f89d10cd206fc2c489970fea0af41b5813d07ce0e5c0a6402b804a0074592855d164200ac1978041163d00ae00e8b2904d200ac5938b250b5a031c0628471047900ae58f8b1d0abe2c9c53f865b0aba2c842f388a10f4a138c195821b090a0d54090402581be0384592802507c6078409c4025803a157459087a50abe16b45948b2700d624dc01f801d171e1454594806b08a2039c1348273004a00742ae8b8f16421e9428a85ad16522c9c0f08387006200ec2d88b1d11021cd43f78acd021600ca012c025004624dc00085ad164e09cc56688c9101e02dc58f88fd08e6019c3a14025926e2c9c59482fb00560cf4012880f07762224252403f959a042c46480b714a6294458f88a11396274447e81350ee60e3c06380c502520cdc2388a230e7500ce4da8124804b0bec42b840f004a0be4244851c8057164427c40258b5a17842c3843e803b01ac0128b25008a010c5948b2701ce09dc139801d004a0314022804300260034134827304f600ac024881d00661784556822f0452035c036805480672c945948b270066161c2574033845e08a403681dd0336067406b81810afe05fc01f402b80d600ac1908072805709cc03580e7004a010c0628b1d164a2c7c22885ad008a004c0158b1d164e01ac4e589d1165221e452a8a5703c20662015c0710bc208bc11483c9080e01b4027818b02ea2ab406b8027093d0076590805f00ea006400e802b008e07340198321049501d622880750b0e02e43ad407588a220542f084ae80bf01d4590405583ba066a024cb1f018a05d458e402786422402012c055014e01ac2288027014605ec0128b25163e11cc073827704d209cc1bb80a302f606442d68b27017a0e1c17c805f0092161c2c8857f012201b402782c681230e1c11783eb09f201a428b821680932c9c56680a302f606442d684910092024424a4049963a0be40ba881d10460c4418f843f0bc2117c25283f900d2085c10c8b57009102f659080bd159a02e40ed85e1051e0dbc21f40b98136161c2c880e880bf0e1c18f81e480ab009c17c827704e6019c02a848d0642019c01382f916522c9c035845104ee09cc13d81e504c214c43ea853d0a8a1dac1c881a500122c943d28567095e216442e82b30c8a014c1bb4059963e2c9c46885110b5601ac0f08473164a2c7405c89cb13a221e202ac15d03cd009e59280270bc2161c59384af1651009e035845104e6050401380d1164a2c7c5948b2703c2015419e881d1272017a02ac06b08a2016402a41419642078c02c882a826f0f0c1e0821080bf24dc32e4055998203e401380d1163e363c2eb81d500160fa42f28d7b1b0e22847ae806b1cb23b4c5938b2908a2039c754827704d209cc13d84d90642076c016837d0faa14c40648081094a1d0c18f805f04a2015403482190f4a154c22780891d2a0502013c06b08a2009c23840d180d6114459280270b5a2c9c42c8471047902e658e8b271386234431a854d026e0632013c0270171016619081b880ab1bac01281dd00aa016406842258c9e1cd2111c5eb1cb239920fcc6df056d06866a6888a82931f9c18d41478abe15ca0a2c023003a0ba207ec35501f9050e576891b158104fe2aa8b1c827b2c7424283a682370a6c1558b3482271c9c59340f3964e278436940f19b3636c202fc3451c89013e027805f081902e6012837280d7147c0fc8b2b00d61234245847316523d74078827b01ce07e403585ad16562ca4245848d08e62c7428f81e1163e22842438b270c523aa40898cc119563d746c780f90e5a175c06481d51b121cf413b80b91c8a03cc7918f891e72115476987a50016177c2f4811b1d2a04f46bd87d707d209e435e8e451d5234cc38b84d10b660ae475f8147044504f658e87a505ae088a08dcb2b0baa110a079c0f90bae075400580c91b12177c2f48b2b0baa2c9c3c487850fae063413c81450d7a39bc72c85ed001213340d040b9963a2c94593831714fe1a541d2877f164a26ec1f18651027e112a035cb2904f6039c0fc83b909122cac28f811304ee078421c8547044a))) (q (ReplayFast.packedGroup 6 0x20020eece7d1005075673e8600839b1b0411141bf8d82399a0cfc6bd0445067635e8e668337123c6c34199891e3622005c48f001506460ea8d86830f07546c4418183aa002a0bfc71709a105de38b8d8482df1b7c25d416b8dbe175a07cc0f9097505a62a3855f0a6d059e13a829282af055c593415d8dda13da0a7c27504bd05261cc8b2a80571bb40154145883a2c9a01ac323006904e62b38b2a820f14cc59540e9820e2c72019cb2b0baa0ed4019405380a6097427840c985f20512049c16902d5020658f815d0dbe175c0ea8d330426362407480c901020494722873d096e32b436f8d330426363c3ba82a710f633040a787171a8a024c32f88ae819336e436f85d703aa03240a440818dbe175c0ea80c901d2020409c88b9096d05760928e45164a1b9458f8009164219bc024881b103206cc1fb414981d20572079c0f3164200240a480c901f233020a4cdbb091e03a40f481491119053e36f819e82433534090888a81e7053c36f85d703aa36e407980c902b9010e2ef8042829f330407c85d703aa0324074814f003a36ec0f481491119053e5928cc101f22c7c28b814e82bb07a40a4888c829f36ec2eb81d51a66084c07481e9111a04e404082a7037a0a12021c04303d105266c4873c8283363c1f485e4827b03e42eb41399b12361426741319b1e0fa407841259a66077c0ea8cc101f2084c0748d890e7a17a2090c24d085e1ddc12440f39b1e002c1f485e481d70754074c00b1b12177a073c923164903963c8868d164103862e2888481bf1e441ee4073913601ca06bc43702cd034658f86f3164903365668b26817b248c1db40b982d60eb2053c03d0f89028e5938ae101e502465938acf13be0f6c0c68bd50a95023e7a68f4f02b1021e11d841b010d01fe2fd82f480eb201472c85b680e705e40bb816f02d21fc43b9857080e315bc3e4406b811211e2033cb2714fe17f202fc35500fa0bc202cce5909b217c202ac1e5063e0e3420f404f8cce150a024c8fb0ca1011e5908d4309be0682021c73d111900ce24d8ba3061100ae49c84f2803b007413d82770872151c7ae8043164e2ca41b885d703aa002c019802b1e721364156855d0102094c0648d890e7a363c2ef877504f20abc59281e107d2363c59389df1da6115479180e71d5209ec4708689136a248c34e8e590be2011c21484b51f0e16340a88d7b1c8a134435e85b31145011e4408b2703c21354234812d0e42193c58f8045865e05d2021c043164e011446888cf164a00ac4da822704f6039c00e83b9165609dc13981e1076e175421c82ad061e0c84066858f0ab60634440869d08d204b417885a3018e0394075872f06ae120c0c38242808b09ec00e84048087010c722827b003a0ee4244837116522c9c13b8f5d08720ab42a38009019a14f42ad80810192044c3c484c11af61022021c27b003a0ee42448b25006600ac5948b2704ee01ac4dd8439061e151c2a482531102196c33587c7080a1fc43fa850b163e27444e58041166e06cc047403384f6007459083210ce900ae13d801d005610140048b2916422c7c450801d04f609dc21c854700560ee42448b2704e6078401987890cde03cc3e082ad0cd2157c103814880672ca40048b210f4a2c7c450855309be350c74a801d04f609dc21c854701ce00ac1dc8489164a01ac4e589d1198232b459384551e723c8c75481e1009e27844f18be5008e23444d88041006601040984033822606cc43987850f7a0c843d8808f00661c540a780488067113c6bd86df1a86032459084df1d2a2c9476988db031a13342608043008a00ca027cd7b0dbe350c0648b2109be3a545928ed3164e1154791810b0bfa0d2446d844f099a1304021803311a2010433587ce8093069c3b9404780562cac13d80e7003a0ee42d18d7b195a1b7c06482770872033458e8b1f19823b4c5938b2908aa3ce47918ea9055a0c8429e855b008e2c742ae855b0a9e226403f4047913213040198401089d011602087ce80671b7c2eb81d5001603246c485df0e7a09e41578f5d1c8a00ca021c6df0bae075400580c91b12177c39e8279055e3a547ae899b132e04a44688e45006715ec699825e8057007413d827701ce3aa45948f39163e2c9472c8ed3006600aa01fc4cd09a100ce5928b2713be1b7c2eb81d500163b4c22a8f23159a248c0048d8f1642145c6bd80c908520fa425a8d870e7a1f5c7c385e5104a208c266827902e613441578e451eba16cc26c86bd1c9a17c4429402b964e277c36f85d703aa002c72c84551e463a5456689230012042c6c783211642228428b87150f4a35ec10d81350aa603241f48d870e7a113c3eb85e5099a09e426882af0b661b041118e65078e1c0c301880107463ad43088ecb0ac202647a28f551eba12f41e88291109e12cc7a88f411e5a139c7638eb11d3a1a1c4d886a6803b0074595802b163a031c06284708057002400e8b2b091612342398cc1163e01ac59289cb13a216b40f0803300562ca459389b5007e21f429386a1077e170c2be403f8e5a2c846558d4309be34cc154402b8012123c005801d1656122c24684730dbe2c7c0648d890bbe13346c284cf03c2039c5938b290aee09e4157806b164a39644e589d11da63d747c485ad08aa3ce47918ea904d21b041118e650e06180431b8687136a0164285848915c2) (q (ReplayFast.packedGroup 6 0x16e42df88e70fca110c225829105e23d443548ed3030503ee5928b1f017a3a5459084df195605ac58e872d19820e640c3873d03020fa46c78d7b0d022354157803f117a073419084d91a8617545948b2708aa3c8c7548d3303de06fc46983c702ba2c9c4708b1f163a1b644da847b06422c8459489df0216117409f81c7038a06bc47685a70296157c13b81690a7a17f41a481cb01f6000c32a8553061a0d5414c825d0432036c18f876b088e06e20aec1fb077215d423c83b50766169c351807f1d7a1b3c2ad854f07c21dac117414b85922c7458f86d9136a11ec590845d0baa2ca422c813507e203ec0c6825d032e000c32a84a705aa1d0c1b383f311c904fe5948b2713be042c58e86d9136a11ec1908b210e2a04ec2fe834902ba19541f382990506097409a86830f6e1b9a05ecb1f0baa02f400482a70e3e22fc0fe818f045a02841708b27163a224459286d9136a2b8432a847b07ed02f658f8b25017a10a45948b270686277c3c48b1d11222c7c36c89b5013a19541df813f05ae11ec31487570b620c84242877b010e00c40d182c6817b2c845938789163a224436c8b29136a2b8432a83bf027e11ec31480bd0b5a0b5c1a4848508ba29f453b87bb0f1e1e1c22c8847074102f658e86d9136a11ec5948b27112219543148ae10d422c8405e814b06421fbc3c787871066080c0d7845902d21be2101cb2916421e3c58e89b506421b642068891077e2c9c156813b0abe17f4317820306a61c9418d448f86420fde5948b27037a160c1fb8674890f1a8c0f844838fca110a23cced303e23ce21bec19b06f911a611e819888cf0c1c14e43d59d5213ac0c186ab084e16fc0fa83d488bf3aa41e684d9086d093e4e6824e854b39647548e4507d2363c3cd82a51d5213ac0c180af848a02ba0c0cd8f07d20602123c6e3081908c61638189048e08c21f8c3f116410c5e142831681f72c7436c80fa88b710743c081d482972c740a5880688b312ac5d9821a88af10ec35482671ea20bc20f8c561058618441b581f104cd11367a8844c827f04fc58e43c9860e0f220f8c7e5088609820a7c14f06ea393c0f843d19eae0f4203dcf5700f511367ab84c486e33d541b8444b9eaa0f42221cf5500f510fe7978f40837f393c0df436b9eba0daa1b9cf5d06e510ee7ae85ce870720d41c141d583aa0e0a1e3c3c7070510de41a8602883f20d4302441d83aa18120bbc177099d106e43084ce80eb01d474f440f90ea3a7a1f6c3ed16390f3e1e78b2a881b103458e42eb95c2248436442d3912226d41754229919208a2119c2d304650bae350820f104e0baa204cb1d0e5a32ac204440d8c9e19da204ce590da9101e75483cd0d451006595850917ce140a09fc6a1027d06d675483cd03690c762d0831c87f32c7c4e7867e86f7157c2ae837a87ef16b41a443eb803200843208b7110550f9e58e86d711021952144c28916450f8e153865e866f3ac419b884087bb363c1f4812f1179012659283f700920c421edc2ab073d0886358822087ab0e7445243cf958a207a097cd43025e2c82121ccab04862c72122cd7b0d56109c1a2824487930fa446a412f9a66137c097435986b23a721c7cf2f071d0f167ae8f2d071e2ca479c83c308aa1a4a1e1c0990c2a115479d43bb82d6011a1dbc1990e790d8e1c3836287630dbc13343ad80121e4a1bcc53d06f10e9e3768766874b08240c642cd9a6605ba123c247059904866c78223024203c21cdceb109b221021cccd3301f10e36796838c85633b1c15843978b923d4a1c8c3c50c250e3e1e28f4681330264309438d81323d1a1c4ceb71d990e0e75a860687033ad4766418183021792005c00b0bc90dfe2ee85e486fb002c2ef43778bba177a1b9cf870c310dc67c385d286df3e1c276436b9f121862130cf8909d9036e2ad8260806b036c58e402b904200aa006c00d006905de0b7817686cb0f1c3024141801605021aec47105590cae17188e4859b0b341634105820a1ddc1954241848208c21acce4f10910d166d2823f1b450cf6011802107350cde00c801b07350cae3b881f484b319a412c4323998212fa18ec5c70b390c5e03a8e9c8627207459542b79b1e0ada187cb2715c2232405b420790c2081a130c5f504c1077643a81dc861723a415c41e19c9a0782184ca610ac50ade43082b6860f218445941e99b0607a20f0c1bf03c10bee26c86a485eb1e6c41f4033806611c2178c84f1eba12ca0ddcdbb003a36e206ec5e108b2129206dc0db01ba06ea174c0e715810afe6c783e911510ae626c88d2830b0fa40c242b79b2e0a761f4879a84cb29fc37c845d04ca0632149c4d71d523ac20cece4d03390a3e53f83ce850b393c261427b96460c2c5bb84fc84f3137c46b885a83c3078472c8e6084ef157c39f427592562372134c8a10f4a04d2117c11b045d097e1c1844706f9096e3c48b2684a706cc234420d901e2c9a0b7c16f11161ecc39c81f88417082c1068100849b089c2b44249964e23343ec4245875607d442d4243963e33043968746847b34cc07c42359436288c2b6422995c225220ddc1bb110212c2111c1870e79085e4488558825f07e442d4127824e04bc3da4213847e14ea103cd8f07d207a66cb88d481f303e444587b30e72235a0f3c13d008d078e69984df11dd010e2ee8042825724ac09541e19cfa) (ReplayFast.packedGroup 6 0x135c09081e106ca05a446588411cb21aba057c4d902ee39140928dbb00de350c0578d3303be2c8426f81a103321cf4446819f01822ca42d68b2715c2042c74a8f231da63aa472c87cd11a60f1c0b486a30702109c05e8eb0815f2cac05785fb0779061e6dd8b1f11b60c8a057c06f015e3a540bb8e451b763b4c06081211e462c9c26b81251b7634cc0ef804703321cf4446819f03c20d9426c81691196210472c86ae8307330425f4181922e0b4a090c3450f3503066c780c081ff110c03d84551e761aa2060ccc101bd02be0578b2b0bf61012057cb2b015e17ec0e381c505920b42057c06f1a862cac69981df008e066459084df1d2a3aa40bb8e45024a17ec6dd8ed308720ab45948f390a8a03042ad8b271e46115409080ff111a09f415b829b111e02ba0bbc09d165105d674a81e10d5e3a541cd838082e7235c23340bb96561e2453f830300822cac4ef8acf06220b7c28288210ebe18b4463876c810b021421880ba82d32ca479c845503e10186015806082ab196429040499d621f9427580488177055405d41599d5207741c180fb0ac2101c1c08e95108902be0cf80ae827f3aa41e684a281ff235c66040df83ce350c5908d3309be235c41b406f82d217cc2fc832109b215740ac8e451e462c9c1d68b2b01e604fc59289231da60a9c74a80091b7634cc0ef8b291e72115406f84611d52178472c89010be2330407c81870e7a22343e688d3078e03ec2b086a3102201bc0c4824080df15743558811111e08c4037853d01fd05a6004877882b30eb4595813f164e2c941988923062a05cc58f40fb874603ea0a7c8cb05260e220a5cb250d160cd458f413f96522c9404e83ad16562c9c4ef8acf08820a9c2ae83211246203c48083e3094a032444481590ce504b612f839e81d7248c43340df875a2cac567892f029102be0eb81e1090d01262218456808b3a5472c8e450d5e210475888eb015e239a019c033164d00d63a0827e806704fc004813f00662cac01a83cd163e2c743968cc1195605ac1cc81871a6605dc0d88b2908aa03ac26c8e591d522c846a184df01be05d440e88251b1e081c15481ef055e0164769804911d2117c42688a51e460e8c0ee840f080e3ac40da84eb071a04b201ac13f163e0024590803316562c9459489df159a042c06f87a507ce2c7444080350c52117405682251192011209fcb23029e2c845948033163e2c7409f8f230e5a3304655816b0732061c699817701d636ec44682af00b2396426f8d4303da23a422f83cd08aa13647548d8f07d212fc426814b03ba103c2038eb1036a0a8c76984eb071a04b209fc13f1646053e153855d00662cac58f832116522c94491814f08a2203c0ed414b9642137c6a18b1d0e5a396465588a50b7208046bd413f964a3aa472c8e95163a2c7c3968cc1195605ac1cc81871a6605dc6dd888d1642137c6a181ed061603ac157805909b223a41c18f231b1e0fa425f814b1d620e041518b2908aa00cc09f8d7b0b7216fc473809906e6099c1b784430fca3ce209fcb291656277c58e82eb027e20c207dc7e5013203ea0aec24509b20f920a7cb1d0db226d44918462829734cc6a18b21163a2c7c3968cc119560c5c4208e45029e085c6bd413f963a26d4123412d872203ee2218371076102f62ab82f480bf2ba41ec404d9e460e5a019c0330bf62c8c0048b21163a00cc1b48b1e806b2c7437289b50d3a00d424e812d04a500ce0198b2300122c7458f803307de2c82019c5d500be0fac5928b1f163a26d436c847b057619541f18b27017a0c842ae82c7091e092c24488e1009a00ca05ecb1d164a26d458f86d908f62ca459382bb0caa06f42c1868880bf017c05e8ed316522c9c1a189df079a2c8426f8cab02d62c7458f872d19820e640c3873d03020fa46c78d7b0d022354157803f117a073426c8d43164a3c8c75489b5159a042c69981ef037e117c1d18e59109a07742038561078a13ac758840f114a102432d806709ca36ea02fc05f1e722c7c05e8b1d1d2a2c8426f8cab02d61cb46608399030e1cf40c083e91b1e35ec34088d5055e00fc45e81cd09b2350c5948b2708aa3c8c7548d3303de39640df884d061607544208eb107123b4c0f8405f81f63ce4246848b0b5a2c9458f80bd163a1b644da8e951642137c655816b0e5a33041cc81870e7a06041f48d8f1af61a0446a82af007e22f40e684d91a8617545948b2708aa3c8c7548591159a039c0858d3303de06fc46983c7027e071c0d787410296028472c8a8b1512032c42688411d620e24151861102ba36ec0dd8881064e167c15e898d00bd057626f8b1d163e1cb46608b29164e11547918ea9195616e42df88e70fca110c225829105e23d443548ed3030504fe7548cab02d62c7458f872d19820e640c3873d03020fa46c780bd1af61a0446a82af007e22f40e68e9509b2350c59084df164a1b644da847b16522c9c69981ef037e234c1e38f3902ba157c3a68e590d1204fc1f38dba82bb3aa4655816b163a2c7c3968cc10732061c39e818107d2363c05e8d7b0d022354157803f117a073474a84d91a862c8426f8b250db226d423d8b2901f616b45938acd021634cc0f781bf11a60f1c79c8e59027e09a46dd405f8d9a017a09fcb29163a2c7c3968cc107d2363c59384551e463aa4655814f10823ac41c482a30c22)))) (q (q (ReplayFast.packedGroup 6 0x28a083c5790ea903ce72284d9024a17c205ac0f91642350c26f8172805b0c0401680b481c703e40f440df9af604f40c881e70e7a350c5908d3309be235c1e440c1995a0e7203dc16f0d0220dc6bd81f9014e350a026c43f00f6013403c40bb81120a5c2dd8214814f00ac0048b2281472c7c01982c51639020620381b5027e0e8c040409d909a13640ee40999a86029c590408191561aa41c880808123101c030407f915601fa03cc43b00f101fe22186a9087601fa040c44307a201fe7a8807985e2099a031c063164901be0158b230012145c590406380562c8c0048b21163e2c8c43d87a511421bcc27740619d5205d2027c84d09b22102024c7a70f4619ea015c081164a01bc590802b0a2e2c7a01ec6c3074900ae5948b1f01022c9c567804f0056096c2fd8441075201dc031827d00c20a6c1558157044e015c01e828d091a2c8c28c851a807b2c9c0408acf13be1104030867314a6294412d8157044e14f42a285470bf60c84592806f164201fc38a831d00be0ff459a804906be069401e82f30631018e0e381c506561d02030c081164e277c2fd8321164a01bc59085310a5e157c238805f00720c14024836d06b5013e5938b291a6636ec0378cc102ee3ce458f8b2500de2c8405d808101e601bc6a181df1642137c0d083b7111a073426c8e451e46277c5928107033a115476981591cb21aba024c145118e2424567878900c209240a282f70e26024422e890b0826013a015cb2900de2c845928081163e2c9c0318e451e4634cc0ef8047005600a426c8dbb01e63b4c22a83b70182223472c819f0f9a3ce402486af068a1e6a031c04100c500ae0158b2880c70c5408840499d2a234c08f402b9e720204593802b013a3914791845509b203cc72c85f100de3a546dd8ed31a66077c02383b7018222343e688d3026a0fa43cd402b813a3914593808113be2b4c3c482cf1e4611540378b21060613640798e590be2137c58f8b251d2a36ec7698d43009234cc0ef804700f2151c0ab85fd044e028c071802b00c6113c6c783b7018219ec3cd888d0e320c2c3578cad06ca21041d188cb030e158445280990b8213ac1c684430876099c1788f510d523ce2051c08115a60b3c0378b21060611741a487c90aa6192c12e867b04fa064c0e381c511c901e603780811a66077c0238049013a391459389df15a61e241678f2308aa13640798e590be22c8426f8b1f164a248c74a8dbb1da63ce403c88db0146038c031844f1b1e0edc060879b111a0c2c357816706ca21041d188cb0c2215843f284430876099c1788f510d5213ac75885c11d52229406f816481472c9c04089df15a61e241678b1f013a012403c88db06423ce40378d3303be011c7228f2308aa2c8426c80f31cb217c474a8dbb1da611741db888d0f9a234c0c686670aa6097413e81c7038a059c05181d904ee122c238807d0fb9028e037855304ba02043c48b2106062c940c0800101450606037855304ba0b540bd4165995a05920b3ce591c8a36ec0378d3303be011c1db888d0f9a363c0b3861119820e8c0bb86af08b5059e722806f1642137c74a8dbb1a8622446568cc103da12fc18b88a50b820e242b087e5088610ec133870b05e1028e569876f02fa1d7c1d38697046501e6190808100de2c840d1854b08b2089c2af8277072a14c4245848d0b220b1c3a0847300f1012604e8e451e462c9c040845500de2c84181878909b203cc72c85f109be2c7c74a8dbb1da62c946a181af0f4e09f479c829b055633040f3846902ce151c2a2853d1a66028c33d88d70ebe1a5c330841b02ee3aa444686af111e075c0ba804882cf06bc190808b0916123437d41659a6636ec6a18182826b1abc08fc45b1082056407d84d7117501261d185611082184402441118f122b4c198828e81bf26d42568164815f10cc1c7843f0c2a01ec21d8267009a0bc2040cb2b0bf602042d783ca814f34cc13c408180de350c5958d3303be011c0cc8f2301be135c26c80af164e1e2459084df1d2a02047698b25165202747228e591b1e1cf42f880a70b5a0b5c58f8cc10de6228446b82070f9a234c1b28169119621043578111092e0fe408f40a79656029c2fd83210e2a071c0e282ca823f32b40b3411196421e944508553068218a422e830f04b20b62053c0af00de2c8405388a1163d029e0378b21164e037c05385ad0dfa2cac3c482d7015e2ca41a08b25122e1e9458f86f3139e062409a82e70d3e047c1148258814f2ca459585fb164e02bc0378b2101be2c9448b801d06421e2443d87a515c2175416883b907660ed41fd83ff07ea1d0421c813b02ae187c0c0820f0222029c467845308ba1a7c115820a81bf13640578321164e1e2443d806f16421e945708b2b1d2a02047698ea91e462ca404e8e451cb234cc2f881df008e06646c7818f0e7a16b416b8b1f1142154c0318cc101be23543e688d3078e05a4351844f10aa09442a583870a8e1ff20c7c3211652115426c878900de2c8426f8b2b0bf6350c16883b3076a34cc3a081df0276011c107811103321cf422781d708f21a8c46987cd040e235c660418996421fcc44a41779b1e037c14e4121876a120205ecea91d2a1a8c1c0833710a902be1a184d902ee39140928dbb00de350c69981df1642137c0d081990e7a22340cf80c1164e3a547918ed3015e) (q (ReplayFast.packedGroup 6 0x294458f8b25056609c4286803d024e15c2003c0c7018a11c41368029000e157c15640078016031c06280c304ba2ca458f8189164e2b3429e85470766005c2388b2512462c84014805f0d12239417f80e1044e0ce4056812914a2294c17680070d7e061c1a3401b9c8a3a5472c86af08b621041d1814f0c2215843f2844300f23d4415286a88017031c062847104da00a421c4005964a248c137825d005204440048b2716522c845668b1f000a273c0a18aed10c605345768b1f16422c9c2a9816705ce063435882a100950016592802904de0c845938cc1027a00240f38223163e0a6c15583e91b1e05045908f391652044426c826304e60974019806f018635ec340800511aa11441578e5900b21e9404c88bd11d2002c00c801b006e008c2cd826a804723a42a980331d522c9c22a8acd1e463b4c5928e9511a60f1c1d18611005e391435780611082158475887e5088601e47a886a909d63af475f888f089e106423787850499002e2a98ea908aa3c8c59289231da6215421b83a30c22002c01980650049002e74a88d30d4615843f2844300f23d4435484eb1d62210435780231c890016660802904c609cc3d08d4308d204c41f48d8f001608f434088d5055e00cc75484551e462c9458f86f31642248c12e8ed3005a1764002803b164a00cc00285d50556020c379892309c2070c5668321018603b404a803f034600cc00280ed04de2c943798923038601f40048b210f4a0d545668321018600ac12e804d012a002459087a5164a1bcc49184e101b209bc12e80290af2168c2c0857f16520b6c2a986890eba0aac27d860d014a02fc065404d9652277c2a9810b0e36063404684fb00a60474091847f00ad00fe16381ad06ae151c29e82270f3e10ac01f85a30b02023c306815b082100fe592800916422b3449186f3018600ac08884650a222ca40f580d314a2294c02f823f02c201cc138403b83861384656808919ae040c7228e95007e00ec0cf87a50aa622f4699885503c212e40eb86a3114a0c5c1d185610b7e170430887e5056210cc026404b92da23643b2402f964e248c011c9b10d4e047a002cb250de6248c23189ad1366138419080d9084a00cc0e1802b04c609bc139825d005204240178095000a00cc015804b00ba01442bc85810195001600280650eaa041c2d185810afe0b6c01180a5021e13ec3ae86891651008e0118acd005200242a48b290196277c2d58553085a02fc21a80d702c5001659286f304e6098c2128033038600bc080802b04de09740c5800500e202a405880a1164e0c343c282110e3615e42c0840b09f5028601980390052089c1a68b2706762b34232813b08e216440504071964a1bcc0e18477164e00cc59286f3038609cc212826307da00ac137802901f616442c082db04220c340048b2900e22c844ef805f0fe213a207dc00500662c9437981c304e610941318101007202541f680c304de00a407d82db01c200242a481871642199438d8053107903ee0198471014302842d240e384f609f40e28472806b2c8c146803480b71abc0b7405580aa2caa00fc019003e008402d40278aba009a05ec3210e5d02ae20380bc805b00b426f8b20811f169c2d1818680bf2a2c02f4075851a0a9c09a852280ab24bc0a4402d80aa00b45924055963a00cc1628b1e805b07dc6ab80e30be617e4082855d054e0c8401684510156073c0e0880a805b029c6bd819b198208f439e80091b76223472c810500420fa401689271aae015458f8d8f0d021e6c474828d054e04d4211804301ee0cf46ac880d115e3b4c5958777089e205c699860b084a118c2708cad135a26cc5938f231c8a05fc04786af0756077420e88a500ea232c2b081a501f50416016892703ea0fac1068b2881c70a34004871e80ab002402a402d851a06f40c780e3005a355c004805481c72cac2fd856b09161234239864880ab17ec0de827d0502074c06380c506b900b602a8923031e029c14687771ab2355c406844f1af6066c1be8d33084610bc6c7813107d20a9c02d8ed300420cf40828497163e33042128135047a038c65684e10a461a04157817f1c8a0cb445e819f033a15740048dbb164e3c8c1d5808f050a077420e88a500ea232c2b080fb1e7607fc016405582da06ac228818f037a10bc6ab83210aba00240c180ab05f207440e781b704fa17e402a4183814e0a34211842f00b505b60da8923031e029c6ab8d59102e07cc0fb860b085e064c0b681a9064206c433a85f30bf22cd40e081f505ca020c0c189870a4a095c1848b2883830be41c581b6836b2b245628193963e35646ab89d10381063e004818f0642066459381ff1651063e004828d031e1a2c307418f965206f42ae8009031e0c840c9802d164d06c62d6850507262ca20d2cf3b072612ba0ccc55d037a17ec160852d09161bea016c9231aae356440b860b084610bc23085e115c62ba40c1827103ea114417c802d0821064e2fd857f0a59063e3c98b2a830f111c1c241838bc20faa0c0c4df164105de0d787a507bd05d61fc88ac82e7005437d416f89b221020b3cb270bfa0dec3a6416584ba228417e41458c5211740c6878f042504fe201825f053d038e1f48d8f1af604f40c8813101c504d634586f304f5046608c874a823f29fc2a9868880db01b403486f48223186c59440a7814e) (ReplayFast.packedGroup 6 0x16403880650012011a038c5fb1b7200f46bd816b032204c4446803f1d2a0fa46c78f231da60c2c03983a3001201342b0812f00e2053a041c00903cd01061c683c301fe0102040c0f50f0a051202dcea900b61abc382815d09b220b202dcd7b08ce016a03fc0ef02aa099414c872880070604001407b83c20d9203cc1dd08b501ce1e3878106c901c61d5835880df3c8c2b082a3009b3ce45948b271e46115402640699a6607e2032cd8f0309013e69981df008e2c8426f8d4303f20c1c1ee404d8c22120c0204013802605ca020c04d00820dca022c04f0089000600081f080c72c940758b2a80c30004202405f80020cfa02ec02b0951015e021805880a734cc05a404d809a099a028cb21014e35ec0cd402b8056028a027c063014501361b7800104c100160028b2a809700040b4404180020daa01fc001068500ee07e8b2a806f2b345954035959a2caa017c6f1165500a600084fe804b0bbc5954023800207ea00ecbe91655006e4128b2a802f0004165401592462caa005c9df1655001e4118b2a800b2c94593800113be03444918139095e0f3c431885910ba2ba40048329000e05e40028b1e800f2c845748b2713be00041e78acd0c8a0ccc11a80b7119202cc3348b1e800b05c4486400181460014590800100122c8a002c00116461e94791803d07d235ec0008b231da62ca459384551b723ce46c78005163e0a5472284d9024a39640b585f1032204c444687cd001600140008b23163e2ca40688b25125e00f44e78463164e277c57680d5049e143c1868623000d002e74a84d70012234c1dd841f0d020e8c3cd86110d5e21040a7856100fe13ac2e088a5025e0eaa003c93f135a057a002cb1f164a000459180d1000a001c4d8803e800f0004594803d164e3ce426c8b231cb203cc7228d8f1e460fa46bd8ed308aa36e40038d3309be00240ef800300f604bc0c8873d0d5e23541d587cd114a027422f840f0101001e26c8b231cb203cc7918ed308aa002474a8e591c8a36e46bd8d43033604c444687cd11a6363c69984df0776000c0fc86810035001655984ca800717446a18db908ce07e2000cb1f000200cc1628b1c800300a4000848b091a11cc0248741006a001414340018006008c003802900060a343d08b2102ca2c94594805f002a00040088017019a2c9c4ef8057044e00742a48553015a002c11a82d905d219a4197401d964a00f46bd8029051a000c3d08d43033600541d980111982079c39e82ff01c20c9400b800716420594594805f018600b46dd83df05fa0a2c021888d035e0aac38885531a66002c46b80b505b20c1c0e6801c804701240148741004600d200ec1c90abe1d0400081c70312071426c80051b763b4c5928e95164200a45948f3900be23940058b271e4600bc11382d907e22b3422a8e45015a19a4072819d03c218a40be86910942006a003c0290851000e0148429003a00dc00180c3051a2c9401e802913620c8400e86751642001c02080e301b600041d9813300ae2c9c0668315044e0d441a7834b01fa29fc0be802504ea1cfc07482190a9e14a2001ce45024a17540738b25007a35ec660813d03221a2c1468b2900520ecc1928133019a2c9c79189df0376007402b8793044e2c84003810b016e017c39e827d09b62944529888d1a6606bc0cf803b0006154c025831f0a7201a4252404b9642000c2a9831f113e0864176870e80772c9401e8d7b198204f40c8873d111a391474a80b503c22ca452b8b2100be350c02b822701ce3b4c0168f39031a113c0948365136a26cc4d683a3195a02e41ba803b050a229418b8ea9015617042df856107aa02ba01bc28d00521e4c01b4049818a048201fcb2516461bcc0a884c8807b018c051403b963e273c1104037800e038a012c30d02262ca2011c005050d002e07388e5164e089c56680ad14a618a41028128800f2ca41908029018e0314238826d0e2a186c00380051a661364592868b005636ec79c825d04362c7c2a9844f1af6330409e81910e7a223402180b5039a2c9474a8ed3005a2c9c791802f159a1154722810b03c20d9472c83a30d5e1844420814f0ac21f940058b1f11b6350c5908cc11d62170475488a5139e05d4060400b89d61aa47a8844d00f1001e014800504da001c37d8195163e34cc19080c7018a11c4592868b12462c84061802b1b7609745e4808b0ae61e9c0a38111027614f40678b29164e017c566802316522c7c59384551e463ce46bd8cc1027a064439e888d008602d40e68d4311ae2c9474a8b211da600b414d888f0016273c72c8ea90616075c35183a30ac218443f2844300f23d4435484eb1d620afc027400b96522c9c566810b0bfa2c9458f805f124609740058aad15c604ac2d484630cce26cc08a84f10a1a069c1044023809205f418687b7119214fc056819714a2294c18d86670d12049c09489b305da1b0c2b8400b96522c7c5938acd164a017c1d78a5314a22b34592892304e20ba40498118800f00b466081e7005635ec6a18d3311ae0c1c0028dbb016a136419080c7018a11c41368b250d1600a41d980070116044409d8b291e720b745938acd02162c8458f84550bfa3c8c5e48d7b198204f40c8873d111a010c0e68e9504ba3b4c5928227069e02b42328e450f6e06740f0800b139e006a005cacd164a2c7c02f892314a6))) (q (ReplayFast.packedGroup 6 0x1e051800300022c7c2c98b2300560fa46bd8d8f06fe330409e8191026236ec44682af051a022410a8489001600f422a81cd000b3ce47918e5911d226c40024003802a000a002ce4509b21abc00240039b1e00040018ed30aba3ce459484d9164600ac6bd8cc1027a06441bb83e901e236ec44682af00b239646dd8b2300560fa46bd8cc1027a0644078888d03ce1a043cd88e9000e213404c83aa800f2c9c79184550066014a002ced300a5000e59380a3065a0004591802b051a001c0068089000608e43aa806d08ea12240518b2300560a340448219061a02ec03b806b0882079414d82ab0e22001401c817b05fe0b8c096400581461104018835f0a8e089c0898b288007028c000832d000e00340078b1f16460a34163802b00d611040448061002e004c051828d058e00ac035844101120cb411b80030a7a15140c381b90316001405e8b2902ae0f5c4044013842a02ec39483d7078211bc397836103160be4064841704be112408d8507026a24fc231400f80022c8c051802b010e054c11d809b010a02ec146801f00420064035844100c20f5c1ed84a4801b001c660800d000239640798e951b762c8c0158d7b198204f40c88131111a010c0398ed300ca1ad40a7806e801b34cc07c400980823c8a003c32d11f623e45ed8903120a001c0518001163e2c8c015803b051a11040358009165200dc025400980c2005c004830d00ba1bd41088137047208dc1eb83d3058e032c10e813504aa06e420884dd0092017a004c1131651001e0148017000e002404f800e801300745944007809e045c009400581460cb411389030e5d000e05184411112025a000c001164e00fc5944001963e000400d80070de60092000cb27000a005c74a80091a8605040068d7b033604c41f48d8f1a66077c023868111aa0abc722819f1642137c7918e59002201cc594805700023aa46dc8069000601e415184d9165201340008db90089001626c8009028200346bd819b02620fa46c78d3303be011c34088d5055e39140cf8b271cb21f346608099117a1abc0ee80051652018c01a805480c7101c769806e80c3203c594405f88fa0d8a002c1dd08b50006000800480ab000402a405780020152029c00102b101460008062809f0004200403b800200ea01bc001006d00d60008034809700040a4403f800204e201ec001087900ce00081fe805f0004017402580020092014c00108da2caa011c00108c10076000801c8037000400d401580020052005c0010015005e000856480270004282400f80021402003c001000d00361898001801a00040048b20801b0004590800d0642003a006cdbb007a35ec00080511a8a32ac166873d111a00cc00680571cb2135c58e8e95164600b47918b271da62c7c66082430e5a119c1858d3306ca0e740258359029d00365918001164217ec0de855d06420a2400680330a620de42a2813f00bd00360008b21164606f42fd85af001a004c1d48028801f066459140018002136401e8d7b198204f40c8802303ce1cf400b84d707d200fc74a8e5901e6003c46a8d8f0d01008e58f802300122c8c1908198801f003c0008e4500f63b4c00780011c8a1abc42081e1029e1584161804c80472c74162801680233964021400f807a35ec0f180651b7600246bd804e8003014c59180010146071c5918011001e17ec37d40018146014c59185fb16522c9c4688b251362005c48b800100fa1c3c23888e0800300fc0298b2300c203142388d3300a62c8c6608b251362005c48b814b0fa2350c46b80f900463a5401e80df1b7635ec05a8e59061601cc5938455005a00f46bd8ed3057e3ce47918359029e0002030c05316462c9c53f828d007e23440308b251362005c48b828107be0bf40bb825d043e2c7c2a980670fd204a404082e680cf071459382c90cc50186593803d042a01fa029c017056a2c7a024c447088a11aa021ce4505f5008e6dd803d1af6066c39e888d008601940e6401780462c8c2fd8033002e123424586fb00921d0200bc023164617ec02981c5038e005a029c023164617ec03083210cea36ec01e8d7b1a66077c0c8873d111a010c6a184d91d2a00cc061827d08720ab4660853d00a6235c0e6855b1e4600b4754803d1af63b4c15f829b037e223c46981d70746019a03fc4890e52044a03cc7cd1af6119c15c809080e33af475f842710e1008e59280230de62c7a011c009007a35ec01183e91b1e33040418681013222f2011c0231c8a396435780f309b200f401f8e9507d2363c7918d7b1da6330409e808303221cf434088d5033a078403c80910746158402640679d52156c026888f098d008e5938071165200f401f88d11d2a363c6bd83e906fe17547918ea91da639640118e59164a00f44d88d8f1af60fa41bf89270a822c7c660813d0106064439e868111aa0abc02c803d1af604f40c8803f01061cf41f48d8f0d0223544508b2716523a547918ea91da61e9453f80090aa6026445e830b00e60e8c02685610d46024422784210cc9008e01186630b5a00246a1819b026234cc26f87a514fe19ac03381df03421a0446a82af00b2022c5938a7f11a22c940198ebd1d7e113c20a898f0c9a08e40d9810d00fd022e0eb83a3009a1584351830b117a026466040719b1e00f46bd83e906fe17ec0b58191026236e444682af1cb2) (q (ReplayFast.packedGroup 3 0x28c0028001163e000c0288e45024a36ec591802b1af6330409e819103ce1cf4446819f1d2a00440398e591a8600542c989b5195a3b4c01680331d52363c03286b501223ac42b082c30012016c27580710e8d001600a8b2700062c7c003859300161a2c0178b2908aa0004591802b04760fa46bd8d8f06fe36ec660813d032204c444682af047203dc0008dbb164600ac6bd8cc1027a0644098888d000a019469980f880171adc0518001163e36ec591802b1af6330409e8191026222341f48d8f06fe0abc146860f03ce01940e680030b262ca400280370095001e0008b2919822c8c0158d7b1b76001c0328d3301f1) (ReplayFast.packedGroup 1 0xb25000a028c0008b1f002a000c59182a700ea1144190855d004e06e406e8b2700462ca2002cb271652))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400002040000040200000000000000008500480a00000a4100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400002040000040200000000000000008500480a00000a4100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400002040000040200000000000000008500480a00000a4100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 50, 53, 55, 77, 79, 87, 90, 100, 102, 107, 173, 182, 206, 213, 234, 250] 0x4000400002040000040200000000000000008500480a00000a4100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j8.mp hpred)
