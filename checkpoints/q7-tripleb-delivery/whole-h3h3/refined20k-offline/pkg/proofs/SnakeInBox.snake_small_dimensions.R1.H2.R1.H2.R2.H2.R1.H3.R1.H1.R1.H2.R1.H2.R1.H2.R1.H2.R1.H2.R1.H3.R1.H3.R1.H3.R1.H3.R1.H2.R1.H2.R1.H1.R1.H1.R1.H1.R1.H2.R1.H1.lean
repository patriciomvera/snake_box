import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2781f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e2444788b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0x108a0f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c72869)) (.fork (leaf 0x17a2844e895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc568a9) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc558a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e3346588b)) (.fork (leaf 0xf61bc3584b) (leaf 0xced96242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220438841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2d459835) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619431823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea394718c5)) (.fork (leaf 0x16224447889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61cc31833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x107147) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a433849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021f43a85d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xba1540e815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c31847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1111d3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5)) (.fork (leaf 0x1622bc4782f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844e821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bb)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c457891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca19422825) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0x12a824))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7c881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3346588d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c22844f821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2d452835) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea394628a5)) (.fork (leaf 0x16625449883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d232463889)) (.fork (leaf 0xde1b435863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x130830))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc59893) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee19c31827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc35867) (leaf 0x12589a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16629c51883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10915d) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2dc4b837) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b3)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842e859) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1d439833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e434859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19422825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa25449815) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b45582d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61ac2582b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844f891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2e45a835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646b859)) (.fork (leaf 0x1021fc3d877) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762d459893) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c63867)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc33857) (leaf 0xf15db256))) (.fork (.fork (leaf 0xae15429843) (leaf 0x4e01c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc3582f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x20238440861)) (.fork (leaf 0x16e2cc53837) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac32863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce38c51863)) (.fork (leaf 0x11018f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12781e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23a472869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x10a17b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023f478881)) (.fork (leaf 0x1da2f45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbe15c27847)) (.fork (leaf 0x1ea2d452835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca19431845) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a62cc49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2b45588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3184b) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043e861) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x15a29416825)) (.fork (leaf 0x1e62dc59893) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc33857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x79072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19a2744680d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842f85d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c434851) (leaf 0x12689c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc5582b) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b63346588b)) (.fork (leaf 0xf61ac3184b) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844f899) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2e45a895) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14224446889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61cc29833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21c434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f42e83d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xea1541a815)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1a433827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc39857) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc35867) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101a1) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722dc53897) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bf)) (leaf 0x1822e45b839)) (.fork (leaf 0xce19431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x102a03) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x19222424809)) (.fork (leaf 0x1e22c457831) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2c45688d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x123896))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x20230440841)) (.fork (leaf 0x1ea2f45a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xda19431845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ca31452865)) (.fork (leaf 0x16625c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xde1b43584b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7a0d416825)) (.fork (leaf 0x1762dc59833) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x73066)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2dc53837) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b7)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842c851) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61d439833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a433865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c64869)) (.fork (leaf 0x13a2544681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x18620c21803)) (.fork (leaf 0x1822c457891) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1d432845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2744c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c48821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x720dc1a833)) (.fork (leaf 0x1722d44a835) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xe619c31823) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22a452889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x10e1ed)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1a433827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be344678c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c629451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10315d) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2dc53837) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619431823) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d2394718c5)) (.fork (leaf 0x12223c46889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43d86d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456831) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xea1942a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023e470881)) (.fork (leaf 0x1622bc558a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227448821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0xf61b43582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec59893) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee19c2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10f18d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18bf102ae)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10aa13) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846f8dd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c436851) (leaf 0x12681c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a632c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56891) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439835) (leaf 0x129822))) (.fork (.fork (leaf 0x10114b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762bc5588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844f899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a899)) (.fork (leaf 0xe61ac33863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a224447889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a433829) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021f43685d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x85)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1962ac45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb215c2a853)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bd)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61d439863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ae34c4b857)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15222414809)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d432835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023fc78881)) (.fork (leaf 0x1da2b45582d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba344668c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x123816))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2d44a835) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xd219431845) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea39462865)) (.fork (leaf 0x1a625449883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a232462889)) (.fork (leaf 0xf61bc3686b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc33857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x72064)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c629c51883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10c15d) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b5)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842e821) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a473869)) (.fork (leaf 0x17a2744a88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1b432845) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1b633c6584b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c31843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0xe618c29833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434865) (leaf 0x120890))) (.fork (.fork (leaf 0x104139) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce1a433847) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea35469895)) (.fork (leaf 0xf21dc2b837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1bc35867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629451883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2744688b) (leaf 0x133836))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xd219c32863)) (.fork (leaf 0x17e2dc53897) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b899)) (.fork (leaf 0xd619431843) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3a4728e3)) (.fork (leaf 0x11218f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc31833) (leaf 0x12789e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239464869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43d875) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e478881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da3746688d)) (.fork (leaf 0xfa1b435865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844e891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23746689d)) (.fork (leaf 0x11e23445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2d44a835) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1a432845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61b43584b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4e899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043c871) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x202304588a1)) (.fork (leaf 0x1ce19c23827) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3446784f)) (.fork (leaf 0xde19c2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18ff1862e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842f851) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be33c6388f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021e43a839) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11620c05803)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023fc778df)) (.fork (leaf 0x1622b45588d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c658c3)) (.fork (leaf 0xf61ac3182b) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4c821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d454839)) (.fork (leaf 0xd619c31823) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3a472865)) (.fork (leaf 0x16224446889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61ec39853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3946686d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235469855)) (.fork (leaf 0xf21dc39837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x87)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3584f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2444688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x63e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xce19431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e639c718a3)) (.fork (leaf 0x10d18f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61dc39833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be35c4b857)) (.fork (leaf 0x104a07) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2b44682d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b435865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1422744c821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x19226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1942a845)) (.fork (leaf 0x16a2944a835) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(finish h)⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xca18c22825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a625c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xf61b435863) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043f861) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xda19416825)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1aa3144a855)) (.fork (leaf 0xee1cc2b837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x7506a)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b9)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c32849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744681d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1822c457831) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d439835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023fc7e881)) (.fork (leaf 0x17a2b45582d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2d452895) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe61ac31843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39452865)) (.fork (leaf 0x12e25449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234467851)) (.fork (leaf 0x1e61cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x112a23)) (.fork (leaf 0x1722c454889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1bc33863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1dc39857) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5d03a)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15629c51883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2344580d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10815d) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61ac32863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da39471865)) (.fork (leaf 0x14224447889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61dc39833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e434867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021f43d85d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x10f1d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c460881)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3546689d)) (.fork (leaf 0x15623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1a432825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1762b45582b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac3184b) (leaf 0xce595242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f89d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x20220438861) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xde19c17827)) (.fork (leaf 0x16a2cc4a835) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744a88d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30dc46e43db9fca094c7f343d58e362dd21e9c927154223821e6cb1d17090f2e3dc87b703e10ebe45f8398840b08145b643ad900630a43fd43ab93ee26f21d4c925124e2e121d3c8ad16e90e9648b8c3712290e6e2418bdd09090e664a989ef13850e2e3d98b210ff10e264ac81f0870f1ecc5bc43838a6a2de21bfc21b068a227c48e437d96da063427781fa86f7063423e4379878a0f040f94371878615ac1da4367957607fe0ff8b6c86c72be45548b4086c3002455a8b1b16990d7e5bc8af316260d2a1aec82106890d3648c8c3312390d2e5758b788693285450b81f0868b24a4491821a868717cc49488e2868304bc09881f2867f14c419cc37706ea07ba19bc37306e207ba19ad007202d0b5e16b8e6086670b5c72f433185ae3972197c2d71cb50cb616b8e5884df09bc6bd432b84de35e2194c26f1aed0c9e1378d74864b09bc6b9427b84f635b2191c27b1ad50c8613d8d68863709ec6b3430d84f63592140c2811a9d0bfe1408d4c85fb0a046a542fb8502352217cc2811a8d0bce0058d3e857b0af467642f1857a33aa177c2bd19d10bb615e8ce684fb09f46664293852632f2175c29319750aa61548cae84f30aa46564271993e09c413c8c9085d309c464642e796ca0c6a171cb6105fd02b65b280ac80b72d9402d42e1937630ec4df42df92a627bc4dc42dd8d921b2c5c242db912629f445d4125824a2daa16cce73115a39d216bce550002395a162c8071012202c406821b127624f45c241fb83f62db2014cb6b024200a409342ab810e01fa142ccc5198e025e04b8b708503350c11c8d4484f735846b1818f96da063c3908b7484ef35445dc8d5284df35bc1218d7084db34bc6968bb11a09002e678800b05660af4694826d19ba33b467e800b057a09f4694826d1a5634446898d0519f233ac1628cda84db346c68c8cd317563352005c2d705b20af467782b319c20aac668829319860a14137827704f60a04136800b202a404c629400b80163182136c26d18dd0a061408c7884f709ec643427784ee325a137c26f194d0a161428cb485b333c468042d7857a0acc13e8d151a2e34146788cfd19da337c162cccd198a2e8c663427184e231ec10e8c7c84e309c463f42bd99c6090467242b384fa0aac667427d85660af413e827904e232846518c9b191e32446458c7f02d231f215ec2a919610ace1498cbe85570aac154828519650aae1498cc0855332a40018caa852732dc1148cb8850b09bc13e8ca484df09dc1378c9484ef09ec13b8c8484f70a0413d8c7685030a04142901320223142142c00b18bd0a061368c6c84fb09bc13c8c9284df09dc1378c8284ef09ec13b8c7484f709ec13e9011201e313a13ec00b18b909ee1368c6a84f309bc1388c8084df09dc1378c7284ef09dc13c900f201a313213cc00b18b509de1368c6884e309bc638827104ee402c8048c4884ef002c62b427184da3192137c26f04e240348058c4a84e3002c62c426f98ce09b65b28c6280172d8462a400980122fec005426b80122fe4005425380122fdc005424d80122fd4005424580122fa4005400780122f540054005800a2e540034243800a2e4c0034241800a2e440034003800a2e3c003400180022e34001423980022e2c001422980022e24001421d80022e1c001421b96ce2d8c5c041f396ca2d845bf41f196c62d9c5be41ef96c22d945bd41ed80162d5c00441eb9692002a0f4cb470015079e5a2800a83cb2cdc00541e39666002a0eacac50015074e561800a83a322d400341c19166001a0dfc87b0015069e438800a834b1cc400341a38e52001a0d0c6ef0005067e3748002833b19ec003419b8cee001a0ccc66d000d065e3358006832b18dc00141938c56001a0c8c629000d0606311800682ff188400341798c3e001a0bbc61d000d05d62f1800282e31784001416f8bbe000a0b6c5dd000505a62ed800282c7001c2ec800482c3001c2eb800482bf001c2ea800482bb001c2e9800482b7001c2e8800482b3000c2e6800082af000c2e58000828f000c2e48000828b000c2e380008287000c2e280008283000c2e18000827b00242e0800a827700242df800a825b16cc00441178b62002208ac5a90011041e2cd80088203162c00440ff8b06002207ec505001103a6281800881cb103400440e3866e001206ec3310009036e197800481b30cb400240d386560012068c3290009033e1928004819b0bcc00040cb85e20002061c2ef000103061768000817f0bac00040bd85d2000205dc2e7000102e616e8008816f0b6c00440b585b20022059c1a7000902c60d28004812b068c00240938342001203ec19f000901ee0ce800480f3066c00240778332001203ac197000901c60ca800480df058c000406d82be0002035c15d000101a60ab800080cf030c002406581820012031c0bf0009018605e800480bf02ec002404d81720012024c0b5000901160588004808701ec000404180ea000201ec071000900ce0378004806301ac002402f80d20012016c067000900ae031800480530184002402780be0012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbb4281828505d609e4174852c885310a45ba8a0f16e5124e7da84f11f6d0ffe50083ff16d50cfe5bc8573067d028e11480a30925059611c81b9030e059203fc229010a01fa29acb750ae614d2279c00109e5172611480c7014601fa2e3c83116dd0996145817304ca127221cc23908710fc600483f085a70b4416942db800a0b6a2e2c3b717ba0ee22e1c3bb17520ed22e0c1db176a0772062c241018914e629c8b788a6314c45bc453b8a762de223ec47d16e916fe003887c871f0e3c5b845bd8002221a2ddca3b16e516e65368b748b6f29d45ba45b594de2dd2129c253167116ce00288ba8b6329ac5ba45a784d6169a2d7c83716dd16b64198b6e8b57090433e436193ea0d82056c0ab01590bd600082f4848b091450345a9847205921c6c38d16e10e461c88b7087270e4c5b84397872e2dc2207c245081d0e561ca8b708b4b090c39945a3845201fa01ac21d006908061008b6c88ff11fc5ba4487890e2dd2242c48516e9120e2418b748353090c0d441fd83fa2db2039c00300e5134e2698b76899b13345bb44d189a22dda267c4cf16ed168611c86fa85cb001c17244d589aa2dda2cfca3d16e5167651f8b728b3729045b9459984d62d022c9caeb16f116360048b4c8b172b8c5bc458990722dba2c3ca3716e516165748b788b072b945bc412382462daa090c12116d514ce2998b788b031acc5b54571845218ea2b6c6af16d515ae35a8b6a8ac720ec5b745618d622daa24dc83516dd12564188b6e875b00242da42fd892a126c5c142ef90120eb2154c2fd05de34dc69c8d2f1a5a09b409b8d191a3e342467882a885df15841778cf10552342c67982ed0a060a1417582790a5a0ba46448b99191515861778d051a1233c415444579e2a115c78b455f86760cf40f7427b96ea15f45ba818d04f515765b681b9030e07ea2acc9b9187226fa29bcb770a6e13422abcb6b05920144090455393ee22fc48e4127824e2daa296c52d1939144e2898fda8aa3144c7ec42ef85de3492142c2851991140e2818cd68a9f37fc4078e008a970b441ff86ad0245152671d82d11c71151e7068dff17a638022a1cec512563b1a29fc0f1175e03ba29bc8cb137113c655d84f116e914d618b848680b301643088b6a8a5f27a44dc440587d20e24170420384062db21efc18916d90bce57c8af317090b465b782f305a22db2179c86b16d50ace33286ae850310145bc427d87be2dc213dc4fb095509de10e85e482571c5440487fc824b2dac0928ba9025509be1e183bf1705002e13b852f04de09ec1498d5f0502002c678827d19f20bcc1368d0c80170bcc13682b31a22349c0058d408a5f06dc6c442779b36366429782771b1514be1498d5b06460cac17fc1b71b0d0a4e17f852f05de349c14982b31a2514be69e82ef1a46346468d8d3b1a5e2ecc69642ef8526343c67882a984e233d2149c27104fa33ea138c2ef0a5e14d414982a90a5a09c229ac285199514be2818cd88a5b14b45b58c990c22326a296cc9900b2326a295ce47000e3922292ce81000a3a0a290ce8f11963a4228bc51716d63d1c1ff8f448a2f3d145008f468a2b2dcc7d68aa71f55144e5b98fd709523f52178cff704d63fe215ecfff00124002159c27d19fe0af428182b319b909f61788513050a09f2289c50319b506de6be8d7f036e2dda16cce7505b22dd418c8e728a230e240f888c71371142e5b684ef0a0a0de4283c1850412080a282cb6d041a012c0ff42a79bfe0a9c700450399a602ac66a4501918a27442f588de87972de45758aed12b20f2a27fc5f513a20f72279c31106760bd2271c4c7159e14ea26fc80b10120d1226ec64b0fb912667c684991f1d136e26b88230751135e41288290689132e05081f2898f12a45b944af8a6e2de2256c3b101a20eda255c31708f912a657f854f16f109965d28264894f06bc252c1730412077a24ec28b02e6099a147c555051e098a249c22d00fd016602c8b6c892310c421781ee891f13642708b82832f2dac35881970d5d12365ba80770166120a245ca3916e5122614681f28903024407844759f1a2a047c7447396ee134c5ef84cc88e3121c5df848088df27a44fa8b8487c315dc1f0446d92b626e2235c7990f3a2e12234c07503e50e264ad838888cf2dbc39d87bb106511963d887af08c7230c0f8445f92b2230c4dd445d92b626ea227c4ed089d116e5b7885f0f6620da22cc84d1065115e4d589a5043511565de820088a7206c5c243ed96ea22841f68a83150e2e12228cdb71b990a466ff82911c01113e18b835a889b19643ff443f96ea1c6c21f444b980a1ada094c12916d511265bb842309da10da223cb77084611162778436879b2c541e6444393a21042220cb6d040a2efc0ff443f96ea2c841a4843d94de30cc539443b8e7610e638086fa886f132c5bb44359f7e09347e0441593a21052219c8bf1381108678a83c71e2d107e1b58534883b0dac29b40ab8156199c5b5441b9dd23bf220ccf51048a3d4a206cfe10819105e5f28538882b22fc1d54413906e2dba208c8bf13790f6e1ed8fea881b0f6c7f4440b917e26f2204ca7b14f22e12203cb1b16262e12202c53b179e14c2200ca7116e90fce404880287e32c6c4348b4c87df226c5b943ed96ea29b46238a7087d71534117853687c72db427b81fe87c308bc29e43dd91be) (ReplayFast.packedGroup 6 0x2c8436546d18da2239a375c18f100111366ff88191c010bc677a82859e123c72138c34509be1132136c27104da0a1213cc2f1007e09e2374cea51d711b9e6d887971b6503c67c68a9d1f1d00b607a802d01e11b966d882111b650f5e78a83d71e2d1b867b78f808dbf375c6ef46dd862e15cc1dd46db825212b41a046d99bfe2074700409d813a031236bce6307de399236acf390c623cea369c0bd03dd1ae630886270c263cc430a83310d711afe40386be8da3300447246cf8e1229fc2c346cb90121a220a5cd2f1a5a052c0a881f28d9316840f844f989f20eb235fc80d17091af67868f20810302042d146bb9126238a35cc6191eca1ad47b986b79f0a3e5213ec27d03e51ad6310851707b6176417f840d06551ace405821a8d63377c6f946af90161ffa353c80b0cba1ffa352c6430ae1064646f819111cd1a8e2fa8aa511bd1a6e498892f1709199e5b9864d0ccd13f61a684fc8d332354469859a8d2f211433b883c8d2b13c427b89148d270b0c101468b8e122a742c346898e2a2002314c1af088905561a288170c51054e0aa815317051a1624a8c1d0b5d1a0e15c85ae8d0306cc0f7467f815602a42b6467d90b621a4204467b832e15840c9864c887b10f45ba4679888e2db233bc73d0e7607c233ac5ed04ed19ce01c84808ce305ac337c1890b5113f65ba818d0afa09ec48e8919063213f423e466d8332066c2c0466b8e7610e21f9c71507e519a610d83451142247a333cb730b3616744498709043507462ce81d1091519864e389cf0811196e5058a0d03e1195644685bc8ca7196440586519006306c3ff464f8426085c1bc464d94fa29fc10d46498852108c5b98afd0b05191e16885ae88ab2db422a81fe89531534254858289030ad424042cb96422dd2161c2c305962e0a322c31505e919065bc854d046612ba1f5c3eb16f118f642d883f0b5d18ee104820d06f118e60d8849485830b042d7442b885a10ac0f7463783ae2f0c0ec463583c218ce104820d03e511c62388b74895312a45b9463187d22dc2317cbff007e274c078862d81222dc2315ca11142607c2314c3a910220d12313cf211e4610847848eeb1de90d8e3ac87530b1109ae4e7826b10ae0d8a079c0f9174203ca312cf6d1f05188e7b68f7e865f3d8479e832e8bbf3c6479545d59de23c2a2e9cef11e0917467658ee08b9f3a8475a452b9d423aea290c52b0a4117367028e188b97381470f4597887e37ba2cacddb1bdd15266ed8df4864b0c946e641b7836e36a2292cd8f1b510cb60db8da28637363c6d142eb85b2152476642d985b2149475b42d985b20bac18d832d1cd50b6616c8ea285d7165417585d51c61165628a85d31c35145628985d11c0d144e21f85cf1be110fe21f85cd1bb910fe19285cb1b9d0c9618683251b710c360db830d1b490aae1148013066e0aaa0dbc2f9036e364221dc147028610fa201c23914261eec21d4335967a1b92057c403015d0c7e2cb831e80bb165c02e43018b2a0c02138c2710bbd0a161388d1f050a145469a42f984e20be419a8d20886b10d428945d78bae144a2edc4350bb518862eb85da8c3f3e2c7cd461d9f123e6a30dcf8b1f3118667c48f988c2f3d9c7bc46159ece3dda309cf35066518467898f268c1f3c44793460d9e263c92304cf111e49181e7748efe8c073b0476b45ff9d863b5a2fecec11db117ee7618ed88bef0ca475642d79c4a0b5a2f7ce2705ad17a66fe8e108bcf37ec70845e59bfa384a2f1cdd51bcd002e0058dc48bc3002c6e145df9a3e0be2138c5df04e233da2efccf31a150af67f782bc86573fb415e43239fde3fca17fcfed1fe50a4e1498dac85d30a4c6d5400b8526002c6d742a985d2364a149c5df05fe0cac19182a9052635722efc2e91b2d17761748d94857b3fc415e43db9fc60f6a289cfd30a25176e7e885128aa33f3c2a845d99f9a154221acfa90869175e7d384348a5b3e9429645179f4614b2281cfa10a050cce7a1833286633d0419844199e7e106428b8f4a883310647ab45499d66149616c8e9e865339c419443279cde0c9a190ce6d06411486734831a85b30cb429085251cce0b6473b45258a4a3a12290c5211d250b5e71b82d685f738d417d42ed9c660bb2295ce2f05d50cb62ea832d0a5638b42a48e3c8a5714ac72545d59c2e174e70185d19bda173e6ec85cd9b96172e6da83259b420c360db8d8c85f334cc14241b78a2a06dc192830d1aaa34c417c41b7836e360228acd1d066b33cc6834279991609e2178cc8904f10af619a82bd05e23ff215ec2bd20090cd619a851505e23fea28ac2bd200510d621a8fbd0a2a3eca21ac4351f8d14b62968fbb0a2a3ec2296c4351f89140e2818fb90a2a3eba281c4351f850cce19985171e9d0cce20c8f5a86630cc428b8f4c866310647ac432f865e145c7a4432f88323d52194c329065e0b6473f432f8a4a3a32194c5211d350c9e193832905b239f2194c5251d150c9e2908e9886430c8419382d91cf50c9e2928e888643148474b431b86360c8416c8e7886431494743431b8a423a5216bc2d706361524722431b8a56394a17dc33305f6152472142fb8a563942176c33105da152472042ed8a56393a175c32f05d6152471f42eb8a563932174c2e906520aa46ac832085d306dc6c24285850a0c9c18d82fb1aad0a160db8d8284f3))) (q (ReplayFast.packedGroup 6 0x2b6c5b789bd07fe0edc1dd88ad019e1c4427881e900ea2dac4f5863d0b3210223ccc0910f0d1e5e27b81fa8b332124551859880eb063c05580a900ea1e263fc878903e51dce3cb85270a1e01a411c879916de149c28c850f00d21ecc3b9479983e2231431689ba8ee715641ff82e113de1e2c1db80970ee51e5e293850f00d2117c316c62d0f151e560488b708f272dd4277847c8efb2dd42778484894312845408b748597149c28780690efa0b2a090c121175e048a337c1b90cdd1e2e4e983928efb2b7c17089d316e202441c94773815615c23a3c3b717b20ed2261c1df0e8e11a2202cb71072e2e841c842cb859601a4287852704722dc42028b7101220e4a165c0690a1e149c1658ad316e223144dd89d301220e4a22ccb6f0cee1162165c0690a3214a4293852305961ecc5b74187828a05040c38b6e85972dbc0d9816b0b52063c165895315b60f7c5ba85b5115a170c1da8b6b01562db40b283ed90be1fe2165c5a915de0b2c5b6426993a626ea0a6c14d16e501a60348b7083ef1c3c00181f2830f211433b85ac82fb1dcc5b6414d8b76304c2cd412b8f662c84577407582fa2db2035c18908f901a603a84c304d202442c785910a1e148c294879300d2000c278823916de1eac3c5818f16da13a427781f7030e0b2c5ba88bf04de001c03586850efa09ac398814d10c215642978b6b07da152c05587fd02561aca035c06b05611e2e5b787ab04722dcc57e8b73003a13c45b684f709d213bc3198b75117e282413780070f160e243c68b6b13ee182c48c841107e21e3a034c79500d2097c13080b90f222db23cac16b0b511e4e1bc8b6d02fa059c2d445bd915216f23c8c4e904dd1e3e33086988f1b2db402582c704091e2e5908aee8efb2dbc422877c81d3053415780ee80eb09a4048858f0b22143c291852900ea1324074477994221e0a3b7cb6d04022e6c10140e98f161dbc5b7803b0f021da45b787ab01d200ec03481dd08b62dac5b787ab0f121a123b7c76f06f216a43bc478b82d616a4130825f00ee0ae41bc8b6f08b62dac3d984130f130b44282478782d60ad412f478593a226ea3c1c8c30ca91e06110822504dd03a65b780e90b5e00ec3b4407583661342035c06b00d21d1c0ef807506f109a6048858f0b22143c2918529097a12cc13440e985a2080a072c0e501d22e0a3bfcb6f05a21ecc342477d96de2b841c4873d0b591bee5b981f10c561bea3bdc9d3071d1de60be8b6c84d31dec37984d902d616a40c7816b16de09bc156825f04d20a2405a877916ea0f7a3bdc76f0b520de40be8b6c85970624165477996e62bf43d580031412199c590871f0a0a2daa3bbc13305c91dd654885b28ee7012c3b8c2c903f51dbe0b383788edb282458f8aee8ed72bf45b94769908a212c0ed422788260b440ff4029844e00a425681f2844f2dac097809f024d087e6d88db3043e089c0f941d983b201ec0ed456b96d61584607856a8ecf22fc4e889bc8ecb097c03e82628ec704cc09a8b828c832de43b184310c8212423b1cb790a9a14e429d8231066d190619b864087d30fa445f89c08e3b09b417c81371a310e365b8838d17c60e3a38ccb7106d61b562a6838e8d7327dc4dc46b596da061410482008927124c36a871d1daa3b9c76786b885531c646cf8b6d1b161b941548da71b75184e24986b48baf124c2eb45dd8daa184a197c71d0daa0cba281c4930a05106636a84188a431c642ee45158dae1482190c6d7064109e638c82790a2a387a193c6d7064d17de36b85f685d31c6417447618e320aa20dbc2790e3206da149c71905250b6638c86d704f20b622cbc71904f2165a289c71904f2144a175c2790e321b5c1758ee0865b09e438c832c8ebf09e438c85151c310c9638c827906490c3638c827906190be638c827905f109b638c827904d910fe38c8279087e37d22f1c00b0bc518862498620886b124c21a45db8926176a296c4930a59145e24985168c2f1c7430b46158e3a1852198c6d506610cce36a8f3706651d7638e8f628eb31c747b2475593c6166207cc131007603e20c5c18b0b511d3e4ad89b88e970c541d8474783b200bc0ef47459056209c10d43a796ea086c32688a108010c6618c83a68e8703dc5cb80f48e8313bc0c481fa8e7f07f45e382048e732ddc27b81bb086d1cde6ff82a51c011cd65bc87b31646162a360cd2f0d8234b2178cb711dda108417847338c9a282421e473196de1ecc5b7845b10be3074418472f9f2a3e5c23a8f7d1f011cb67c6870f1f1d1cae4f789c48e53063410147279d723a74752472587b6176420687168e471fec61087f88e432dd421e88ab08122ad42d8471f901619643fe45e19502128c5ba400b8e32178400586e51b39002e174800a8e3b2ddc7ae84291ebd1c666a8817b1aa5124e2498b768e2f3fd415e471396ea0c5c276847c8e232b7c56d85b08e1f2a7454d821a8e0f0f941f38b828e0b02ac33283b48d171a2c5b94701861e0f042e141379a5e04dc69646fb911a122a029c0530df300e401a46f78b0205e42b646af964615fc1dd41f98cb21aba0fac1f903ea121237ac8e511ce17e40ec86f3954e2dca0e0c8e10382237a362c31305e9026e04d80808d871b143618b848d770d1435d821a8de311f4242830f016207ca35ccee51df63c3435c46ef868a086c44988e68ddb) (q (ReplayFast.packedGroup 6 0x181e41386068837209c20d41b799e206da2cbccf1110a165a289ccf1110a144a196ccf106591d7e67888850ebd0c96678888506490c36678830c84db33c41364451910a114221fc88519e210fa2f1c8850bc5002e442800b1baa37a21edc88b07b51036445840c9167209c77248b1910a374a457c8851ba122b64138ee68897112c2c048a58e3616c2451c9fb09b7182c48a435d89b60d741d446b3808e00d2175c8090d650b66442882719e20b642e885df05d51c9644585db0e49227e1488dea8e1f210c120870e913b2de414082310671226e7058dd70b2920be1b5882e913302445b848978afa20ca44ac88519e20cb4372845091230a745c145cb8b960bb23f3cb7915fa1f9a447c585188a20ba2efc5df1d61222e4458b751fba2cb47ef488b9fba15fc7ef48899bf2151a327c2d10b5d0856327821504dd221e15282a103e522166e38dc90f6b1ed45b7488383d23e12340c8c7119207c20dac1b50d0122062e6851490ff274446289bc90fb174c197487b87722eb41dd47a999e22dac68d813706191c7637984ce85f333c417c871c883b15dc20e47a78e663af21f5c57706d615341c18bf307d51b063d387a903e10be617c826d0d82346a2f5c5eb118a2744472442b8ec6054c2b0406b96ea10ac18b806a90f305ec2454877807e239243ac13110b521ce1e2809f0b8921c61768e091c3921be4e982e090db0da40f7482b86d60bea408c3b117c60eca17dc3790e020edc04f81f285db20ac17642d7905617946fc82d71c1a17dc710860305f6106c39986091d7a1be476986191dce2044309451590561452435c82b05f517be41585ee90cf20ac16b42d990560b62175c82b05d521962be80a10769218e1b48307860e0bd22a0c5410a8a205242ecb75062e14d403c847c8b4f15142d3485b807603ca42bc36f16e121565bb842309a11196462846490a716ec0e881a504350a0e141827f03f5213e2b9857f0b25212e1b782e080ff08cc1bb80a500fd1b7e70685470a9e1b7a1eac57307a9210e25085e103e510a62148b768f3736c43cd8db290833b144998ec683ef17840fb45b996ea16c462185b890773e447c984751ed6188a41cc841109e2e1241bc005043507de25081f6906b01e4243409d81160272419cb75031a1e4a219c9ef086520be3d1858a905738ac15c8e2885270a4c6cf8da6904f3b7476d836f16e11b2631586c88b0f161c621848a8d9b131c1c946c78d8e1b3410d40b984be02e413048258b0a0654315422b8456109c0c5482181220ad412f8bcd04b9207e01f82b503c118be471862f11cd206e33286f681a3033c068839481c7038c06e8394902f274c3c580db071d0c2618482f486f72dd42ba837a80a706d4029400d859600322ddcb730b7630b42ce4815841e082c5c1404d83e612240478045809a018402280c490233be47ca8f0d1f0a3c843ec81e8901b362c2928dbb1b7a1b946ce831a8feb2c9c2c647d78122097a3d1c36f16e108667c8852c842b085410c83788f2337fc1508e008ef32dc41ca8ba5072d1d662ad85a68bd32c1c12945e58bd217946ff8e011bee2f4c6f5474196e62bf424546d786de1562349c4f50f2119f65b5867d0cf5185e5b683c3077e18ec349461596e610245c28b070b7517762ee861686670ccc30b432186661852176c2ed06410ba61748dbe85270a4c6e046178eb2185a194c7591ee90c9e19386d706523aba39fc3271d551cce1938ea886633ccc19846f18de22dd2362c15b0fad03de09882cb01ed19c63998b7480a70324029463d83721d0205fc0bf01760e041dd46298c522dda155c63d16dd06ae0d58670801b0034155466f86761b120d6c0510359148e4ac877889333e347c784990a45195e213866e8c7f1cfc5b645718f4618fc32b85708d0b1a145b746ff8f4e1bfc39d85a08a4b148429247eb964616123f4c425084e07ba3f3c7ab0b051f965bc84910a651f862f888e48fbf124417a47db88462dd2362c4250d891f6679883308faf2dcc32687090b751f565ba8a7d114616d2093cb6b024e2e6c09446f98bba18520d6c0c9035a1be23e9c30d064a11443728d9c808b0114024826285c70fbc171475d9e3a10663ae8f2d08311f3e42687c688d72a547c740639b6211ac6d9406180c2019c131404d809a018c13147bf8f7e152a3e6c7b10f5e07c204ec021003e0064244809c8e5f008400f814a8e2f2dcc7b48f6f1f0e187c31083db0e2e10342ec872f0a2d1f2e42f8b6a8f8f126c61385ac8bbf3b145f08ec6865f177c19747c586d62dc23e0c36b16e1118e46284628f7f015c5b6453996f214cc5f385388f7b2dbc42c88430b5d1eee5b589f70ad91ee66f5854f0f5b37cc704448396ea13bc2418bdd0ef91c76682871c8f431ff460788008a0f141c5b6479d96e62bf42cd409d86820272244c28b091112162a6853c81a711f406984848f3325444aa81f08ee72554331857085fb04cc09a82fd0681151e70785471bd637ca3a2c95313e61562322c4250c8916a622686d90435148e24f8b82897b37fc3a28e00844b12f425981fe806700c401980ee844308841128b8287bf02942d142cb818e03240f741e98eb23dca03ac3170b8501a60b58b73059601a428785230a3214a4293877316e21e642028b6f0f6606cc2d4862d04720e241ef8b75031e06cc462895315a6) (ReplayFast.packedGroup 6 0x53e0a781f2943f024c12e4a1980d2157a50ac2c906f9284e4f985589423094c5c242178376085a507c35b117e24ac36840b180f202c43b74a07831e07ea502c2a3053e07ca501c183050d280611881aa93fb1b94499485d96ea15cc42e48cd96d6015c16488cc881f04d420749f19f3e145a4f6c185040d1fee3fd8c270ff9279e1ad88bf1256239a235c46b1f19022e23186a2808b022c02249e38ade2e0a4f0cb750ae61c4a4efc22f0aee0e0a16eca7914f60b724eec2310466157a4edc8450d8216b23d6cddf0f5a168a159c85f0565004e5ba8573002523365b583fb119925b678082f10c4e1064198896c842f06e40f742138426085c0f949d98f5621142d649d78b0a311c2c149d5908e16b2420ceb10c0617f47628ec710823af449687330b52221e704886a906f206441b8886939b165417c893c9397096c1248382939309b417c8d1b12ce3412200c5b7183610024bbcb2b12ed268639989a083530a640d446c98e1a1bf436449c380c207ca334c8bf0f3e19a2278c4f116ed1ea668287a893833b4c30349bf9102153c28a49b78a2a165c2a788808b5719642d544939d6237ac74e84928ba33ac42a185d0936b198c4cd49b38b52000c45c49b1814a1712191c65910050af619182bc8cd327dc42f8653068a19a4302834c935f2a7c53c859a8b931cfc75e45a78076170211bc2370b910afe15f85a6935b124427947f593f21fd24d5cc11100525c632d878303e114063798500845706cc11543e18a9a0dac1f048dd8df2237245dc41b116225c244ec7030b750cae0f8865b0e06122a094cb6b018e04a217fc2ff065505765ba88bb02b90cfe2b9889d067d26a615880f28f731ee42d146c79a5e1b1c69649a584da0c6a4d0cebd133b3b4c45846239ee23e047cb8517086a0bfc311832a93331534048826282a734bc0a98d2c897b24fc45988410b9e12f444049959ee23e047cb8517086a0c8c15e8623922e140c7c98f690c45262e74e889093070dac13783b6825728240954129814a04a24c0cb75165622ac2dc49039bae377c2a4890292ff3c3c79042239b62088c6d948918a56150c49f45159bae144c440889f0a290a9e6ff8e01054e2242456cf8d03ee3e3a2f7c3290e2d01ae38485a48027004c007806a801b004c00a800c864f17bc193486790ce0c9a2fbc5ef0bed0f6e43385f686470f6c19142ff87b60bfa303c8ad0c0d25f64568efa916322b477c42e985d222c2149c293116121ae711886a915f36f4457457f8afe2cb45ba474b8e962dba418c83116dd107e20f8b78912f225c5ba488f911e2de21f5c3eb16f1107620e8b788d8b057c362496792ce2dba03fc0c700fd218e17b886287370e6c5ba463d8c7a2db2335c7af141a1c6c335405b80b2016a4bdc03b02620834025807292f3153441049778e361d7a042c0850b91253e6978d2d129e052a3afc66507d90c1618282f481470ae42d640898112028a041c099010514563af851492eb023c06242ed9c12172a13cc27905d90136132854d009925ce0b781f092e3182478686f91e4223763ec8f7b16ea2dcc7b4847511b91ade30c86b692df11442a4496d83d23dbc7c28f811f2a3e44206c51708190a16142833092d721d41bc488585620b1c1724047808e07ca0eec1df172e0772154c2a9115d20ee442883a901b203445748b39da222ca4b4c68b0689259e42f874a92cb153c7044865878a21922a8c30f0b85103621a850307b61544191840d05790dde1fd837692c7194c365821a8927150c24945cd8b9a14524b0c08707bd253e00286c6929b07840bd848a824304845b548cd919a2daa090c0a9059204820aec16302ba05841d3483190be20c226bc20b09ad252e1948f848b9b24642e6493d9b162db46cf86e51279252675c893e9207240c1488e08928f00e40f74945807607824a1ce2110d525067c688431f1d1d2e3cf88470b5d0ce62b981ef06721d2a499cdbb115d0dde1bb8932883f153420f493f9d9e22ca16ec2dd0c9924c67048930927b0c6c228493b846208cc0f74939807e237a499c0a5076104fe09f812292633ae470e82ed1d4924be38a8a7f0e1220242d2426184c22ed4131491b88a23782173c31905cd2466228859489970de426549178aa21032487cea71d71243676788b31de9242645c80050b51124e7808df70dbe388443587331be638242ff8ebd1c3a3b4c17688ad1d4a181c75c84929207378444d48fb85da378470e889b9bd61ee46f9889a91e33c243ae44cb87760edc18584ca8b47387417640838106168a018c20d00621702474c2d10d05237630c81e90d6f1adc30948d78be22382322cf8d0e1e3e3a1bac3750c89135e15881da824f027c093427783e2182c13b435d89ae0d72467cb170b6d13ce27981ee919b02a409045d18b9e1742463c12116d51a6e762869b1d8d22ee60d88ba918327fc4f6840887a30f5c0f98f1507a23c5a2c6c9fd0b1922ee0ae8161116d08667ca8f8104321c92115c16b045522e66ff88871c0122de5ba864d0b6e10f445088b58e2a086a359c241043510e638d8438806f00dc359488b813e18ca442c6cb04e120ee48d8c05123d13ce19c84f2904f2dd47bd8f81107517662ec840c8fa7221467887d285af209c44582d68e2f222c38b4493904e222c24946139116184a2e8c8270ba109e6678888504f1)))) (q (q (ReplayFast.packedGroup 6 0x28e168885f0a162daa03ec5910b1e1464287852701ca01cc5b787ab16e201f406184c109922db405183ff13ee27bc1d883bb16d602ac05482150ede2c840c787f905a2142c5b98a0904a210f2051c8cb16e226f44e98091071d01f65f98b6f0a1e149c07280730b22163c2028b7116da08540d788bf080e2b6c56f82f5062a0c1c18c87ab03d62fcc5b7850f0a4e039403985910b1e10145b88b6d042a06bc000830703ee101c4ad82f5073a0e8405183bf07860f145b787ab108e116420a8b6d0b5e2dac0d7821505a204fc0f9807d09b212cc24787630ede0ac427940a39a0a0f1410f88bf0a860efc1e183a31e020c547bd83191d623854794867701460ae408284f10966135c388803b034207cc0f8807d02de2dac4fb869481472dbc0008bf30b22163c287852701ca01cc0fb840712b619dc2028b7116da08540d788bf078a0c1c17a83190f5616bc16880a316de03943d585af05a200045f985910b1e143c2938073080e256c33b840516e22db410a83c3078a2b6c56f82f5062a0c1c18c81d3096601f422d8b6a81470de401d84d70a0a07fc5b5805913ee028c38f855283d716b424a8845109220fc16881eb035e0f0c1e28b6f0b1e16445f984b309ae00ec0f9807d0f9507ae101818f0b6216d40f58b73081219840a9425194f21e020a9c9e9137904165b884211dda0be429082931b3e369c4998de5127a37846fc8547001617944a183270c06106c3048d8b1f3e2db40d784d116e63da426c848f1d3a11d437c81530e66186475e8ed311623c3479087d903d23e147ca8517086a0af448b85031f223e047b7841905e224fc75c8ea50b46226c21f810504a22514244410588aa0b0c68d8d19020a0b9238fc8d31379135e25984d70d25074e5b681af04062dcc0c785b10b6a074c3c044f380ee0b9209fcb6d035e10545b58505009604fc3494407880e0e3c0488b70880f274c17043a3874610120fbc01700220054279414d95fa1db2039c0e516e2149c28785190b1e16445f9807316e20242039cb7315fa0bdc05d83ef16de1eac45f81f7017629641e2838105ee02f405d83ef00e62dcc57e8a09135e2db40d786330f0216ec0a6879d02f61bcc26881df055a1a4a039c07316d907de5b582ab13ee1ae44de8adf15b6273c4e3878b078a0f1c5b681af0c6603f44d781f710d2198430a814d0f3a05ec37981dc83ef2dcc57e89af138e273c5b787ab0b5e0d8433081f70c29028e1df83c316de1eac1558b73035e0bf43198afd141226bc17987410e061c2c26880a309b2123c4e789c70cc2101c43489f907e20ac42d78a4b147e1f0c400861703e5028e4dd88df071205b4051871e8c2f060c30b476d92a61db238fc93912990bf637984d085e71e7437984d083ef1f0c17940fd96e62bf45b787ab0f2611c4419818f0e3e116c42f81f710021f0c2dd407396ea06bc319879308e213bc0c281f300961e2417e803b0a7e01cc15880fd04dd1e265b787ab108e089a3c0ca7b117e2bf45b787ab0d061c8c33089bd0b3211ba391cb6f107e21642d7468390c20d8203ec1af0c6613440ee84e90d2601f43b188848a9708040c78455075f217c39140e596e2039404841018d0a1a0c25240e596e2149c28785190a52163c2c88bf304c203945b880bb05ee2dcc5b787b307de098412f8b6b14a6040445f82df0b860e043c0878d08861e1445f801905be0ffc1d880a90156170c1308adb0f122db2080ca5d03e503961c7805f0722274c49b88bf075e2b6c57083c1104e274c1e088bf04c204041ce83a1056a1d940f98781137a27dc5b5834116da2dac01d81af0096152c46380730d0a0b1c0728030904f209c17a425f917e27dc35c89bd15be2b4c3c582b5078a1d9412f81f310f200ec3c086f3154a076c0d78b6c94d72db40d784f70b9529760338a598b861e2c1d74a5793a21e3615a803b0a7d1e260d787890d260a743c6818f0ff9294e3b282b4926f274c1704827898213244de878996da18cc1ff89f707622dac05580a90ede063c03b8788881b3dec7b88f81104e3e5c206493596da13dc02b855c8f7f16bc3df42c5926e24d41624149811a0f940a480ee94a302343c54a478a422db46cf8da713f929166ef8df90dbd259600f8019013e0de41db405f80ce017c1c8436986d20c542e140c5878a027c09780c48d93050c36440b780b202da091c6f10edd01965b5809f0b8a0194091443f85f214846d389331bc210fc4b28278884b2dd418a8425112d290e7ca87258a2e1c92520cb6d0406034c3194a3f841a00ec4a642dd96d6193416e86050ac1133e26c84ce8fc324a43f0412796d604bc0934a3d96d6346c09b832c9027204c0aa4a3b9d3a174232ac8a70ca92846211879293f71e8c1e08404913f0de420245cb841a013c22a4451915627ec48a42f385e6284213cc2f90a42369c499831b08a2240c6eb851304f2227c2e54a398f6a1a1251bc791129d28d62b9831706ee157a49bc6bf126e0b12041c1ef12760b2c04140b7816e07ea503c2d1140d00d60648034946728245ba484d90be1ecc4264a31845e37aa517c41b0c11280e2448a02945b0b3c1d6458d964a1632103c1af0c66081a515c05303dd1576164855c944f1c6c37f40b7816e0802511c561032e0b72022c489008a07ca426c84d10791fae5bc87b30fd51df65ba818d0ef9) (q (ReplayFast.packedGroup 6 0xdc5b580910e32274c4fb89bc806f0ad44a980e507de03f44ad8ae112b2116428c8b710a4e27444de83ff12ca01a45b8804100e6149c28785290b1e1644048807f080a01e416587650e3206d41e183bf06f2088401b84bb01d503f65b880410a4e143c29482b5012226644fd876500be0402072c95316e22b4c56f804100e6149c28785190a5203945b5813f01ca2dac4a98b7115c22b6c293851916de163c2c8844307fe259407e870103b22db408181af09de18cc16882c705921ef43b785af031e21443fc8801015607944c1824d08dd07665b8895312ca2b4c570895b12b22b7c2cd85bb0de605ec0fa8b6c81fb3da407e85431d62039468d81d8827f0ad4048805b00fe1e1c3b28879036a07bc16586f3154a00e409f896b06ea27ea0fac70108b206bc31981df11d2040a0eccb7508ea254c5b884211e023bb40208dd704da14841498de312b62b844ac8459101a29142f185e51c2a250c19386030836182479486f91ef6186449e89031f3e168c39f8ebd1da622c47868f210fb207a47c28f950a2e10d415e89170a063e447c08f6f08320bc449f8eb91d3a3a92081cb6d035e13bc380850503a503f60728b6b12a62dc403985270a320fec4b2806901ef01fc18340e58082149c28785290b1e16445b889f7137a024440b825e80bb169c0f9405b856a1f5a020c0730a4e143c294858f0b2203941f7804101ee03f426c8bc50de612cc5b98afd117e016c0ec8b6c80b72dac4fb86b9137a2dc456f89d30e82040c0bd870316da195c1c4821d03de021c40b839305c609bc18182b100ba28fc02d86b506f1076607e88bf097607dc03981ad00f22dc20e9cb6d0c6607cc0c2876e833306341648286827f076411c40fd81fa2dac07b81f716de1eac293850f0a322db40d784ef027e2db40d780fd16d603dc0fb80730a4e143c28c852916de06645b88873078a02341ff878b082106660348b71020a1c0403e81ef0c6600943b4413f8b5e0b442838505027e274c5b88701014607cc0478392827f2dc417d885507fe232c4de40fd81ee01040728b6f0f56149c287851917e60aac4fb8b6d035e13bc0cc8adf15b62b4c5b888bf137a116c42280fd007200ec09f83c514a104fe0208b7115a6256c56f80f716da13bc0d780e507de01cc293850f0a322dbc5f9806903de021c40b863303e6077435a8507012604fc0fa40fd96de2dc44ad81af0f560aac1f787690c761e2c09f808d01fa033c31940f781ee2dc20ccc9f70a6d03de5ba804101ca0fbc5b787ab01ee2dac15589f7117e156423689bd15be2b4c09fc13f138e273c4ac88bf13ee2dcc4d786610c2a166c34c870311b60d341c4816f04ed04fe434836082072dcc5b789d90ea61c2c3a040f783ee01cc07b821d119201e603c85270a1e1464294810503a607bc1db806907fe02344de89d3072503de0fb822502062db40d78b75008203941f78b6f0f5601cc29385190b1e164445f8301070a0e041e283c3077e08540e98069027e00e407b84d909d20de43b781ff08aa01c40c782d1164207741c58b7310020d8c1a181990ce10c062e180cf05ce0c7418082e284730d04079422582062db40d781f701ca0fbc5b787ab0a4e14644ea88470472110c45f89d107fe1e1422f8965071211640d082250c6618ec1ba4225917e1e144e8844308260b445ba822506ce1c4447685c10bf223921bac0cf0b8508e64ad89d105c1040e03981f716da014403c85270a3214a411c88c9020601cc0fb8b6d00a201e4293851908860ffc1db81d2820704140e981ef076e01a41ff8103021e02341ba89bc873b232c268437593a61d0a11cc07316da0144294837516da01441ce8389047207bc082439d93a20b821bac07303ee01e429385190a5204140e981ef076e08e403483ff0206043c1c4808d07d21d0a179c2090c660d04128c08d0e8507de4f789530ab104061a0807300d207cc165885a80832db407283ef16de01cc293850f0a3214a42c7859117e609441ba839d07422b7c4ac895b16e207dc5b58041119612ec4de89d308b60ae442282f316de217c3d581af042a076c01d810106f10bce1c98087011a2862020cb6b08b62dc427b81af09a213643798b730e8205ec38181f108c608744de82f3013205943a380410f150e861288558808301040f742f396de2dac27b81af0f56217c41884d116e60bcc37987410e061f0c0f8880102de05b40c788e30cf61c4a0fbc3fb03ed0e7656d82510ab10dd612889530ab109464f78250860f157c515425187fe27dc5b58b7103ef01cc29385190a52259408280690abe01f2076c6f3147d03ae07580ed03b502665b684f7035e29ac5b6861706f1020604c808080f3027c052807883d71b6c5b541d38a5204141e28078827f032401c8b830ec626a2082c0a500190396287852716da039426084bb16e206bc0398529080a18ec1e28069027e2b7c0828091071d04fe4658b71012209a41c7410591962dc44e98ba1020a2dbc165876f07be063c0f7821d004a0e2437f85c0820b0eac5b540e596e22db403985270a1e14a420283c5117e01a403e8b6b13ee26f44e98091071d01f616581ad12c207ba03cc06903dd01ce039807d16ea0dd403e8bf30b22163c28c850f0a4e03940398b71018612ec26084c9080a11f4243807916ea2db41bc821516de1eac01d87690b5e) (ReplayFast.packedGroup 6 0x12bc5f9838289d706bc3cb44e589ca13ac5c148db93ee1d3a22ec9d108b900ae1ff89f7118d009e013802b03b521de2638afd0a711f2e2bb836b099517fe3e58b6c8a3b147440840cb819602f43bd442d885a28022fdc5fb0bfe177c75e482b8ae620aa406ce0d146237da373c6e71a3609b4406887712791b9e3738d0505f2203443b893c8dcf27dc3b34635856a22e401d8634802b2dc417b888e801f003c2a38453002a24ea229cb7709ee1b9a18dc2f90635039e073812483db1ed42d74155924e24940f6845302a9003e0078017127511364e888bf089a1b6445d48c993de1d9a45dc34511ae1bba3b8cb6d031a1dc244dc9770f31223e011801d113e2dc2446cb73112629f42cd47e18fc224a42f887688c6b37fc39b823b0c6922166d3893290f338544a1459b8b362dca43bc22f1c2a23ea42dcb7104de1012428cafd0afa2dd450487d48a3b15fc3d1851d111d1bc61b186f1040521367808eed1dea3c3c112832105e20cc40f4861b12d9161e2c38b728ed7346c20a8d04869710bc5bc876b069508ae11581ee80272dd427d8012897b14ac25e48379bee38323a1ceb10a86252225ec743097920d61fa83bf10f520ce38483a6904f1e8c1b5888e8f3719dc42644578f36115a40ec49107c11cf674e87330e791d564288754902715fc4b142799b3e2db46c582788e7b3da475885431d7a180c39e48058f66164a3fac4c711320e3a3f5c63b0e8d1f9e2a282148fbf288c5b547d787f22e0a242c5730909105e5bc8573082d1f562bf85770b251f2e0c182090db5185e30286168f8f196c3ea43b796d6199442f83b68f87086c175865d10090ede35989f303360eda139c27313311e964f78442860b0bdc182479d9126086a2cdc59b182a167a3c9c9d30f1326f462089ba8eb71c2c3ad473d9da622ea13cc6e504f11cee39d873d07121e121c2cb6d041a0e121d5c8bf075516de4558b25156a16da2f7c7d908320ccc2f74781940a1e0450282990c8d1e06323829b03e51db642782fa86032dc404683008ed330b44704763832e15840c9821a856325644ad8b6f0cee0ac23acc63d0a16042408785c48e87177c49f4615927e18547634741939224f239ccf850c36290a39acd9f05d2291c6f288891bc21cc449e42199f0a08620eac91503aa2472394c9d305c11c7e5b681bb00a2135237fc46313791bf61f383a08def198444e463790ee239c37986368a6b2dd427684230a690ef61b5837907791bd65b589f7032d1b2e5bc8a090fcd16f60a084630b7919a6334885f0d951b9e5bb855f086d1b6e5b68203173a0812359cb6b0cca27cc42f858088af1b9c359821e880310045ba427d88ae000c13e46cf861e0f041da44738de611ca35ac57306d61c02352c36b0b0519ee02581248ceb232c223467180a207fa32bc8e10cab30b4472464789d213d45c1461792520d32309cf691e1e184411288dc84733bd478786110df2186411c86128c2b24fc25e892d1d89172e2108f1c8b7b1cf433a45b5814225d22d8c18f031a1fe21eac57f0ae60f5421e45a78afe15cc2dc455d93ea1d9a2a3cb77067a1ce229bcb7709de108c2694139853604e2298c7ab108e191a293cab50a4d14a602c86b484a30d0412881f28a4f27fc1f8451996da13bc394436786ce239a287c38916f113ce2b289e282c305840af81370d8e2daa271c34506990ba61748db105261d846c58bc91b650dbe5b8836f12b9011e0238b6a89af2dac1ae834513fe19b2195c32b16e50c9636886f482030c94080433f867e2de218ec31d16e107b60f6881289ab28545b644cd8b962db2264ca1116e91306505865483cb282c0f244bb8aba2db2259c9df16f10ace1598b6a895b27545b742bf87ce0afa11ac6cf16e5062e21682350315105e5bc84170a610d861b08b6e846f0dcc11b4081818e0202062c08d0189126e4d5880089131f1c5b7422d903a20da042c22d0109014e19e805284fb09f478a447d803a006410f43518046007c10f434f92b61a92066cb6d06a20d3c18586330401030e06180cd08f9121e5b883c10ef2033c1dc4469875211bc1a6445f96ee10dc5e284d488b31bf42dd444596e6282457e8666887f15fc271441196f22ddc4eb858316ea10a4222440793b62dba1dbc6f704350e8e4eb8b78874313843ac402f805e03ba10ccb731ed208620d0c1a112e509f678b83d704f908667b7821887171eac57e859284332dd47bd847504310e1602781fe86eb0fbc368430985ee0c221b3cbff11c504e6163813905c90d8e101802b03f50d8624d8c2309290d0e50381fd978607f218ec08f06030f141c942b196de1eac0c389da855f2de44a987eb188a1cd214ec62b16f10a1e3d1877884ef1f7c0f74237810e08da131c85f156a1fd212fc6bf0f3e1942126cf0f0c221be430c8621057a176428b82399f2a3e140f487d9044b10847904221898e15342c941f78de613320fac3ff137907ae41a847c83cb22342de41d996f21e94590834a836b025c1c9413f94122dca023c4ad008e07aa080c43f0b4503f61ff89ef076d03ae39b821e81cb18644b64079855e0a74131407396d60b2c0f78051024900de01b8b7280d300f4234404196da07cc31980770edd00de45f8b710a52143c02080370f0a0ad404887651332149c4dd862d102e019c08086b916d500de5b880e507de))) (q (ReplayFast.packedGroup 6 0x28245bc8b711196001c0da80ab08521f040128a0916f22dc40da80ab0852087404388fa804b196c0ca8663137226ec3c283ff13a615cc47d83b10462021c18a82cb004a1202043c54d119624ec118823302ea0ce40fa808682eb232c3c480878122032a016cb6d042a1dba006cb71005a28240068429082d00b65048b79001a2ddc276842913ba117a006c2f50cb628345048b79000e06d40558193066a2dc4179802d0f6a0032016c373066a2ddc2d78495057205d4434878913a627440638087001a00b419f825085e70dcc5bb80ab05a22db40d7859908c625b43c489d3018e021c00682f3067f143440b43358ae60c5c1bb419396e228245bc8007036a02ac0a08a0916f2001c0da8b7701562db4216819313261562189c33f16dd0bd60da819514122de4055855907fe265c2b983170f820ec20c9c05307fe27bc19c41418ae60fec18b8810800f2dac003865b0cbe06d2003cb6b14c2283452d84db16ee28245bc821d000e0cec4d18b70800f10a45058a0d14122de40da8b6b16ee25d44be8b6d028227dc46287c516e2269c37f89c710fe15642c8858f13520c4c17a83ef16e205045b58b7716f205bc0b681bd05fa134426c88e30cca303c32c856b06de064c2b9895f0e0a0cd41e1826f0856001c37149a994122de45bb8b71043a268a26dc9f709b5269e5bb88310f6a15cc29e49a386d615cc49d853c92fb2dac4fb8b6b14b6283453084db085228245bc8b7712ea117c4ee841716e1136e0a0868109b520ee607883a92eb13bc5b648fb96f215cc20f456d866e12ca129c253134e268c10d43ed8ada05bc1b041b594122de43e08b77141206d45b78b6b14c6297c21483ed16e112ce2ba822f0a790fb65bc85730a9a14f425987b507d906d65b781b514122de42148573083e2dc23fcc31b12310b361fe82cc867f19dc3e741b5941a23ec5bb8a6314be1ed45b6897d0ff21ff41688861036a196c3408b71035e28245bc836b0ae608745b68b77085208cc118833f12ea163c2c8895693370ffc4f7882a92eb28245bc8bcf13de2ddc5308a5b0852266c4ee82fd0f12273c0aa809112ea24824cdc9ef123e05544e7878892eb05a43bd41b596e22ddc5048a5f16f22f3c1188573045225f43da8a630ff20b445b688fb14c20dac0da836b0ae60f1c1e28975020506d60da88bf11ba0da20dac2170e5206d2101c20316d9255e3948773842a080e10181ff030a012c1bc472996da0da42e181ef08f6255a0dac9550ee61ca40da497d941208bc5bc497593de25544cd48fb96ee13bc5b648dd93de25544dc48c383d2106438b484d9bd62462414c5f513a22382411c3ff0ab1081e277820684db09b44578d9f13491d6648d85b488df178c46e42458f2e1edc2f289ab13ad06ce4268b70833b06cc3ac419b9046066c0ce8829170a11bc12241b793aa06da458ced5116122f676a897c8c0f3b54303473f9da625f22fdc73f0bf5225639f8ebe8e671ccc2fd486b8e663afa42bce0b10d5168e70585a28fa737dc70742e985d2378a005c2e900150a4e1498de28f6f0a4c6f247978526002a2a4c7d30a9116563e985948a4b1f4c6f042f985f21492290c2f90a4109b613685248dfb1e5c5bc46c98f6e1b22255c4ab16e916f64a9885688b3283422c43ad875a2dda275c4eb16d9166647d8b6c869710a41a5438b87162de21d0cb0d0b310ade15b83a08ac30aec37e4143828616f2225c44b16d5046e02c82d102361582434c86916d90e0e1c18b788b6f16dc5ba44c1917a1302433ce1505f214841498a471352219c4a189af11290796461895103c91cae45f872a8e6b38546cf82e905f2291c4d48867128626bc44a8d9f05d2291c4d48e150e6a275a44acd9f16da2dac68d813711291b7e70a8d9f05d237ac4ba89c910ce291c36f47419b3e0ba415489a91c2a219c4a18741135d23762f288dc93af250c43348dd91ba219a36fc6df128527561368520935f37946f08888935737ac2a788369353002c6f285e48dbf37946fb86de93332dac68d8137036d260e1a080fa92ef0ba46eb800b1bc617924bacdeb0016179c2f2854f1bae378a3eac7d50afa28ca4b9c4e50735144e28989be8c2b3ac475c8e9d0c2925b64e8878881eb18c407a496187522e14557891e86872db4168818f06851e1e048854d04621e1a45dc0910f0d19561a286551175257615681e092af01440fd46378da218da496c2c7059e216a3bdc8e311c20fbc3bd430b80460c2a344c3a908de247a0fec34502aa1a220d2cb6d09f6063449682c900ae07f20d1c1a3034a200a44fcb7106d6227a4a6cf0105e112ae2b984aa8b973bb45b885d50b9524f65b98afd1412111410d8c2d0d89194e3cf885f0ca516d63728b6c851b0a341e285b484572dd4212822a91672db440a81af0edd14f62a68383006e108c29e45cf927e22cc2ef85ce926f02443b2492d96da015c27d8770924b2a9435d45b3912616cc1e38b7092072ddc0d7853688b329fc22c48fb80ae0f8a434c1af0046007c00d84ef03a51f3e3e78b6e893b0ad424e47db8fb6278239ccb750fd21c4a147c091051d12161b584848b1b07f40fd430b803a0c2c1de44e7956a21a42c644cf83d21ce21d6c4e7099d08667bd861904310b3616683ac91d304c401d80fa90af215c1dc83c516e1237652289428f2f255c5b8854d0707) (q (ReplayFast.packedGroup 6 0x13dc48f44c192a2130226ec05904221152261c237060d057e0ad815f0ccd12be372891a871f0bac1c7447b8a8220542b384ae88570fbc36a425591f2244c12a417182e226f21d3c38915fa04aa1d1c14516420684400414d8f5605321cbc57f067101963cf8064871f137410d4349927e22f2195cb0704a50c9674e87a6856f1da42f542559d8e095212dc5c90fe10966752824a84af246c4b742559d62252210cc7d9083207a410c424b912a10aa11cce15052108165b88eed0471079e3f987ed0b71069e57e82b10255039e2b9810280cb2dc403289d11095019645f806513ca016416889bd0d56039a0b8c17112020b8447f819b92b62dd4590838906922292073c0df01cd035647588f51379025e5bc8573084614ea032cb7716e2016403281690bf205dc2fa80970496035431d84c705a2066c5b8805900ca05a42fc81770bea025c12580d50c76131c5bc89d1074625644ad877907de0cac46c88d104ae096c31b419b96ea217c5b58b7307d60abc2bf8103013e0ada06ac4c716f2069c4e882d1108e07fc220820509e22dd40c783a30712285c2c981e716e60e84381819b01a9092e5b8824b0c760e4c048424b85a201640d38205031e11045ba81ff09e2025c5bc80650bea27440bb85f902d2211c5b983a115fa282436583eb0712079c381819b01a9078e5bc8a090715066e2e087dd0de60d74429859d14f2066a04bcb710a9a025c5b8863b034e27441c9839707de22fc12a8259064a23d43b3409796e2153404b8b7681ab2dcc5ba864b0c86193432d88330b75025e1688059034e08140c7844103c613c403285f513a205dc2fc816909ea22fc5b983a110b2218406a809715fa2c1c1d4824b0de61702125c36707de2884514838f087a15fc1258382812f211c1d380970fba05ec12a81e0874f2dd45b88847071a0e4c1f783c3077e0e9c2e087dd091e05ec4ae43a78c96190c32d86c5074d0d0e48b8f9f0a05078e5bb8b710a9a078a15bc0fd0ecd078e1688059034e07fc5b98b710c760d0c4e88393072e0fbc45f82550496096419288f911de23d42d389c50a7a1c441c141b1917e07d20d3c1b10959035615b8b7480cb12b40b789d101aa2de403281a7117e2dcc57e83a107d6079c0f183a90cad116643082c487d72de41c5858512b618aa06acb710a9a211c06a89d1071e0fbc45f88e511ea1d9a15bc7e305d622842dc4065856e01921f1c1af07c50ade4f7876681c308bc1f5406596ee03845bc884701aa12b40b781b116e2016415b863b07262dcc263855b0aaa11645bc82d109de0df442f8b6b00ca040c2bf884f104a15aa22ccb7516e6282459087b304410ade0708b79108e2744256816f03620b4402c844116ea22fc5b98afd0d960e240cf845909ba1952070c2b716ed03564e882d100b2025c34e80d501c21a8409242b796e20adc31d854d01220e4a15bcb73095a06c45b882d100b218fc22081ff09e213d4274809116e2153418e82b7117e063c4e8871907260fbc06d826f07ba1a8c47282ad0de623bc47a84c30b72169c4e2824915b60e0a032cb6b00ca0ff41fb8814856f163c15b416382c624f223bc47708f60cfa3f8c72711611f163da868485230a4443844cf9e1a183479086f90fb2133a3cec14b02010bd66eb82f48f07172c20c46eb929a17ba36ac0910da914ae74e852b112222c411c46e39356375c522467b96ee13dc22f46799d4a21aa331c1f10f3222a43c143b387662f9c1dc41579d4e14aa0a2c15902ae05141c488a712e22dca2f8c36d10d9178624481bd0cf117465b589f310be206a2c6c8cb137902ce0598a1e837b06f45b6456b8ffe0d0c3fe45519c2a250a286cf8d15323e3a276c9c1083e181a26dcb6d0a0a083416886eb0edd12067be824d16e110ae4ce88b1083f177c75c44178c1206ca1e7c7ff140e1fea1e4c80b101222fc48186f313a20b1447088e70be21e721bbcb6b026219ea1b9ca0916e50dbe3da82d109290be617c88af1b3e0c6a13ec5e104f90cfe2c68b6c8673131c57e84ae85eb25bc43885a305e70a44426427d883209f478e41b58dca24ca0cac3290e2d064e3728918804b0bf44f3400d8c66154431983c9079e2052003c42914122de47cf8f29000e003401280871bae38545b681931d3a3c040ca8a0916f205d40128b6d08521f040038087032610b45bb81af09de15cc2c8858f16e2107c1198a3905a2255a0cac5431d62178c6c58761052617941ed86031ed22de42b98fcb16e23bb4210841f08361b9c3048ea50df23ae449f8ef505e2106438b81e90fb23c84787899d0f4e250c52282a883272ddc27781af1192215445f87c1056a1e245b889d30a9a024429f862d102e1e340e781d300ce09720baca0916f210a42b9828106d62dc2043cb6d036a021c0ca8229004a001c0558a0916f206b445f855911ba0ffc2168338810f2db46cf80870a9e37ac32d8a0d001a1a0475880071e5206d45048fcb14c2297c52d8b6f1c2a1b7c3cf81871b160aa437287610f6e3a744d585431076250c3018d1b0f4e26944e0891b1be621c47528eb9127e1cfc7b48e9d1bd63e7c5b88eed1dea3c3c30882250df21f640f48717083225342e588c90ba2341409b89b6810f296c5308a0916f2196c0068007141a1a040da8b7716da1fc427782c9035e0d84434850502de2dc44cd8914804b) (ReplayFast.packedGroup 6 0xca47c2840d147621f2021cb7106d62ddc0d78b6b00b213bc2b9836f024a010c0ce850b0e5104ae1418f291e023ac403e8d1b1a0a14844cc81b50f6e26ac43c86e70b921e5c2f283270bf6150c4e086e51b16153c6f58b6b026e3e7c3da882d1b3e38542cb82051d4e185475c88bd1e1a184431387d90666081c57e812b12b61f241d142839e523c04758807d1a3634142908999036a1edc4d588790dce17243cb85e5064e17ec2a189c10dca362c2a78deb16d604dc7cf8f7d1d3a3a947b48eb9127e22f478686110c4e1be43ec81e91f0a187c5b88eed129a108420c8623065e174c51d82051b3d09564e783a0840f3f2c4a6841906521c5a102c5971c2a22020d9c7b7101a21e20c0c6450e5a083431f817682ff3e347c7846b0e5a2a64361417986d60de43a3417790160c8a092cb6b0d6a0494097834102d30614103410592360cb46cf407d96ee2dc403e81051ed2108478086e51e523bb429e8b7508ea3dec682852100b2150c45f81691d6205dc29e8b7516e201f445f857706d60ce43058c0502f21eac0b8417981c22dc20bbcb6b1a362664090813712660ffc70a87b701c2219c4dc86030562367c7cf841b1b16182408085250df2222430c89430b9226747868f210fb207a47c28f950a2e10d417f89170a063e447c08f6f0832253449f8eb91d3a3a920b8ca0911b6149c15583ab0dee14420b4c8cd180a182c45f857706d60ce402c8913121605a41f885230f56282446d81f105561bdc1d5416f8cc216ea0b4c41d0a8a13dc1b581af08aa29ac10487cb07ea0fe423d415d88aa0a0c3f5410580fa14f45ba814d01c22dc203ec53d020a13c403e860102fe05e42df815d16ea2bf4095868303360e24483843b0cc205c20aec60516d62dc41b587fb085e10c42d3407d820a13dc2a18eb109e237ac7948eed16e214f45ba84751ef6341429086e502d23c04210807d14122c843b487dd116e346c4cc8d8b1f3e058449985251b3e385439a87b711121ee42cb8943136e17ec2e48ea70836267430a86091e1a2534313833108320ccc19486191f0a1a84206407d96e20dac278879f16ea05bc214842f086212fc0ae807d16d6194c42f8567185a0e5a0b7cb710a9a14e20b4c6e5020a13dc45f85431d6213c43cf8f290a7a2dd423a8f7b1a0a14844f786ab1156130459589811f9613a43348d9f0e361c545b58d1b133228f41a281371266246c35385eb1c2a1edc44487b905a205bc0b482451286172429d85fb138208440bb8d8b0fe23da20bbc845154a1d6a082c5431e523bb45b8853d16ea11d47bd8d050a421b940d7841702f206040bf81770c02181469785bf1b3e2dac68d8999147a24cc48d8e150f6e22243dc82450aa217ec20d8105117e3ca45ba84751ef634143558fcb036610a47b487f11b16237433141b39f3e06bc3728deb1dda2dc45ba84751ef6134c74e8ea504b23da444a82050a5609544db89811b16073431f41059e0210840828609092610bc2188f69060e3ac474e8f9f1d4a096475c893f0365124e45f8b7510ee1fec0958683071210ec26986610de6238220bc6e50a9e3ca45b8853d16ea11d47bd8d050a42105c6c58aa51f3e124c5ba8aa5035e01643558b2b0cba19342998429111a22d421e449386d61f747e58533085210bc2188f690ace2dac4cc8105060e24cc6cf8e150f6e28f42dc44178dca150c68285210f2e153c6f585e71e523bb45b8853d16ea11d47bd82f90f6e26ac2db8f01084212f421784311ed2124c7e58d9f1f3e0c6c48d8df3110e0c9c3b48b6b1a3604dc08283070cae165c70a8eb10bf61724440841b133a3a9c4c58416892712f47b48431085e10a45b885b706d63c04682852105f21edc4d586e50f2e153c6f585e71e5214f45ba84751ef6124c5b884211a0a148417c87b713561e5c2a78deb0bce1e7c7768b750ca6217c2b38d9f185a0c6c7cf8397123605746f98913110e0c9c39e449396d6346c09b8105060e15442928e15064e3e7c24947fb96e2153429c47f19f3e1b946f58eed16e226dc75388950a551f760d38b748ed32bf45ba812b0c16194c1c4864d087512f65b885b706d61084682852105f21edc4d581af0dca1e5c2a78deb0bce3ca4776853d16ea11d47bd88770ed228246cf8f9f09a60c6c74e86f3123617dc44686670ace3da46f9816116d6346c44386570b2e1ccc70a8ea504b212f420d860d03651da65b8854d0a7116de0d7853d16ea01644558b2b0cba19343b48429116e10f42db88f9155e281c38a821b111a0b6c551899f131a097a3b4c6ab16e2153429c453386d61534299465d8f3e197440583ce8e5719841d0840886570cac1d445eb8f3217aa388c4e71136217c3328b2b0e5619a44e789c70dd72abc12f45678ca61e7c42f85668a7b2ddc5b8836b0ae614f22dfc83f10b2201c2df46c582de20f2355c8bf05bd198e51386628d430cbc51d85d28d3b14844998d9f1b4d14de37985368caf341417c81370a4a38543dc465592360cb46cf464b841a1c3a2c0c6c30b01190e49f8f210dd512f644084bc8c7f01640c782008bf33f2c10245eb8ae207c22dcc91b048a124a032c0650f3e211c2d745a7897e01f2275c059031e13aa1cbcb730436258c1cb86c48acf2dcc333888d10260ce20b1c5cf1de9056e0ad81628a83369c0da453b80b2063c31f44e989e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2bf43d58410800f001c5bc87ab00fa214457e8059055e01b45ba80ad04f613ec214858316e21e8c0ae40ad80fa001c5bc806d16ea3df41578f010a9e1b943d58f2915fa3f2468285210f2e01647588b711dda10845bb8f9f015a217c302860b07d6367c26a8b15163a1fdc70a845b0d3a1a14391844b10921edc6c5817f0d360c6c48d8e9d05ae3da2056c06d16ea2ddc02c8b6b09a901f60578d19000e2de40368b75015a13ec3728f7d055e3c0403e8f2910be341429087971bd6153c2f387ab1f922414302860b0a521ae446d81810712367c5b88eed12b23e7c6d384210d2e3a744fe8d8b0f6e0c6c4d5891b0bee37cc44387330836182405b859705da09647868f210fb20ccc35b81e91ed102de697894f0d3e1c3417740af815a001c03e8b77055e0fec5bc806d16ea0c5c57e87ab120a182c35c83eb16e21e8c2bf86af0762046428540ad8dca001c5bc806d1efa2dd41578f0100fa3ca442f8d050a421e5c6f5854f0bce1eac7e48eb10c0a30146cf8b711dda369c21089fd0f6e26ac5bb84ef03023e7c74e85430ab217dc301895912b6106c34b86091b160c6c48d8df3110e1e9c4ce8f0d1e421f6419986b703d23da203ec6e500fa001c5bc8b6b055e3c047948d050a4226644fe87b71356346c3cb8deb0a9e179c7e4890512222dc477684211f3e3a742fb8d9f147a246c6f988870e66106c30489b90562362c74e8b7108423bb43728f01026e153c6f58d051b3e165c1768ea504b23c3479085ef129a262c70a888080fb001c1578b7108423bb47808f291d623414290899913fa1edc4d58b6b026e346c7e486e50caa385443387b912863e7c2fd80430836092c75c86091e1a150c321406d96f22c840f140439d3a3a92003c07d045e001a007c8bf15fa05c2003c04310be2ddc03e87b500b206bc00384f701ca2dd40368665165619441d7854b101e063c0fd80ad0ba2046408f8b71018a003c28d830b0c6502b603e80e516ea1ed4021806d16ee06bc00384f71656217c4b180ad13ba2dda056c4370e3a10a4446406d8086181402180e516ea194c5bb8007035e217c03e8b750c9a2dc41b58b7709ee1ed402c8905122623f4485860b080210a432d8547086e11cc114865f06760d5c1a981ef0ca20fcc03682eb0dde02dc0fd85b313a60eec1d9856f0a1204641698301015a02bc16a40e596ee06bc03e800713ba1122003cd050a42010c6cf8da70c1618143cb8deb0a9e179c03e87b50dca24cc3db81b3101a0c9c0d18b71008618145bb885f00fa1ed421189030de6039432980070cce22344b1836b087d039603e87b50086217c5bb81af0c0a13bc0c08d050a42367c6d386e51266153c0d98eb1064a3bb42a1899d0f6e20343cb8deb0bce0c9c2fe841b12063da474e88bf1f3e3df407281770dce3a9475c893f033903967be8d050a42010c6cf8da70dca24cc03e854f03663ac41928eed0a8626743db880d0f2e37ac2f383270bfa106c4818f690de622fc5b88f9f1e02108478686091e420c8442f87b50d0a2dc42108f211e52150c7b48e9d180a182c3028eb10f6a1b9c7528eb9127e04ac32c872d01c9068e5ba87690e223c047768b7108423f2c7cf8f290e7905de302885f0f6a21140e6863f02ee126c2b188090ea224920cecf290e8a17e2095cf29129a0cc409582070e060672095c85f1e52081c57e874f0c5616742ac81d103462b6c095419d8e9e1442095c1f90435010e03e822f00fa010c5bb81af16d6014c5bb800f085e24ea021cd050a4226640da80430256367c51e84af16ea05347768eb10f6e26ac43c8e9d0f4e150c4ce87970bca0c9c39989c116e206747528eb9127e3bd47948fcb1f3e184a0cece150f7104ae02186ab16ee108c5b8857306d60a02092c66b074d010e78080431d6234142908999036a1edc4d587970bca21e41938f9f1e52150c3018b711dda108420d86091d3a1e9c4ce8f0d1e421f64199812516e20dac5bb884516d601f43da8573047e03143278102824b2dd470a8d9f147a12bc3dc8ea51d7224fc0d3820680873ac403e8d1b1a0a14844cc81b50f6e26ac43c86e70b92010c2a18eed133a2dc43cb85e5064e17ec4e086e51b16153c6f58b6b026e3ca43558fcb1b3e08147538eb9127e3bd478782250c221f64199812480873ac403e8d1b1a0a14844cc81b50f6e26ac43c86e70b921e5c2f283270bf6010c2a189c11e021b946c5854f1bd62dac09b8f9f1e522dc47768421133a18247868f210fb20ccc1418475033a2dc41b58b77035e2dac3da80590ae616bc16880a3025506767bd86191d3a3a9475c893f05e210641948f85081a367c197820503390a0e5b884211dda3c043728eb10a9e37ac7cf8f7d1d3a3a947b48eb903d224fc7c282f10c3e10644ca832f0ba628ec1028d9e833b28ec2e9412b88ee170a021c0431d6201f468d8d050a4226640da87b7135621e437385c90f2e179419385fb0a8627043728d8b0a9e37ac5b581371e521aac7e58b711dda26746cf82051d4e3ae449f8ef51e1e089430887d9066604967cf8a3b0b963da446140439e023ac403e8d1b1a0a14844cc81b50f6e26ac43c86e70b921e5c2f283270bf6150c4e086e51b16153c6f58b6b026e3e7c794828308ea04ac5b88eed084226743048f0d1e421f6419980431ef618646cf82051d4e3ae449f894d0832) (q (ReplayFast.packedGroup 6 0x246c21181fb040a26ac3dc89430bf63a9412c8d9f10d2106c78686830c123c847cf862906423ca43ec81e90c36068c2118547067600b20d1c74305e210647b78f871f2a145c21a82ff122e140c7c88625065e174c51d89b71a0a0f2422184db1335065601b806c82df028c3d58b75032a116c3918b7314122bf429383ab0fa205ba0cacb7501462dcc0d38b7516e611d47bd8f6916e210847808eed1c2a346c4ea8d8b04da1edc4d589431d3a1b940ca8b6b02fe246c3dc82591e1a3c847528d9f1bd604dc0d18d05136e262c178833103d23e147ca854f0f2e179c1ed87330836182419086191e5210647b78f811f2214b421a82ff122e3e7c28141a396ea2dcc23a8f7b1c2a153c6f58d1b13aa1e5c2f38e9d07b6362c13687b71356250c3998eed08363c045b884210c123da4372819502fe246c3dc82591e1a3c8419086191d4a3e7c0e080a3032a2dac5ba8b7315fa28240ec874b05a2274412a8b77035e2c843d584f700ae0fec02988c7034602ac0528005079e124422c82eb117e11cc46b41c18e860bc419881e91f0a3e5428b843505fe245c2818f911f023dbc7948418832b2dd45bb80a3006e01b45b940a3832a2dc45bb8b7906d612cc5bc80a306d62dc2051c0a316ee2de40ca84230ae60a02073c4230ae613bc18b854706ae0cec40880ab0f76081401640a396f21f04051402d8ae60cd403a802d03dd028e70a8b7716f2028c1038d1b13aa367c6d381b50f6e26ac4a18b6b026e1b7c794858f0b2206542118fcb1e023a743998f6916e23bb421086b50836182437c80e716f22ddc051820716e206545b5858f0b221e7c2b9884500ea085402b864f07c5039e75885430f4e26747868f210fb207a42a688fb038208fc06280e71d4a1d0c17884191f3e1c5a073ce150f720414682874b05a2039a016c4ef03720624016424b8326220210dcd05147908661ae8552832728f40c9419596f206545bb80e116e1081e3cf8218838322fc5b8836b1b6211f41a88457043e085444f8923011a1e2c1ba41958f3e028c10c80a30f3e1b7c6cf8f290dca3a745ba88451f9638547808b6b1a3604dc4ea8da712661edc4d589430e662dc477684210836182445f8543032a22fc05186df1d3a385468d89d50dca367c6d389330f6e26ac4a187331dda106c7808b71084218245b581371e523dec5ba8fcb16e63da455284750df23e7c30c87251f2a3e140f487d91e423c3412c87b9020a34143b388f71051065675887a7133a3c3479087d906663e7c0ca841905e21d0c75287b9020a34143b3855d095a1ef44e885f513d21d243a9874d038223841e9892916e6095449782071709086642f8684840f2c1c1c741a396d607fc44588c68127024c0ee417f9a36367c4d241759f1a3e3c07884a3129d057e5b985370cea194c0ba806502be138a051cb7716f205fc0518b7106d612ca0a0cb73010e19f40a0416980b20df20a0c8d311aa166a08cc92b125225ec38740a396e2385474e8d8b0ec21e5c6f5854f0bce0f6c5bc8b771e5205fc2118fcb1e02108477680a31d62150c301841b0c120aa43db89ab12861e9c4ce8f0d1e421f641998f6903d20464752874305e210647cf871682332de437388fa81471e7c5bc8b7702fe108c2b984ef035e0c5c051885f03a216bc08c8b790f3e1c8c5b9836b0846021c1d5826313a619840a0833d0676268a0a0c2fd0856166a08cc71310ba063c5bc836b13961f2440180ab0e0a05e431d894481472de40bf8f691dda0dac2108e151d3a362c3b087971bd6153c2f383db16ee3ca42b981af0dca3f2c7808b6b1a3604dc03a826d01461edc3a589ab1a0a250c29281a300861ccc12c841b1e1a182479086f90fb207a47cf871708320bc44c589b71b3d04361b5857300ae0fec35a814100ea2594086811902d225aa102c3fd145907ee27082be82ff05fc5bc8b7716e22dd47bd86e501c23a747948b7108423bb45b984751ed2362c3b087971f9638547808deb0a9e259c2f382a91a0a0f6c3db89ab12861ccc20d86090df218640fd82591e1a3c843ec81e91f0a3e547cf872483f7362c3dc891b0636367a032c065000d07463cf885f058105fe5bb8fcb1e522dc46c586e51a3607440fd8f6916e210847808eed1c2a362c3b08d1b04da1edc44489430f2e179419385fb0836182437c8b7516e611d474e817f16ea2dcc23a8f7b1ed22dc42108f011dda362c3b08d1b04da1edc44487970bca38544a183271d3a1ccc20d86090df2186446687b904b23c3479087d903d23e147ca8f9f0e4905fe7528743112a0bc40bf821883f72de470a80e10f710746136891b134a367a0e6c8bf0f56211c20982d116ee06bc5ba84ef070a141c2568afd13a20fec3c2845d0ece2dc43d188f70eda18ac0b682b683673c0479482d6834703843dc41678bd211a20b2c1ef0922059c0b2419d93d6271c4de417f9e02189c0bf8f0c83033c0430786091e1a1084775825882ff1cfc20f88bc82ef11ac2868b8482e317ec056841b099d02b675885c90159057675887a71dda3c040568ea51e1a3ae479085ef05e2150c49f40a181420f143a3411d823a0bea095cb6b05920ddc05481f3005204ac0628295052e0ff4383412b96d60ddc128411f8f461a92072cb75031a1154325839a816f380440c8dfe815f001c0d78b76815b150c4ce407d96f2) (ReplayFast.packedGroup 6 0x6bc00780130146001c298816880ab295452688c1074900f6450892305b5003e5bb81af007a2dd405187ab05562dcc57e8a090a4e27dc45f805516e62dd4051803d16ee1eac1558b71117e27dc2938afd1412047c00987d50d72003c1d5860b0cc201b427b81af099a00dc0fd8adb002e10f4265817906b2281c33f405580aa00dc032834d0f1e0eaa02ac8bf13ee149c12a8a0915fa1eac36581e306be0ea41a6860b07121c0c2dd8a791492293c344401789ee06bc0c185ff0412080402a8073014e09d42488165002e114a039c0a10e8e02641d680cd06aa2042031c9d3075500f601e8b7501461eac0c3812516e500f65b88b7516e601b45ba8b7308ea3dec7b484211e02385468d89d51b1609b43db86e501461eac0bf891b1112250c00988cd16ee2dac776802d1e1a3c8401b8f290fb207a47c28f95046e3ac474e87a70f2e179419387330a86270430483210c3202a409b8b211f3e145c6cf8435057a245c2818f911f023dbc20c82f10e863a9408083e11a0a0d2c218849108860b2c1ff85568027028c009884508b6028c009806316e200f45b98afd0f56061c1f58f9f0afe3f24422870b0efe10847808eed0dbe385468d89d51b3e369c0da87b71356250c74e8733083618245528f69024a1e5c5bb816f0a9e119c34281af05621bec3f7864900fa08a42b8834f1196341451e84af0f7201cc5b58b710842027c0978f2913721efc0ae40739efa13bc2a186f1115a06240d9855f1d61018e05187ab002621145b8803d16e62bf4385877f154a061c092809116ee05bc2778b6b0ae608141b586b50846061c23381af0562178441186fb12ca08a43788189030a0d0441582e100e6012c1b480cb0fce110201ece151a3627540098d9f1b4e06d43db89ab12861b7c5bb80a3006e3f245b58b7108423bb40b787ab1e023a74399841b0c123ca40c38b7315fa065455283eb1efa15fc7cf8063062e0fec02b8811013e02947b4877f0df218f42af88bf089e24ac4148d05147a12bc3dc82591e1a3c843ec81e91f0a187c3928f95128200f41f140638146004c5bb803716e61eac0c38afd07d63e7c58e8b151e522dc42108f011dda1b7c70a8d1b13aa367c6d381b50f6e26ac4a18e9d0e66106c3048fc916d604dc0168f0d1e4217bc17887431d4a1ee445f826b056214bc3c280631a0a0412016ce9d1d62150c4d0401381ce00b47be854f1bd6362c3b087970bce1b9405187ab1c2a3c0474e83db1e52004c42f82a90b8e116c3db8723109226ac4a18733021a38542a78deb1b161d843cb85e71d3a0f6c05187ab00260aa43db89ab12861ccc4b38d0510be3ca4073802d1efa2ddc372816f1e0222fc5b88eed08420dac20d86091f3e2dcc7b486f902be2dc40d784470846151c19d89a282bf3ac42a186b907561e9c56d89d3133a07e47868d9f1e420c6c3ec891b03d21ee47c28ea50c3e1d0c17884191ede3e047cb8517086a0bfc48b85030a9a0c740af410d9f923e7c5b98f6915fa2dc408684210f723a9443584ed03021be477682591e1a3c843ec81e90d6e3e3c23580f1117e06741e683eb071609c40b68a1b143a238a009cf291c2a153c6f58d8b0ec21e5c2f38e9d07b6039c0168f7d16ee06bc372816f1e022dac68d817f04da246c3db88890f72250c2fd8ea510d613b40c08b7316e23bb421082591e1a3c843ec833300263f247cf8f6903d2057435b83fb00a6015c7c68f8f094612841a081290fd2114c31481ab068e08fc4bd80c503e5004e5b884211e0238543728d8b1a3609b40bf891b0f721d843db888912863a7477682591e1a3c842a78deb0f2e179c1ed85fb1d4a21ac27681811e521f641998b7316d6039c0168f7d16ee06bc0b784230d6a3e7c3148f6903d23e1430f80130e860bc420c8f6f1f023e5c28b843505fe245c24282b5049208fc28180c51f2218cc4a289408027004c51a415f915a3e42073ce151b161d8405180e7055209143db89ab12863a7439989671a0a2ddc01b8fc9005a3df4372816f1bd63c045b88eed0842106c3048f9f1e522dcc08687b91d4a09647868f210fb217bc19982f11122057c3a18b77014600dc073816f005a1eac42f8f9f16e2116c42487231f923df41fd8f6903d23e1430f87251f2a11ac4fb88bf0dae067443983cd03f222b20afcd191ed207a47c2861f0e4a3e547c68f8f01e2128c4a789b71b3d04364b38d0512360c6c6cf40e79c2a362c3b08d1b04da09143db89ab12863a743998b6b026e2ddc05180371f9200b43728deb1e0205fc48d87b91d4a2254276818116e23bb421082591e1a3c847cf8b731e5217bc0ae82f11122073468289b71b3d00b605187ab005a217c376865316ee2dcc0ca847514122bf47b48b7108423bb470a854f1bd6362c3b087970bce3a741ed8b21035e1b940b784ef1e0207640e8882712ce0aa421181fb00ca14dc68287b708be223422289ab1b3e3e7c363800312860c6c399891b08361ee43048ea504b23c3479083211e521f640f4861b01ce2ddc0d7810d10d2266c0af40e79a3226dc4c582f108323dbc7c38f950a2e10d417f89170a063e44312832f0ba6039c51d402d96ee028c5b9819508ea282457e8f6916e210847768e150a9e37ac6c587610f2e179c74e83db164206bc372816f09de1eac7808b6b1a3604dc136817f04aa076442787b7104e))) (q (ReplayFast.packedGroup 6 0x137c46988d5156a1cac5c28b0704a608d202ac05509e21a540f3898103420d8202acb2b067e063c4c08721156a2abc62186bf170a26242f44043800e2cac3cf88ab035e0b2428c84d504220164497834d074a24a449184df156a293453387c310b20caa00bc01316ea069445f800713de23240d784d500b20b2428c821109de0634434871f055e1e7c11b857508460dec3be80d314820c641a08241011a247426f834502321c242d287ed0f120b044e980ef0392070c42a818b018607ba009c007055e005c0098b6b14262ddc003879f16d6217c33289f307da226c032402790be1a12009c013000e009c5bb879f002e2cac0d784f7055e108c0218087000625ec26d834705d60bf4446404390d2108c27b81af16e210b41fd8573062e03dc1de833b10c6027c0e940139ef6153c6cf800b1bd6179c00388c91a0a14843728da712661edc4d58017004e079445f88dd1d3a17dc5bb84f711562cac23a8eed0d5627bc02b879f04aa3ca470a80551286362c399831b0836246c3dc82591d4a004c0ce866510be20c43af82630ad60684162825f155e2482009cd8b1f3e3f2c7768b710dca004c4c58ef5049a3da2013cb77000e232468285210dca367c6d389330f6e26ac70a89430dbe005c3558eed0f3e0abc6f58f9f1d3a1ccc20d8043000e0abc00b8b7510d206bc27d879f108a009c3278384804f014c5ba84fb16e2015c216854d066e0fec18b837901ee227c316833b004d010e6c5831b12361ee412c804300d2284c332885f00c901a66c5805316ea108c0d784fb1efa3f2c7768b71117e015c3728f290026262c77a842d0122153419b8f69049a1f6c29a83fb0ae603dc47d8f8f13960cec182823f02320bf422780c50ef601a440f406596ea1f6c4c885b0804f0fbc50740178f3e001c4f788bf11ba019400388c91a0a14843728d9f1b4e24cc3db89ab1dda2dc435588bf11ba150c758879f04aa3ca400b81e51656385436f89430c06106c02a8d8b0636246c3dc80ad00861d0c77a8f0f044a18443ec85dd004e346c0ce866510be098c3758668802f005c5bb406596d60acc509819d12a201940d0883080cb2dac42f86650f3e09543af88031652263c4c28809076e135c35f88930ee9009e5b88d050a421b946cf8da712661edc4d589431dda362c18d891b0f7202b46f580430e863bd478782250fb23e7c09b8fcb004e172c20c83290e2d01563cf81870cee101a013cd05136e28ea00bc0071dda3ac42a182af0dbe180c20d88c91a0a14843728d9f1b4e24cc3db89ab1c2a250c5ba88690d563f2c5b88deb1e523e7c00b8f9f000e3bb47588543055e1b7c301841b1192341429086e51b3e369c49987b7135638544a181370d563f2c5b888bf0f3e3ca44228aa5040e346c08287b9015a010c3a18ef5012215347b484811f1a3e3c1b581190ef61d442d640179b160c6c48d87b9015a010c3a18ef51e1e089430885ef0b9628ec00983ab00c61f04048854d0c5a1e341bc401396d604dc68d8e15136d003e37984d2800f2ddc05187ab001e001c00982b10c91004e0098b77002e1094007818d0afa13bc3be802716d62dc402a81b90376085c16585f1011101565b580d3016205f41a0828d03e5009e0518007108a116a003c0a316e62bf46c58b77035e1b9400b8013001e063427787ab1c2a3ca403282a91ed2001c5bb80a30f56004c007801700ca3da46c5876105521edc7948b73035e1b940c6857d09de385401b8fc916e23bb4210806d0f46256c4ac8d9f0e8201cc45f89f7082a0eac682831b123622244a18f9f00fa12dc05782d105920b0468c805508c22194013857d04fe1b3a013c6330126009a02acd9f1b161b942778e15094e0262003c007031a15f42778423099212ac45f831911b6148c4fb83ab00f9001e7e48b7100da3bb43d1895b12b21d0400387a315fa06bc0c6857d09de0c5c13d84cd014220d423f8429108616ec0bd87030712087439c80a70e8e0dc4408863b06f20fe40ee849709c20152003c007117e27dc20a83ab1a0a01f421485931f3e02bc16882c90fee1eea013c1f30c66009c22a40af8ec21edc6cf831b123622244a184210afa05a41b1837d0a0e0de408e8d19013211841da885f0cfd02667be8f011f1a11fc0b8830f0f3901f657e81af0afa13bc3be807d05a20b2404c80590c0a182c07281f10c56227204cc4fd12462354469868b0ec501f62be877d031a13bc0b486f109fa090446a88d312d101ce3d18afd035e06342be84ef062e09ec26680a108fe10a425b88430b7605ec38181dd071218ec10e8747014e1ce2036c9f70ab10196009800f16ee2dc403287a30afa2dac38080a9059206bc0c684ef0ee221a4282876f0a160bec10780fd021e110c09540658146004c3d58b6b05922ddc0d78017001e0634277864916e215f4285809d0de101560d782c3102a146200bc0a30f5601b4155806516e6282457e800f04aa01545bb80a30f56004c007806d05562dcc5b88a0915fa047c032852713ee10541d588bf015e198434c807309de06bc266857d089207ec00b8357099501ce0f18a6914ca248202ac00713ee0eac45f80550d320d32036c013119a2ddc00784ef16d60b2405181af16e6282457e87ab16e2047c45f80a90afa1dc4081850b00b2090407e834d02b60d12032c0a316e606545bb400796ee) (q (ReplayFast.packedGroup 6 0x18641144251917e094456c8adb16422c8c614857f16ee2dd421187850d72095c4378b6b16e2032403689a3095202441b4878d07860efc131c26306f109465908b7115b62c8c15a8b7504a22b6c3c2425184ea1ad443a825107d20ffc138882a84a309c412842758d722daa138c86916ed09ae47481d284c70ad45ba81730166097403b829912e5001e0038b6e81ef220c07b4171933a24340b842539ed22dcc75880ad0d7a1f64374890d1e121d74066815f0126094c15e425f8fb209140e441c1839a26740ab816302e307040c0817084af2dbc0038b6c83af1af43ec888303a2022415e808d0c321be439381c082a722fc4e3815283ab2f140eb40f7811a1b840ea80f68187069c06141718df21f6430c8883012605c20e4c94b0391095630c82548453028c11441c983a21b840e48f9106860af212ac0a3110608a611482bc82e3074407bc0890579030e37480c281e303c44418f8d02be03da061cf011dd605c40614253811207660e881d908ea3df4370424d934a081a124c09f0a3a21ca122cf01084223c208fc09110b6155408f41a382ae068a11fcf291d623a742a1815b0f4e1ac4498823484730da40f742378dd208d62108f010692069c3ec8333121a3c243ae8225929618740518225057908a60e88098844b0264111c1d91ed21b8210cc7d9042b220c0e8400b85d2002a108c023003608bc16485770152280a103c25703f70a440fd42059c2a08e40fdc84d0b4507a6758890f03d1058e0ab816281e3220c30e8093057a02240e881d91f1e03c413e86e081ef074404680f683f3055c0b18f0883d3150c1a441c1884207020f3c1bd02f107567c881d483cb2db46cf86e50a29025e1b5809682f305e45b74119859e15e408c41018a4204045b641e396da27542a041d99f2e27c20eacf970a5902867ca80a0811b3e5404641d19f2a27c20e6cea71129024e7cf809281473e7c05141c99f3e175a065c9c10195071e20d80ca8387270430441c18c0e18320dfc91b1111068e2e788bc82cb05945bb411d823a2daa0a3c1bf0345009e0138b6e80e7051c03941bf80861d620dac0431b3e0cb43ac81b516d9039619380e4836f11bc07241b58dca25ba021c04316d906ce3b98b6c83432db46cf81a0834f3c0421086bc834b1cc468d41a38dca0bd20d0c6e50ff106565bc81950b15067e0aa856a833b2bd45518754833302a42be8198832b31142c2418d86da26c20c5cf0108420a120c3c6ad0d5219420c1c92b06cd0606210897e82ff375c5c182a70446173209cc20b055a04e20bec569102905e63d9883082e33c242a1890c811f2dc41b5808f078a0e4205cc17b017105be3da822f0ebd05b644382f310ad05a60cf848a82cf375c2da872d12321b644404165891e1394269415f81a6187423a8f7c82bb108c242415b84da1dac17c41599dd600b20a6c31b0ed626920a0c5210ed62752095cb6b1a3604dc0324125805a1af208eca7b14f2047416e411f96e209bc3838394823b19642c0411b85ee07ca08cc3fd09f1043e1688588800f001c5b9410d8c6627b40f94105815616c2080c6e5110903de04482bc81cf0d1c4bd40438dca010a066cf6f0199039675885430c050386194861a81a707a430d40cd83d23e1a065cf0d0c1d030e7868f2281631e5c2f340af8f2e1792005c00b0bc9029e2f185e481473f2431040a19f92176a04ccfc90bb1024e7e58620811b3f2c2ed40899f961762043c6d516e101f64a986fc80e70564364406d8b1e07ea035c0e116f101a62bd82cc80cb152417c8524808706dc499401788361832009c9a51b3d001e5bb8007002e2dac0098a1312a2255403482d106c2010c03284f7035e01ac0038013002e2dac3a28b7914261e8c2598b7080d701ac26e81a100d901a6003801716d601a40098043035e13dc0328a1312aa01ac26e84eb00db2dac4f9879f16561744332885f125e0fb43e387c280d72dac4f982b280d306bc003801716d627cc009837d00b20aca032c0070026005c5b5874516f2010c5ba818d0fb5015602c82b280872ddc00b8b6b117e06740038a1312aa25444f9801304aa010c45584e700aa13c427788a30d82196c15589610e56233a02ac007002e2dac509895112aa004c02188bf033a01a4168836100aa004c0348bbd002e010c0d7800716d6284c03282d116d6139c45588bf13e6095402c811b03aa114410c87df0f7601ac5328987037e059a032c201000e005c5b58a1312a22554009806905a2010c04384e7115622fc0ce89f304aa0844035860b0d8207c4155870312c21cac58385ba80ab01940d0805480d722fc5b589f30c2e139c455825508a208643ef86f514ce01ac1bf4069800e005c5b58a1312a225540098043117e0674034800716d606bc45f819d075627cc12a8169069a0502034c06500aa063c02c833e80cb2dac27388ab117e27cc12a80550c161b0432d82ab0e422c5c4b0405596d627cc1594043800e2dac5b88a130f461d145bc84b316e9005e5bb8b71035e004c1648007002e05345bc8237008629ac2ff84f700a624d42cc855f060e124419b830503e60d0404688c9117e13440e481c701de18c43c4404384aa004c00b800713de22fc02188dd03ca1e7c45582c90ab21e2439189c700aa001c45f8789138e005c3cf872313de2cac455825500b20d341d281d51252) (ReplayFast.packedGroup 6 0x5340ce8177005a08140d386e90fb22434199824501c20034023842f06d615cc08c887302060da416380f8808f3dec0e48f68801b2dbc5b880370f662db40d788bf000e01fc3c38b73033a01b43c28adf08860ffc0a9855d082a1e943de836b013a0b2c0f78127043a0e24006857307aa10245ba400d80d213bc08c88690206003402382d1020a1dba034cb75081210ea026caa50be60f72014c02916d61d14026802916d6095c6eb8d9f001638541748d1903c629144a180e504522dd40a28eb1045e3ca45b984751ef63c0405487a312b62dc4776854d0122108403181dd145e3da418e86f90c3212745b883c1043e3da47768e1505d2078c52289431e52150c0a5806904b600ac74e86e8815300a45b589f70ab101a60f18e1516de05d4103402b96e23bb40d3890d04bd00a65b787b316da095c01b806916de00ac41688bf015201fc5b682110aee0b2401b82df08b62dc42a6836b103a03241bb802906f218b40fa402b815201fc5b682c9006e053c45f846d0056014440e8b7080d3125434285af037a0ae45b8807f045e02442b0828f07c2207406481ad007212fc25c81db01f601a440a414f84522dd40a2803700fe053c12b822916ea2dcc504871b0b4205ec4bc8b70829f07c410e881d16e1013612b8b710122153411782b514d61e1c132804d029e232c19e8337102e16343c48236829f095c1178b71012215341308289056a29ac1478265006e15843c38b6d035e08e421784c316d61d143e583ad029d08e65b8803707c108de1ff87ca8453108c01b822f090a2dc2076c633056a06bc076805d856a06bc253805c808b006400f80210089089e0a088851b3d062636d8599031e1e845b54159902a0622065c5431d623a7478087a70386032c2108158823f047c5b840db8d9a036c3fa42258c560f2a043c0db010d084e5788b7883f307745bc8b71027e209c1c941eb96f21ecc0df88270d9907765b8854d06d60e4a0a7c3f50fad039e0038dd71a32078c35886e501cd05261f28149029e03ba0c4c48f03b902c62d1887101621652096cdd7031102d605a80ff025a2e0a0dfcb79013a20120d4c62b12b6065203bc07b16d901c603b807104b901ee003807b16ed06960388007030a01dc5ba813f04b901ee03d8b6b0352024403d87b3013a04fc0d241a996ea21a20d2c4f716d60106011801f00360ad40b981af04ba010203dc7b3000e024442f8095013a069409f81a900f6090c1b981bf02e618e412e84a5103e0a8440086510de61c6c32c865f105e118c1a2877a837f1ecc013413f827e08820d4c28b02e609720d2c1a50f6602740d487b3000e06943c88dd716ea3df400f801b12a63bb42be85731bd62dcc7b4894116ee108478083511c2a009c6c58d9f10d20aa474e82e91a32291423786b1134a250c43889190e6609644408a2f04a906a65ba8573032a2dca04ac2b90b5d01ee03d8094834b2dd418b800716ea061427d81eb08fe10a404887b3013a088405982b908b50626372816c82eb26941968d8b0f3634120b2cf8d1f1e16d454d888513661eb2075c293148a20dc0758884828f008c00f82130351048e01d803906f208e204ac09504b903ee09a83e501f503e61e183bf02c9039e68c8b6b1bae081c438832d016302dc51b409d82462db4590800716462dd47be82511c2a362c6eb8d9f05d20aa4522894316e62dc4776809d16d6346437289a5040e3c04210846f0bf628bc7948b6d000e3a747b48543082a19e412c86f91a0a08d40d381570fb207944418175045102760918b6d16ee06bc5908b7509de2dc40488b73056a0aa46c58e1504a22c8c614857f013a2c8409b812316da2ddc0d78b7509de2c8c5b884211dda3ca470a80071bae367c17482a9148a250c23786e51b1609447808f7d0afe031c064822b0fd237ac0a387a30e0202c45b88b2116ea15fc5918f7d04a238546cf8b6d000e048c15486e516e63bb45bb81af026e031c06481470f461c045668ad7045637ac2108f291bae0ba4522894308de0ad46c58f010de63a742a1814d0e66081c48c8a2f03f2220445c89b3112628fa058c4d11d3a150c0a68733040e24645178679046a07e437488811d62039c45c409d813a012c07c820d12f600c44e8822712561bcc45f868f11c102765bb8b7108423bb45b680071bae367c1748a451286002c780818901ca28bc7588b7116ea2ddc43483791dda2db40038dd71b3e0ba452289431efa02c439b809d1bd608fa058cb7516ee2db40d784ef1dda2dc40038dd71b3e0ba452289430dca3df42a180b103a63a74380814d0f4e17c4103823683132dd44348379062e0fec029807504920692018c03112f5051e2108f291b16375c7808f690a8622fc0a687850d72081c6828d1b037d048e5918b7108423bb470a8b2116da001c6eb8d9f05d2048c52289431852009c5b5813708de346c79482511e02150c45f81b91a0a28f40a385fb145e07e40c4868483f33df40e682351d3a055a0dccb6f0e761f3a0d2c0b10be106260038dd70fe61f8c6f58e010495048e0d281e281632db45ba84ef084e06240dc8122815f02c4057854f1bae0a4a0eac03f056a075440f41bf8a420be43db831b037e02bc4a183270bf628bc37c8513039a267435e87d9044a1d7474e81f884ab069c0b183210316095211bce9d00a63ac479482368453)))) (q (q (ReplayFast.packedGroup 6 0x23dc0bbcb6f10be1a1423289bc82eb0dac5b840f996e2153445f836b078218b43c440cd96e62dd423a8f7b1e022ddc7b48f2900d6108406680f9034e177c3ec81c302e9033674e81a304ae375c6cf89a51bd624645b98881016e1e444a789bf089a341203ec257056a2ddc03e88bf13de26e2046cf7d019a11d40af808c80bb252c30e82230125014e319805c804b06bc27b807f00ae0fec029855f060e26b4248831107de00920bac5dd014505c6066815f03b2024a0b4ce9d02c63bb20b2c18116e104466cf81e31b162db46cf86e50499002e7b48eb101323a741ed85430c0628bc37c8b7316da001c6eb80891b3e37ac6c582a90ec21b8c4a1802d01f61af40b287d901a6220c6f581111bae03ac4a18eb10a86002c74e83db0c0628bc7b486f901f6024c0b281d082bb153449b4045845e01120a8cf0107a21af200bc259002d016e2a6805a818704c40a886b2801b3da406681d1001902b67b487d90642028a03ec22f00fa09cc5b840a39ef62dd45b98f6908ea028a050cf011d6202b406181c7014104460038b6c81fb027407e8110829f3bb45b88421002d051635880ae820f20dc080844d1a0902f61ff89bc815f3854438408396e202442b0810707ce0e4a040cb2b13690186003823b01ba03fc0b58bb5035e0fbc010813900c2020c0408781085e02f405782fd0b22123c40a862d073a24e42e04141856a08344a2413f8df203ea065ceb11d3a032c06180a18df20282051c6190145028630c80a08147085404940139a36004a050c219012502360e88092801b003404680a08127003404980a2825b02741128b7881b7226406d41238a9a04fc5bc411d941a10e2088c09d0795042e003812c801b003415e40999b3e2db400389768113367c5b680071bae0ba2006c099001a0222082c1a516f101de03b8b7881fb06a45bc40f7801a03da04ec09d16f103ee006825281f300340eb40f3801a05c2078c00d0381024e0068092811b003404640ed801a03c204bc00d012d01ae006806a81cb003447d40e18b7a2de206ec00d070502fe3418b7880e701cc5bc40b98e8a2de2057c00d0fc902a63bf8b78813f0034320409588762de2043c40316f101ee4ac8b7880d3256c5bc404794122de2021caf516f100360068b76806f217c32f87fe805f1d944e140298596260a006cb7116de2db4014807b012215340068b6b0f66010c031836b03ba0c7438c8ad315be00ac1bc83ef004e03b2014c02900862b7c569800d16d62dbc03180910e320fbc42f89f70c160e241d589cf005e00345b68b6b03ce00dc0bc853702d100be5ba843b0a4e04745b9402980862b7c569800d16d62dbc0318b6d000e0244014871907de07741df83c3013a1ecc42f89f7005e02540f3854d006e0eac45f89cf008e2dd4211815d147214dc51f806d04c5011e42f87b3013a149c0fe834c808700345b589f70ab100be5b586590cda1ffa015c087072500365b680070056003403f83070f0e2dc2015c00d16da00dc217833b0cf500365b681af16da2dc42a6836b0086005401b802b0ae613bc08c88bf056a011c1a0800d012200bc5b8854d06d6010c00a80370056108c2b98485117e0ad40238341062a08c4006809100fe01a4088810b05be2042017c2df06d206cc1bc820307ce00ba034c0f501e60e640914043808e00340158b71006e108c24288bf008618c41cc823105961ad44d18341056a00e4079404780562db42778b71000e02442a68040808700ac5b889a3006e108c242823105960034339402b80562dd47bd800d1a0a2db40148b71000e0dac210854d1bae37ac00a88bf05be010c0fa89d30c5a0c041e3821f0151010e5ba8b6d00522dc4003836b117e0b7c2108deb001a34142a680151ef6375c023821f00860f1c054404396da001c5b8836b117e0b7c21780910a9a00dc1c9839107ce0f9413483ef017e02f4569851f0aca10dc0fb86470172161a015cb71117e2db4003836b0a9a01a47768b6f16da00a45b88007117e0b7c78084210a863ac470a8deb001a341429080af1d3a0f6c3018a2f1ef6375c1498f29012204dc1b5854d102e223c06e82e107560fbc7b48f8d1a3603e437c86190086362c0da82790342079437186e910ae07340f4802a80d30384034863100c6027c1e281f5137a049c07e82cb0a3e22ea034ceed16de2dd45b6802916e2001c45f82df1e0210842a18eb11c2a37ac0068d050a4202bc74e83db0c0628bc7bd8dd705263ca4048813706d6153410f80e10c62018c1348d1b15a62b7c02186e3128600b40d387d9066603941e3839107de03e40768b731ed2250445c80d300d103e645f89bd0da2035447988ed0286066a072cb75117e0b7c7768e1500522db40038dd70a420a4c3718943005a37ac10f8e9d1ef63ac47948b71034e1f645b98f6908ea00f406989b300d103860068b6d000e2dc4048807f056a1e1c4a3853e81533bb478085431d62385429080af1d3a0f6c3018a2f05263ca45b98f6908ea00f437c89b30c3220dc4a1802d00d311d42a18f2900561ba443886b1044d011e5b8854d013e023c1e280bb076500365b6802916e200dc794800708423bb45b787b31c2a3ac46eb8deb035e1ef474e8543028222fc3d28443082a15740a980af052606e478083ff1a360f6c6c5826d0c061b9403686e30d62367c5178b731286) (q (ReplayFast.packedGroup 6 0x2ddc595847902de0372005c0051172002c15a803b16de001445c800101862dc404880030db202dc5b9844d117e03bc4e986ee80172ddc37980050e6e2db45b98aa500a500060058b6b00c60002005c00b16e200044e98b7716da095c3c3802480172dc45b9800b154a2ddc12b854d001a025c04c8e9d1c2a0f6c0358deb08423c047768f690112367c6eb8f291d62150c011400b800a2ddc5b882570a9a003404b8f7b16da385400089d300d610847808eed1e521e1c012800a801b2dc40008b7300522a942a6800d011e0fbc4e983dd0ea21d5c2444029801a2dc4062829b16ee1644000800500322814383854d011e0f941f3836b16da06bc107848f02b2170401c8060801b00345bb859116da38545b880011d3a0f941f389d304ae01ac6f584211e0200147768f690112375c794802f001a01fc5b8800101220dac2a68b7716da2dcc55280290ae622fc015805707f6157c03a8317089e0e0413b892b037600d401f877a80572dc45bb8e15000a087c5b98aa504ae00a45f980e50f6a009c0358deb1bae367c68d81e30d6200ac7b48f2908423c0477680991d3a0f6c4ea80eb12861ccc51786f90a8603ea017c2a900a6009452286b109b206dc4a182a70a8628bc438813e8057367c68d81e316e6095c6eb8871040e113410d402996e200045b98aa5001a026474e8b7716da38541ed89d304ae01ac6f584211e023bb47b480891b3e375c7948543004a3ac4011c603145e1be405187d9034e00b44a18107148900365b882570f0d00065b88b77000a000400680910e320fbc2a6836b063a2db4011802916e62a940118b7100020034048871907de0f7401f82b50a7d00a602982b50de614fc45f893880472dac00683aa80231f140724001801a2dc412b80910a9a0dac1c983bf078e0f0c38c83ef063a00145b78b7716da2dcc0088b7500461ed43d787b108ca0374045856f00a61e1c28082b500b61bcc24787cd0cb605740bd81cf0322237c03c80010b3e1a1c34680290c9a16ac5b54023801a2dc412b80910e320fbc2a6836b07260c740028b7716da2dcc0158023117e1a8c02982b50de600bc473892b12f5008e01180991d3a367c5b88b7704ae01ac6f58dd7000a34644ea80eb0bee078c358854d06d600ac06e856f0afe2dcc0088b7508ea3dec0488393077e0f0c18e821f1dda3da45b68f291b16014c0d7863300da09844d284d9091e05b448c82a7016a01e439982ed03120282015cb7300222dd423a8f7b1d3a2dc412b80050a9a0dac18e821f16ee01ac6f584211e023bb47b480991b3e2db46eb8f291c2a0f6c015800d16e2024438c83ef16e600cc45f86a28067385411880111ef600345b8842116ee01ac78080051dda2db47948025001500ae68c89d501d6250c3998a2f0df218640118d8b0dce06bc4d282590c6a24640d388810fb2058c0154023804e2daa008c00d16e2024438c83ef0a9a0dac1c9831d000a2ddc5b68b7309de025c2c78591035e004400683aa80232dac0d988bf058e1a8c01e826e801b27447b48f2916e210847808eed1c2a2ddc12b806b1bd602240088791106e250c04c83271bae367c68281010d6221c42fd8a2f0df2153474e800d16ee3da47948b7108423c0477680231c2a095c0358deb011200443c88837128602641938dd71b3e341408086b110e217ec51786f90a9a0dac3da809107260efc1e18e9d04b2069c3ec80330145003612c8097034e0032019c25716e202442a682b5016605cc5bb8b6d035e16442c784ef030a141c16881470d0a0562008c00516e215341b5831d03e600ec0028b710a9a0dac18e81f30122004474e89d10f1a38546cf8b7116ee095c0358deb1bae0014682852101d6250c7b48f2908423c047768eb10a8602641ed8603145e1be45b680e701f500ae12280f68023008c3da8b71012215341b58393077e2ddc5b684f7009e2774015801106222744074803316da013c5b78b7709ee2dc4048854d06d60e4c18e80050b1e1644137836506b60fec5b5885f0d0a00f2019c09f073e0d6c1b28033057613ca015cb6f16ee008c4ee8b6d009e08cc3da8b71012215341b58393077e0f0c18e80051276085c01a8b6b10be02f42c8802a817b2dac5bb802313ba2db427b8e150f6a00145b8854d06d60c7410f80970e3a009c6cf8b7116ee095c0358deb1bae001468c89d501d6250c04481e308de2dac6c581111d3a17ec33c80cc807b1364029402b83da1a14348805301d2123a011cb7316ee095c5b8854d06d603742b98b7501220e4c1e3806b1bd610840028eed1ed202640448d9f1bae3ca470a8e9d13a200f41ed8d051366040441b86b1128621c43998259002e069c37c800d8fb2028a002ce1516e22ddc12b806b1bd6375c00282a90d620dac2a680910056274c00e8b73117e003443885a3121227343f08d04801b3ca400e80f900463bb45b8836b04ae153474e8dd7011200141548a45128609640a887d91ed21084780809907b61ccc51786f9012200ac4e983c10a86028c07d80bd0db9001604c8b7101f20dac12b854d111e3a741ed80910056274c1f78b7700d637ac2108f0116e6008400e89410a8600140118eed1ed202246cf8b6d1bae3ca4552804d117e13fc2d486d11a0a20dc08089430d621ccc4388a2f04b21be40a887d901a60034122890d02d21ba44408eb10326) (ReplayFast.packedGroup 6 0x245b9800d008a00fc3d18091002e2ddc0d782b5075600540f980530c660174258876e803f274c52b401b802e2dc45b98001001e0034022803f0f4602445bb81af056a274c3c5830106f218ec029805d09621dba00acb71018a017c09380c10595003e0038b71001210a402a8b73007a0034022803f0f46024400b8b77035e0ad41e089fb102e005406d808307de033c0d883e50b8621ec1dc80ab014a07bc0d680390972076c028842900aa0034022803f16ee22fc4de89f5117e000c15a8045043a03240d68023097e13142b581550c5e2894014811902f9002603788ba80032ddc00b8b73007a0034022803f0f462dc42108f01000e02447768dd71b161d8414980a7035e0ad47948e9d00020f044fd8817002a0e4c04183ef019e0f942e1800902d6003c0b585c3022e0b3c1fe81150772134c05281c50ce207ba007c1b110f60ee46f580ab014a07bc183821d035a014401c80611196056c00189bd148a1ac44fa85f71082003c46580450de612d40cf88e6801f28bc0ed820f102a0a9c2b4801e80130034022803f0f4600f42e1800701222ddc0d782b51042097407f801b04162054323800907fa15e408a83b916ea22fc00780ab000a18dc0c88055045a002c001865110b20ea200dc1af056a077c0ea86f307b900065b9800d008a00fc3d1800716e2024400b8b77056a00845bb801716e600f40068045007e1e8c5b881af056a031409c806705460c7402f808307ca191c016812f051a03140248067054a1e8c04882cf07fa000443980bb16ea0b8c00d8303118e0c7c02b82e680030004070402d902a056424781db02d608ec268803901ae026c369402183e6014c02e8173016613642708483028e09740028041053e015427a86930e0e1b3200fc887024a02b200dc85f001a011401b818710021b5c38d878b0dfd005e5b88b73000e2ddc5b58033008a0034413801b00ca0f040418021003a25042a18eed084202446eb8d8b0ec20a4c0538e9d1a3209b452285f710be06bc79484150756018c682881701c6034402381f90aaa3da42148b751efa120c44b847109de16c46f5857901561ac42438e150162250c6cf85fb002e19e4050814d00860d5c1fa815709a213640bf401b9dda2ddc5b580330842001c6eb8d8b0ec20a4c0538e9d1a3209b452285f71e02217c15a805b094e05cc1048eb10de607544fb8543117e180c517801b0d7a00b470a894280373da479486f9003e006c4a0824316d606bc3ec80ad01a613bc049852903a2065c44186bb0c2e3df2032c00716d600cc7b4814b1dda10846eb8d8b0ec20a4c0538e9d1a3209b452285f71e021b9479484151a0a0194186810b0e6628bc37c8e15040a079412c8163034e062c034c24502e1018600080fc80bb0004082405b800201da02ac001037d013e000812c808f00040f5404580020272021c001046900fe0008194807b0004157403b800202fa01ac00100e500ce00080b8805f0004054402b80020a72014c001012900960008086804700042874019800201ea008c00100d1003600083868017000410940058002011a001c0430003000c0008b7116ee367c12b8dd700d637ac35882a90202078c6828d1b13a227cc0bb40039ed23ca45b7800b01122dc45bb806b1bd61f4c4438099064e3a7439980031c2a21c433c800116e6001433580190f32050c2f68aa501222554620836b08ea153477686810a861dec47e8eb10dd203cc7bd80110019006600c8b7316de000c002866b000227bc5b883c71156020434089b880332dc41b580010a9a02443c58432800b00044f7800516e20244008c01f00322dc42a6836b06f21e2c205400596ea000c0028b6b16de217c5bb842300222dc2002cb7516ee21a45b68005000607cc011897b16e62a9445f892b1051008e5ba8b7716e2108c01180250f6a0392012cb6f10be1a14001402381323a745bb8b6d1c2a0f6c00582571bae02246cf8d0502022914443873316ea00140f9804b004637ac2a1887116e202442778f7d1dda3da47948193110206bc03682b5007614140a482cf058e1264078402396ee2db42778b7109761c7c2b64003804a000c00682570132375c04482a9148a002c44383271d3a1ccc7768f691e5238544388259029e1be405180290fb100360028b6d0c66095c15a8b71012222fc00089ef16ee06bc2a684ef02ea008c038800d03e62dac46487930f19008e0008b6f04021dbc02a40038132095c6eb8089055229140058887064e3a743998eed1ed23ca470a8871005209643ec814f0df22ddc5b68b7509de3df4002802500a6136415a8b71012206bc3728d8b00163da45b9888300ba057c04981d11f1a3e3c4a088ad093e000c0b08175096637ac70a80230056346c68c8505059e0b1c089870704d500ae74e800104ae3bb46cf8b731bae3ca44d2816702c61e0c16c88c91a0900a612b8e9d0016375c04482a9148a221c0008eed10e209640b281631102232403e8d051bd62732012c2570132375c04482a9148a002c44383271d3a1ccc6c58eed1ed23ca41eb8023002e1be40128d1b003e00645b8809106f2018c0ee40259c2a3ca47768e9d04b2095c5b8854d056a01146f58dd716da1b946cf89a5123222040b181650fb21cbc0008f6916e6232468282d90baa1e0c04680ec8047002c057400d831e00045b8854d16de))) (q (ReplayFast.packedGroup 5 0x40068045007e004400c831316ee06bc15a84ef00020034022803f0022006433b803d16e21e8c5528795117e002445f8b77035e0ad45528795028617b4017805903fe072c29f89d3000d002601580230442009401a818f0ede072c31d853f010610143c583e507de01341ee86ef0eae090408781030af215a4459400781aa2382000c017001a01145bb8b711dda02445b9803f007a1e8c0088f690002131c0918221009e2dd47be8429043a003c004822b1bd600540d581ef000e0ff41fb81b113a6004c5ba831509de156c2aa81af049e12340ac83790272046c1434013818a250400f4007800e375c6c587610526029c74e8b77002e2dcc01e800d16e20114000812316ea00241108429007e1e8c00884c7009e3bb40488f691efa003c00a81ab02b629142fb821d045637ac35881ef062a13bc2ad8555035e1b9479488731282007c127848d003a0de40f9801b06120bdc2af877910820f940318159002604f40858919054e0bb4050401f800e375c6c587610526029c74e8b7702b629142fb86b1043a06ac0f78b7101223bb415a8f291bfe099c44381730e6607cc184855f015e028200ac00d16e201140918b750ab615545bb81af047a091c0628015003a006c00f8133026a056200fcb77002a2dc406288c50036007c105820f0c7618cc40a811f0e0e0364207401f802a2dc406284ef012206bc15a81e103be0b9437984d9091e09bc08f8707081e17141f780d912721404086810901e900765bb84ef16e206bc16782c702b2074c09d83e507b2103c06c811e80372ddc2bc8102802b06bc15a83fd07ee20540ac82c70eed002600b8eed000e2dc40488b73007a0034022803f0f462ddc7b4800104420044263804f02462dd47be800f1bae362c3b08293014e3ca474e8085001238546f5823d07b60aa44348dff018a291435883791282250c438818d0e660fec050400f918a2ddc0d78f291b1600c4098804b028225ec00f86f302d6093c12381b11bfe06646f580071bae1d8414980a71d3a20dc2fb821d02b60eac49580130d6204a4473810b028a07bc1f78a1d0e6609643378f8f0195002606383de80032ddc00b8b73007a0034022803f0f463da45b884211e02001c0488eed026e375c6c587610526029c0d786e51e523a74000801d0062012c4bd86f309b2138400f81b10012003c06f8b710122007c4bd82b5117e0eac49583770c5e0fbc496400f92f62dc4048838d0f1a0fbc45f81828013341417c8a451c2a17dc4a18733145e1be445f83ab1256239c68d87a9024204ac44981fb1bd626cc12c8595034e22043ec816300d1000600d81b100360004007800716e2) (q (ReplayFast.packedGroup 1 0x40068045007e004400c867716e21e8c5528795000e2dd40918005023a015401184630016000c0a185ed0ef600ec0a98927075220e442c86c4800f) (ReplayFast.packedGroup 0 0x16de2db45b98001001a000c0138b6a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000810a000008040000400000000000010048010000420200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000810a000008040000400000000000010048010000420200020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000810a000008040000400000000000010048010000420200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 58, 76, 87, 90, 100, 154, 174, 183, 205, 207, 212, 219, 234, 250] 0x40004000810a000008040000400000000000010048010000420200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j12.mp hpred)
