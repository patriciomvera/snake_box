import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a31461845)) (.fork (leaf 0xd619431823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a625c49883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d21a432849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x79072)) (.fork (leaf 0x17a2744681d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11d80a)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1422644a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e899) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023c4778ed)) (.fork (leaf 0x19a2b44688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xcd593242)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b234464889)) (.fork (leaf 0xda1a432825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e2644b893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f636c5d89b)) (leaf 0x10f1ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e26c4b81f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x15224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11f88e)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xd219c32849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d81b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb5563234)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf61dc39853) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x20230440841)) (.fork (leaf 0x14227448821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e638c69873)) (.fork (leaf 0x10d18f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd4da2246)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619c31823) (leaf 0x12689c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x16a2744c895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d439855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22a452889) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61bc3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4b88f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220438841) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11e88c)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466891)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x129822))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17627c4e89b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021e43b875) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb155b2b4)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235464859)) (.fork (leaf 0xee1d439863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x620bc1682b)) (.fork (leaf 0x1822844f891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10c15d) (leaf 0xd159b244)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a23346588d)) (.fork (leaf 0x1ca1b432825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1141df)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21bc3584f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15623c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x120890)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21e434867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a844))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb956b236)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd212423809) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c62ac51883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd85a9248)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 11 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3345688d)) (.fork (leaf 0x1722a453889) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac3184b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x104139) (leaf 0x640a813024043084)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043e861) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1b22844c889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1d239c728e3)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c436851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1941a825)) (.fork (leaf 0x14227c4e821) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xcf597242)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219422825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17a2ec568ab)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b435865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1922a444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc758730c)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21a433829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c470881)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x102a03) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11b806)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1e61dc39863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xee19c2b847)) (.fork (leaf 0x1101a1) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11518f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xd65a5348)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232463889)) (.fork (leaf 0xca18c22825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2744a815) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3546685d)) (.fork (leaf 0xea1cc32835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17a2ec4e89b)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1322240c809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a473869)) (.fork (leaf 0x14624c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc3d802fe)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762744d88b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021e434859) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb355f2bc)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xea1cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844e899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f63dc79873)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x15a2444688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xcb58f240)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1d21c434865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5702e)) (.fork (leaf 0x1422744681d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021f43685d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xbc5712e0)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x133836))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12581a)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619431823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea35469855)) (.fork (leaf 0xde1b435863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128649276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1bc33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b22644a889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1be36c6b8d3)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda19416825)) (.fork (leaf 0x1822844f89d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2744888d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xce595242)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d236464889)) (.fork (leaf 0xea1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3945a8a5)) (leaf 0x1622b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1be3646b857)) (.fork (leaf 0xe21b435865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15226444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc6d8623e)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023f470881)) (.fork (leaf 0x1b627c4d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb6565234)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e634c59873)) (.fork (leaf 0x11218f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xd5da4246)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 10 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22e454889) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61ac2582b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x18620c21803)) (.fork (leaf 0x17e2844f88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c72869)) (.fork (leaf 0x14622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc357f23c)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466891)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1762744d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021e43b839) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb255d2b8)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23646a859)) (.fork (leaf 0xf61d439833) (leaf 0x131832))) (.fork (.fork (leaf 0x103145) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c48821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e23c4580f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3346588d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x2023e4748d9)) (.fork (leaf 0x111197) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1181df)) (.fork (leaf 0xf21dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0x104151) (leaf 0x1f63cc5d8b3)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c63857)) (.fork (leaf 0xe21bc3384f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da3946686d)) (.fork (leaf 0x1962ac45883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a433829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x4e01c)) (.fork (leaf 0x1422744d895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c53867)) (.fork (leaf 0x1021f43d83d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f636c698cb)) (.fork (leaf 0xf61cc29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd219c32863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x142854))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd95ab248)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61ac33863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622a452889) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b23544a855)) (.fork (leaf 0xf61b43582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c861) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc157b2f4)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e639c718c3)) (.fork (leaf 0x105177) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee3cc738e3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c428831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2744680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10315d) (leaf 0x122894)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a2334658c5)) (.fork (leaf 0xda19422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x10d1df)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2ec5a8b3)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1da1b435865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x13a2540e815)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13623445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc8589310)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21a433849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10617b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb8569236)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb215c2a853)) (.fork (leaf 0x1c629451883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x124898)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232462889)) (.fork (leaf 0x1ca19431825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3344e85d)) (.fork (leaf 0xea1cc2a835) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17e2ec4f89b)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x19222424809)) (.fork (leaf 0x1be2844f81f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x18628c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc4d82302)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e42c839) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb4561234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1101d9)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722644b889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846e8a1)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x114a27)) (.fork (leaf 0x15a2744688b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x121812)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1111d3)) (.fork (leaf 0xf21a432829) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x72064)) (.fork (leaf 0x13a2544681d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce38c53867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a625449883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdb5af24a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354628c3)) (.fork (leaf 0x1c61ac32863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea35469895)) (.fork (leaf 0x1d21a432829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11d88a)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722644a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde19c2782f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4e891) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2744888d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xcdd94242)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1b434865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21d42a835) (leaf 0x13583a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da394568a5)) (leaf 0x1161ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be3646b897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc658523e)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023fc60881)) (.fork (leaf 0x17627c4d893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb5d64234)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61dc39833) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1942a845)) (.fork (leaf 0x1822844e821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e638c59873)) (.fork (leaf 0x11018f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd55a3246)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x10e1f5)) (.fork (leaf 0x1aa2744c895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21d439835) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22c454889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61ac3184b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x14620c11803)) (.fork (leaf 0x1be2844f897) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x12622c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43b869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb1d5c2b6)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23646a899)) (.fork (leaf 0xf61d439853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x102145) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c22844f891) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd1d9c244)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca19422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x116a2b)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1ee3cc5b8b3)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da394668ad)) (.fork (leaf 0x19623c45883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x87)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb9d6c236)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa212422809) (leaf 0x20238440861)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224446889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd8daa248)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c31823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22a453889) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61b43584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043c871) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b22e44c889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e6394718a3)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3cc728e3)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c434851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744680d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x122814)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1d436865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1722dc5a8b3)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1ac3282d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba1540e815)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc7d8830e)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e635469893)) (.fork (leaf 0x1d21c434867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023c460881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x104a07) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb7d68236)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61dc39853) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac2784b)) (.fork (leaf 0x15629451883) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x124818)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232462889)) (.fork (leaf 0x1ca19431845) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ba36c4e89b)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x15222414809)) (.fork (leaf 0x17e2844f81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c64869)) (.fork (leaf 0x18624c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc4581300)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023fc778df)) (.fork (leaf 0x1b62744d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e434839) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11a804)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x10e1d9)) (.fork (leaf 0xea1cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1422744c821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x123816)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3446688d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422644b889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ea3946a8c5)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1101ef)) (.fork (leaf 0x19a2444688b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10f1d3)) (.fork (leaf 0xf21a432849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x6a054)) (.fork (leaf 0x17a2844e81d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1021f42e83d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbcd722e2)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x12e25449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12589a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac33863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf61bc3686b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbfd782ee)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee19c31827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722844c889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ce39471863)) (.fork (leaf 0xee19c2b837) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1f63cc6d8d3)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1b235c6a859)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023c4768e9)) (.fork (leaf 0x19a2b44888d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xced96242)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d434865) (leaf 0x12789e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xea1942a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b8a7)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43582d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde13c1780f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a472869)) (.fork (leaf 0x19226444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc758723e)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635469853)) (.fork (leaf 0xe21a433849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e470881)) (.fork (leaf 0x17627c4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x10117b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb6d66234)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba36c6989b)) (.fork (leaf 0xee1cc31833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xde19c27847)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11318f) (leaf 0x141852))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xd5da4346)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1b432863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3546689d)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14227c4e89b)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12222408809)) (.fork (leaf 0x1be2844f88f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc357f2fc)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62744d893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea39471865)) (.fork (leaf 0x1021e43a859) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb2d5e2ba)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10c145) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63dc798e3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd259d338)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023e4748b9)) (.fork (leaf 0x117197) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba354668c5)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21bc2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a432829) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x4f01e)) (.fork (leaf 0x1422744a81d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c71867)) (.fork (leaf 0x1021f43a85d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbbd702de)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd9dac248)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 11 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xe619c31843) (leaf 0x12681c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a452889) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac3184b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x20220438861) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233464851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x106a0b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4c821) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63d479873)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10815d) (leaf 0xd0d9a244)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da344668cb)) (.fork (leaf 0x1ca1b432845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x112a23)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1121df)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1b43582d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xea1541a815)) (.fork (leaf 0x1be27c4781f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15623445883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x120810)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a433829) (leaf 0x12b826))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x85)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021f43d875) (leaf 0x12363f272))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb8d6a236)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf61cc31853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1cc2a853)) (.fork (leaf 0x15629c51883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16224447889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd7da8248)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232462889)) (.fork (leaf 0xda1a432845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x10f195) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1be36c4f89b)) (leaf 0x3543a8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235c69857)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11f80e)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb4d62234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61d439853) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844e891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1b235c6a8d3)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x130830))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1161ef)) (.fork (leaf 0x19a2744688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x121892)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1d21e434865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x73066)) (.fork (leaf 0x17a2744a81d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de39c53867)) (.fork (leaf 0x1021fc3d877) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xbdd742e6)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16625c49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdbdb024a)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118e20e8bf088c310745f7445f87fe2f4a202c405178511762028bc0882f105c5da441f882e2eca1fdcba5083e0fec5cb4449883e2e4a221ca6f0c39110653985de887f29cc2ee443d94e6176a21dca730bb110e653785ce859f29b41674437813e10d61ed8112886712e4173831488631b443698a8c885f29f4403899112c910b64038991104d10ae1c5860d10ca180a214cd8105d2360a213cd6300023592212c7910f261e543cb837f10a22154546442383ce29e20c0ca7102fe060220cc07d00e9100e5e58bcd011b18640468a7a880331441e18c5287fb31bc638817f94f205fc3838a7e87f3317c5638c6087ef31f41f38c7e87e330f461d8c0f157e304207ec0fd184d002e0058c37184e0fd4005841b083a30dc1f88be517ea301c005841d07fe30dc1f88c39183a307c6078c1118062fcc2118be287eb2fe455e8bfa87e3309c5ed8ab517b9002e21283f7083a2fdc20d8be908322f642028bc908060fd41fc83fd08020fc40058f131e222d62005c00b16cd0fc61f88b74880310045bf43fd87fa2e321fcc3f917390fd61fa8bac8807100c5dd43f7883a106c1ff8405082e302c6068bf917f62fd45f28be717b62f545e18bb5084e0fec1fb8b95172e2e445c282131705109e5d28b9f0209109620e841b07fe30846118c0f182210846038bf517ce108e5e98bcb155a2f32210cc11181e2fe455d8bfa883f107c5c083811705107e1fb8b84883b2fac1e88bec88370ffc20c8bd687ff106c20e83ff07f60fdc5d38ba917422e545cb8b91170a083c5c1441d882e2eda20dc4051789106620c841708062ee220cc405178d105e5d78003176110165de838b177d100e1fa83ff17550fd61fc83f517350fe61fe83f917150ff620083fd16f9100620084031e223c3c5ab440380162d92200c3f116e50ffe1fa83fb17310fd61fc83f517110fe61fe83f916f50ff61fe83ff1e1e3c345aa43ff80162d8a1fec3f116e10fee1fa83f7170d0fd61fc83f516f10fe61fc83fb1e1a3c2c5a943fb80162d821fcc3f116dd0fde1fa8b7707ee0fe47848f07169d0fe60058b5c87ef0fc45b543f587ea0fdc7858f0916a10fde0058b5e87eb2db41f8ca7116d1002e5368b5a80130024581800a87df0024580800a87db002457f800a87d7002457e800a87d30024579800a800f0024570800a800b001454e800687cf001454d800687a3001454c80068007001454b80068003000454a800287870004549800287170004548800287030004547800286ff29cc5378a8886eb29c45368a8686e729bc5398a8486e329b45388a8286df002c535800886db002c531800886d7297c005435b94ba002a1aaca5900150d4e52b800a86a32954005434f94a2002a1a6ca3700150d2e51a800a866b28cc00543339462002a194c9c700150c964e2800a8617270c00543099382002a183c93d00150bf649c800a85f724dc00542f9904a001a17bc823000d0bd6410800685e7207400342f19036001a177c819000d0bb63f9800285d71fb400142d58fd2002a169c7e700150b4638a8006859b1c4400342cb8e1e001a164c70d000d0b0e385800685831c2400342bf8de2000a15ec6ef00050aee37580028573192c00342b78c92001a159c645000d0ac63218006855f190400342ad8c7e001a155c63d000d0a6e31d8006852f18e4003428f8c02000a137c5ff000509a62fe800284bb17ec001425b8bee001a12cc5f5000d09462f98006849f17c400342378bda001a119c5eb000d08c62da8002845b16c400142298b5e000a109c5ad0005083e2d580028417001c2d4800483cb001c2d3800483c7001c2d2800483bf001c2d1800483b7001c2d0800483b3001c2cf800483af000c2ce80008367000c2cd80008363000c2cc8000835f000c2cb80008333000c2ca8000832f000c2c98000832b00242c7800a832700242c6800a832300242c4800a831f00242c3800a831b15fc004418b8af600220c4c5790011061e2bb800882eb15cc00441698ade00220b3c55d001105962aa800882c31334004415d899200220a9c3f1001105461f78008829f0fb4004414d87d600220a5c3e9001105261f38008828f0bf4002414585f600120a1c2f90009050617b8004827f0bd4002413b85e60012088c2f10009043e1778004821b0bb4002410b85d60012081c2c30001040615f800081ff0af400040e585760002070c2b90001037e15b800081ab0abc00440d3855a0022066c199000903260cb8004818f065400240c583260012061c191000902e60c68004816f062c00240b583120012059c187000902c60a98000815f053c00040ad82960002055c149000102a605c8004814f02dc00240a5816a0012051c0b3000901ce058800480e302bc002406f815a0012036c0ab000901ae054800480d3029c002406780e20002031c06f00010186036800080bf01ac000405d80ce000202dc06300090166030800480af017c002405580ba0012029c05b0009014602c8004807b015c002402f80aa0012016c053000900ae0288004805300b4000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x6ac0bb84228b1329d42e485888ddf23dc59e88fc8ddb29e40b881f503e11bae1508047022515662ac8a7c8dd323344698a8c8dcf0c5418c82db00b20dd2362c6c51745118e2318c2e8d671acc76c46e58d663b5a371c4631861100e2018bce8d271a4c5ef46df9a1a1e6468746dd9c2e231c70c46d99a1a1e7c68743e1854e0f8435881148daf24442f688f910560dca36ac8450b9a00e453a46d3860623e2368c00506e91b3e6a482a71a8d1b1e68d8d0d15be343a33aca7501de2ae407645b78cd61eba2c5c2e708b102b605680ab084507be0f78a7888df0a9c53c84c3009a108a232c17914f1117e46188bf151910862e0883e854f0a9c53c441d8b162a0220dc16b0c010ef61de88c714f51006261866087ff0e042db43fd8e061e4c3c343f990ca21841b943f7822e2acc08e40fd873e0e6c54540fb9ba60cc46ea40cb91f62d0447b400b87f21b1c1fb83fd080a31b4200846508be002c1ff841b083a313461d8c4f17f2108407d8bfb17f230f461d8bcb179a032c33a8a7481f72f4c5f380fd17f230ec5ed80fa81fb2fd45f18bf31812307407e8c3288bf117c601846f07e23062232c46f07e2119460e8c350016313a363c1a9192d0fe66548ca70d8e0fe464c46c7880a31a424184a908f706a464a440588f61b1c2318c35080a119460f46c79896118c6178c27189230f45608c3a88c7101460d8c190842105e1fd8bfe880b0fec22f8c0487f7118c36386cf080a105c36283fa8d9f100c5e846c78d262f82362ca791742013c5cf46bd9aaa001c6ab46bb9b1e00146c846b99b3a0c0c6cf46b79c8a0f7472346b594fa3aac4da8ea88d6729f476a851f1da51aa677a83ef1ded11ae77e80091dfd119622f8c0908d61a4c20d8be488bf1194354840308bd1aa63498be288072f2c2018a7501122f320d4cc8b0352323234fc085010229ec4868a748d3305cc0fa81ee8d2f29e40fc80410a510a1668682851a1d1a4e5ed80a117b91a4661d8c3d0dc21b6c1bf41eb905624442df883e83cf2a044f789f110ea159a05aca7903ce02d40f5468f92221724414883e8d170b8417f82c48c932a0443186488d1321ac30586028d0f29f44b28b3b12cd19f64488a7a8cf7025c1ba46799502279c5a189ee8cef01a403682448cdb147c53e45078a0e2a02333c38d021e0e4a330c2e7089d193e02483148a3f27fc28f8a808c971b0c1bf464993f625044f846478d1229d21a7caaf04910c1e0d0816303ea074a125c26b02c6092a10bc21700e90b5618382d5069e2a32322c41508260dc2321c4a7095e2a2a320c3dd063d18fe427885906fd18f653d880b1212218c4fd86388c7729ec44b8b3b113118e64498a7a8c6f258453e463184da0dd2310c6dd0dbe2a3230ec993131e26344c8837f0dae1b64546461b9d1a2654747461991a2235c1bf460591fe2c844804601848a2aa412445ff8606127224cc49f15d61262229c459159a114a2feca7b13ce0ce453d836314fa27fc28e89ee8ae715042b945fb948e21dc33788f68bf31b8c3728a8c8bef182c34145f594f2165425f8575062a079c08680b506e9154e43b85528be71c643ae87b08be31d4c3a885ef90520dca2f6c8750bd90bae17585ed905223e22f5c65710ee23e22f0c7a10f362a322dcc4b90b71177e3ed87550f6917763e587b08bb7232c464837e8bb31ffc53e45d5959607b22e9c65114921ed22e7ccc519b509c668682711a1d16e617383208b6b101c25c84968b67226c53d45b1880e0bb625d849685d70bac176883e8b5f29e40f88acd0a5116b6261831a8b571bdc37945a994fe288429089848b4f3af41f58ebe8b4b385c1d18e188b470dfc402889a8a0b0ce428245a18672141a2cfcdf11c05167672883e91ca5164e76f85928b37101c280459995de14222cbc65d148e1ed22cac4bf063115c62b88ee88b2715c47734591931e2634546458f8ca61a122c6ca1d142a2a322c5c50b15b614022c4ca750f96194434245878f261e322c1c80f14f9160632786028aff1bec1bf457b897e0c6a2bcc51d0432141a263c51d0a0d060e26381828aef197452388fc8aeb29e425f85288ae7086428645719dc60fb4772456f897229fa2b6c75f0eba0dca2b4c52113cd159e3ad875906e5159653a87cb0ca21a0a2afc6570d0507c60f88a788abb1e3459987848ab729d43e5854a8ab3202c4fd896085e70bcc53d455790ee1d6c32b86028aab26cc53e455390ea0dca2a8c7551501153e1f6855e8a9b1414540454b94ea244432e86828a8b29e40be84bb084514de51287828a6b28044f4452d87420e741ba452b873e14d41c8452983d629e2293ca8113de2d1c4f54521929a253c1b9451b8d0e29d228cc91f12462a32287c8c10a1d145e485890515190bce17988970a1f23141bf44ff8d1629d2275c12102460dd2273c5410a01138e404899112c5137e28084db868a0d0c1b842f394f6224c1798896867f0d0419f837087cb0f94266c85b11f9132e7828f14884f109c6b744c9884e35b225ac4271ad512b62138d688957109c6b343f787ee3222254c3f7190d12961fb8c8489270fdc641448987ee32021fec3fd18f5120e1fe8c7889030ff463b447f87fa31d223ec3fd18e510062008c5c88f7100462d44798802316223bc40118ad11c62008c5488df002c626446b883a2fd2232c41d17e5) (ReplayFast.packedGroup 6 0x242431c489194ea03dc55580f0911f39b473f44ad9cc238f425648879c3638aa440cdf91c1921f66fc8e088fdb375c6f547e19b5e370a35ecdaf1b911ae635e86b88fab344c69347d39a2634b23e6c6b319f91b3e6748cfc8d7733a468144898912336a0d4c1a9196d12ae64e8cb688ff06a4658445d993a32c2214c4290d9e3762214c4290d763712214c42908ba11fc2558d78885310a46d8445d8f9a11743f08d3e8f9b1b143ea8d288d8b1ad43e98d148d6b1acc3e68cfe8d671acc3628cea8d67122435a8cdc891311f42448cc688fb06a423e8cb288330e2c009833f083106a623881a9193d1aa61ee892a8bd324cc2f445e7937a179a349ca2f10f918d651786348bc7293c46e456b949e178a154ca4d11b506161548184851315ac14443fb87f61fb220fc3fb1856107c3548c4288e30fec23886931859169e2d386b28fd3169c3f447e58fca1fa243fce8b1d3521ee7448e9a90e73a2c74c485d9d123a6242ace671cf121467338e76909338d4264482d9c2a389a413ce131c4d209670a8e249047384c71248219be2381240fcdf31c0520766e78de2903737446f148199ba23792407c4a51b75109e6998426900334d421347f79a16347a3facd091a3d1fce6858d208fe3338c67a400b8016334a3f7c00b19a11fb6615847087f71fb41fd8c008fdb2ff460b446b9dda11aa254ceeb08d5120e7768ef088f73bac77843f587ea32ea224c3f51971002e1fa800b197910162248ca087eb1fb423d84a909060fd42028c6a8fdb112465247eb8892328a235ceef08d515c677085708d673b4435947e99d9e1aca372cecd0dc91f9e76586e48b4f3a9c2d347e59d4a169a345cea30d151ade750868a8c0f3a7c30344c99c86132225ace410969167671f859d0d6e392a2cec59d1cad1b3e6e086bb885236b2252cd7f0949124e6be8492890335ec24046b99aee11fa214c4ab0d721aec6ba84291b091aee35d8d928d731ae46d044279a8a109a23bcd4308ed11866a084608d7b34f422e44ab8fc212ac35e8d3b0d9e352a35ec6bd1ab11f8669287d59a221f4e67d87cd99ce1b1666c86b599861226657847d8352326a238cc41083d06a635481a9091211f46318c3f08e106a60d48c8e8d5330a4349cbfd1825100e5c8840289972e3c201446b899611ac3548efa88d711ac78144cb89961a4c3548ef88d2711ac78045a78b4e3aec35a8eb08b4f169c762468b8d163ae435a8eae8d17169c76146078c0e3adc35a8eac8c0f169c76044c989921adc72744c98b3a396a25ac4b50d6e393225ac59d1cb112b625686b71c9112b62ce8e54894b129425684291b1912b635d8d9a894b1ae46d44493892612942148d8a894b1aec6cc44938d72369a240c481092610a46c444938d76365a240c6b91b4911fe23f84810852361a240c6bb1b2911fe35c8da2884f109c23f86cf1aa511fe35e8d6088ef132423b86cf1aa111de35e8d5e88c312d423086cf1a9d118635e8d5c88bb12b422e86cf1a99117635e8d5a8893112425283f518ce1202224c1a91925107e20f849308fe11dc632441f83523242201c4610d26100c22e841f08921b122e5c5cb007229d2206c40d14fe251c53e45d39d66130475a44df854e174a10bca810a7a137a04cc38b0132085a0aac3c3035605dc0aa46038716181c301460f8716183c3014075871601ec03a458b94fe14f42c5468980021a2a310c38b017a026403a461d948e16da1a7c38b0d11092e1358163069e092a2d5c3c30b5517de4c6898f0c4218722c0ca750caa17da2abc38b0b01139e1c58556868f2a041a384e6885b001421647bf950227f44a489e88f430e4c57483948f3f19bc3a6842a8f3701ac05383908f330e5c55983908d0b29d43428b0d09fd1e0647c8b1f12011dee0e78ac303a102ee1e880ba8a13142454045018a022a02285c50b1501113e2278a7e8ef3001c3f5435f86be29ea3b9c0010fed0fae1f589ca8edf258c53e4763930629fa3b0c98514fd1d761f68a3a8afb260453f43ef87de15f2079c0f314e91a0e3418a748eb31a1453a464d87a219323a0c89914f51cfe44a8a7a858b00041624633814229cc31943e987d224fa39ec3c302a90d761ae8a7a86c30d8453d436386c629ea1b3c36714f50fce1f483f286cb0d9453d471787ce1c5a39dc38b00e903b60768a7481ef03dc53a40ef81de29d2078c0f114e903d607a8a7480630e0401841ed83da29e2228c45114fd116622c8a7e88af115c53f445588aa29fa0cdc3e70335133e1f584ce83d307a453c406580060192379c3c30de50ad600382b48e5b259453e471592ce29f2389c96914f91c461f78a528e1f27bc540400980122982386c9e715011b8e4af8a7c8b0b27c4540451f93da2a02281c9e9150111e62818a8088db0e2c301446780121612231c46708da2a2a20bca7d1366147c31b43f588f20fd46228c3d1876118c1fa8c4507e230ec61e8c470d92309c6158c15082e2fe432f8bfa88c729d409443f58dc6118c61383f50e1e1b8c3868417182e2ff423086930806117420f86c508922e3c5508b908e1f1b8c53a8c11182a1c3420b43f5981e30541fa84168e1b2fe40608bfa8e1734e41498d368bb7385c2ed8e188e130e4c296839f0736080c1028a8a8e0f0bfc18083708cf32a0451187550cf11c0653f854714fe05f420046f194f2))) (q (q (ReplayFast.packedGroup 6 0x192e360864a8187090c0618246957704940938a8a82df05640b7873c828f051c1ba45699502288c2b44ab595022aec20a8ab50c892aee540851d0a12142c10d833e956b0cfc4654ab388e228f21aeca7b06ba2bb41af4ab194f60ce4556c51d06bd294e718885d096a1f9454d85711ce6295474285931d2a1adc3f34a1394f205cc0fa81ec93970f9c1bf4989912e23922e9ca7d0ba63a1c43f8a771311132e2658a52933b174c4e58a131bc237bc6ed899c880b132c6568a79193227fc2028cb5199128562658a149093174c4c447eb93962122256ca13139612b2303c5d30c0d16764e5859c8d8b132c3f546b993b21ae2240c9d90901100e26584030d8a34b2249c9d90925203e4ec880e8893132c2244aa9899610120d4c403099606a21fac4cb07e91f3626584030f991ad626584030d6910a620184cb13b210a46f5447f8806132c23f4aa18806132c3628d268913132c201848888fb132c201847c88e3132c201847087e3132c20183f08d67132c20186b31a051fc600587f08fcb174c3f245a78ba6169a3f4c5d30fd11a2e2e9868a8d6f174c35b485594262152428ca1310a112d64e584b48993272c71b84c8953b284c7314a9b9426399254cc6550cb20dca54bca75024600dc07b417b82f61cf2029c1cd00a6074a54ac3dd124a2a4e173838c95230f6c08c8117013601241b840f581ea2a7c079486990d221ac1b94a8f897605e42114a89897e06b424b4a2f921a28ba1d7cd0d0506343a1d3c3a7075e2a2a543ca810eaa289438646c9987a1b2461d4a8594f637dc2d2841e95071d542ef87db16521eba53bce951d2e186c73e8e8093433a3474789a1134e1462538c82b14df242447c40f194ea03c455480f494db068424e4a6b82fa07ba534cdbf1bc2299e6e38a659b5636ca531cddd1b561f82530c57114bf1f9c2c98a5494bb1e14595878287f71f6c3a983fa94b7265423a8a7e94b30f7418a4a578f96021c53a47ef85d21902005c4cb0fde002c4ff8caa801711240054a139cba103472f44cb98be05ac63044038806284c53a85cd0995272e71d8e391396247453a4a559de611aa529c40507e92946332862908d9293e53f82e7149b12e42274a4993c2277c2be49ab94f6185446b867c807f00fc01980308803100453f49a9935626a41bf4a43878a0f1c54545ad85ce16b251fc3dd124a0e5a4aec95d14f90b7e16f839d0f3128f661e8129187528ee53e8807108e0bdc3714a3994fa1bf451bc7ff0c6d19a6332866906e5279e48489e6946b0124519c035006123ce53e837f11e6201c17b884692ef29d436185c512ee28c6585875892ef25dc53a4a2f8c2e18e22abc6290aad26d64da8a7c85e32104178883e8d9b0b8c1624091812201da365c6cd0d962a32513c44f08ae0b7c0648374933b37b47008e0f1339287e51189c2938f271c423478f8c5e1e3a50ec32706e91fe63fc8772942f34343d18d0e883f37ec7058e1c87f718a43c143f187f60fc420f4a15995a112453c89ff1999284e2658039080528466d98dc68f3703cc077879b00a20dd2506ce8d13563a3a501c0f300a203ba4ffccbf03fa33024fcce17076638624fac0a10f0526be05089ae93e3339467649ef85d20e5a4f6cddf1bdd27ae68687a51a1d186670b86191c310b063c482c10f050ace2d982b30c71279e406825893c7024c05d49d99ae2160c6b949cb9c720f2471d49c981c20dc24cec82d112a21247188851096a26724e0c7911381271e5848844938b1bf44c986e293871e4c4ad49c18f2e2a324dece0f1c4101de03b873a9377388471849b7897212824d7c17f0f05267642e8e651312266e739898b9d0a3a521dec3bd06e926263f286b70ae21f9c23d85930951261e3ca837e930b33b468049838c2a22724c0c7950c4e1e222ddca750b8a21044b1825b1616191a1ffc60908d90b3631b82cd0e250b462dd83fe85870b44161878a8b47202c12cc83f04b2211a179ca7b05e6143c30a85a292ef1714361864692db147423c496994f6202c507863892cf17244d9883e8c5718ac236496594f61854481496384b609643ac425794fa234c479425584aa095c21149618f8624e43dd495f853a07ba4aec6fd13561b8a4adc7030f150cce1998a8c92b3068417649579502150420e4953950215042bc49478f5e2ca43da493f8b7e0ffa49ec2930f6924ee0d283708e6b1cd4397868692731c6c38c8372926f18943ce8784856f0adc15c8778926b17041ff493382b624ae0bc873c9237056c0ce873c923329ec3068a0f120524563358a750f8a1b0430889110a35242e53e8a0f10161dba482c7190b55240e53d880b112524063358a75121a184c36087cb0a35161e381858691e729f43898715100e1bf41bf48f1920e243c2c848e7928625141b948e58ffe1dca471c6250f2a237e3c68b270f11237614a8a8a91b707fc101852c91a726444c9837e919b10342038a7d13fa140a045c08b011b023453a45d594f2175429442a3944629fa14ec29d05462a2a465ca810a3a087428345798af22a02464c221043e0dc2461c7d90f7a1ed245fc1f503f214b245ec411081e0dc20e5c1cb15a20732455c1d5115307d40fc837488a7114c53f48a78526177a44dc66308d90f261e4891914f522660438a7a912f25244a58372912b388471185a51c1637d46fd489394f6) (ReplayFast.packedGroup 6 0x18f20afc15f0116292c26b84f309ca13e427b875514fa29d44888a750cba06940ad873d07862cbc53a815b1572069439e817f166e0f0c3e287c10fa21f3c1218089054611945a88a7f10de154c1a685f706b627521a6ca750b7e196432342a38cba069439e817f07861ebc53c815505461e2c4f9834d0aa624ac11888fa965f1ec459d84650aa6218c53f823104521a0c3ac8089055e0d84469858312c621124eac9d514912ae632e81a50786274c4fb89fd122215dc59d87c10fa2090c0448b2f1246247c2c88ab914fd24ae1ee815512561e0c53f80a1131a14641c94b518cba15dc1e1846506d629fc2c8891f165d2cee32e88f9060615dc1ee81a50f6a29e41538b3b0bea013259dc65d0aee23e41ee8b3a969f29fc25d844e968729fc25d845688e711cc4ca8a7e966f056c59b415f89e613e40af815b166f29f40d28941157229fa58fc6710cde0dca58cc1a51573119439e411382262ae408a492b835624aa58bc91312120d8a40bc671162d057e27b84e501160f0c0af86650ce219bc1b984f309ae203440b8b190ade20542328a7e963313dc26b808b0786057c33286710cde0dcc40688290ee52b1651289f2902f275441487728adf275440b88150add27561748798901b19c41e1866f06e6197453a85830ffa2aaa0afc15f14ea2c7c04584d709e6139427c84f71632057c53a83c3163e154c0458a4b09ae13cc27284f909ee056c59b81a50e7a27544e68ac514fa06941e189fd0dde1b5c58083dd060620341498243011211b4050862d07252cde3aa81a50e7a27cc1518a78963306940ad873d16321cf43aa817f0786154c2328a7f0ec20ba43cc881506e618b4236834f01120d82597c391014211b436b439187262b941c8480d87ba05fc2cb82a708ca29e402d8761097e0dd409d87ee82bf2cbc59b880d0b06057a406cb37165e0f0c58f85531496135c27984f9034a1cf4406874f13e60a8c53c4b3b8606016a0afc15f0edd20365818087011229ec4068892966f2cbc58f808b1496135c27984f909ee056c55583c30aa624240d2873d0bda15b44f982a314f12aae53d836715560d82597c08b09ae13e427b8b2f13f629f2597ca7b165e2aac58189fd14f92cbe53d808706c52cb60268a7893df20544f74b1f81160f0c52584d709ee065c58f89d3165a2c7c4e98a4b14e12cb653d882b0dae23e453a8913010e0d8a2eec9390bb92c7e0458a4b09ca13e427b84f30eaa2c7a58bc1af032e2c5a58fc1a502b61cf40bf8b1f10de277c593876105d21e62595c7db0f052c9e0bc8a78963f1cf44f982a314f1165602685949623244c47c4af9962229f2577c09f0725022e577808b14962c9c57c8aef011629ec43183c31496135c27c8a7106e62c7a593ca7b10c629d41e186d70c1618f453e4aff94f22bfc02dca79008a12fc18c805b0ae92c7e53d8863163e2c0c53e808913f6240a58fca7b10c62c7a591ca7d13f62504588408d8f8a185c34140898112023258fc91914f92c6e4d4800306e92c661518a78962f1f0c49c87b096271d3c50089f295e72bcc53c4b118ede2c8c3894b0d8eaa288c4f94b0b80060eb41ba4b0982da29e257cc82915de022c53d88631496242447c4aef811629ec43186710cde2bbc2908a4b14fa27ec3aa8a2313e52bbe27984e5149e29fc0bc8a78959f05e4227408b811612fc53c428d902a1dca126c4b301f9057653c8041053e07c209eca75027a0a34076408b849a022c52585610ac6135c27984e509f22be424a815c92d7252457e4817902a205a3afca7903da2a8c0f7415d95f20c0c585815d0e9e1f14562852d161105763af83bb0e9e0f0c0ae8a75006e1d3c1e180ab159e074453f8aef0cca19c433783730a4229f44fe86ff0ffe26244d9896b13e52bbe3a78b05128d057639e815d02be1994338866f14fa0dcc4fe889713e61ffc4c4876f05d225bc227475f95de14b43af873c96172c0c0ad8a750e7a091412180b7052614b43aa8b0892d725bc4b54b098b2e2c1615386969607056c14882429603197448888f895ff01342fa4afd9052239240bc817089d1f2638e849c8777083410880fc82bb05743da87c507761f2257cc1a509392bd606184ea849b022c2b0856309ae13cc27c848d090e09320aec2a703dd05460a8815d1515295e1538755128d28de53e8373112e28da3afc16d14f109363af84a702b603f4145824d01a61a5a3afcaef0e7a14b40b68a78854705e415143bb806e29d2045c3c3149615842b184d709e613e4045848d090e129c3af8af514ae29e41dd8afd010e056c1498a7503aa1f14015824915f214a257ecaef0e7a05b42964af981a603f257bc12505692bd657a8ac50b2e0a9c34b852c95eb021c53a43bb83ee22a41dd83b50c852bce0208ae38542108a56ac31b063e2a92045c4f309f22bcc525808b14ae069456a408b87861d7c045808714ea152c32e85c90b9a1ec453c81a315c52bce562852c8ab729d42e4855a95df055c2964ae7928228844f94ad585262b52571c1f90ef52b8632e812314e92b560ad80528ebf1d7c4f2808714ea197436b47c98f861f240e74acf82f229e2566c09f02292b262cb82a70a512b1e0ac816d0e792b160d281570e7a05b453c4ac1822e01ac08946658ce2154a17ac84704b20bd41bf462b8cca18aa55fca230e192af609080950231)) (q (ReplayFast.packedGroup 6 0x23f41ee84cb19c233c43fb881f0702158c2b08d23084e3a746d58829101e0ce46fa867f0102091c5bb8283050209e467c8b8316ea341440e8b651a36167c2778d2f1c0e11dc41184930fd636dc4288dcb170e27b46ff482f85ce29fa40fc67702b6136a33fca4b0d3e13d4269867703862b0c0518b63014a32640b58cd509ee3b242708a7b1b56207a0cfc0bf033e28ca265cc9909962aa46668ccf13fe32ac65a44ef81021a9c41788fd11f220ac4148b750cfe18ec45088a30f1213bc53c482f8686136c2b7803501ed207e6fa8a7d1016348c35388f91d3a20a441588fd07ba36fc7348aa917f627e45b883af07a21c2c67287f11bd238a453a8c0f08e228542558ce119e21fdc213880f105e33e45ba8b7716ca02243e7863b11260bec502881f16be0f7453e8925124e1f6c528838f151a1ebc5b382e7135a0afc5bd481f984e11f45c08ccb19be33b468386c70d7634bc68b84771a56124c2308db70902372c53488191bde207c6ff88250fd621444528b86905f1c2c67287f117f628546708cf10fee109c4078a751d3a20ac1ee8dbf1cd229f43538de91a0a346c6978477092636dc6e588190b3e294c613892516d61a741c78def05ce377c53f8dd31baa20c4417863f0c8e264c3058b7c94a71a9c6f4870b19ca303c2388a1519c233c46828d1b1a5e11dc2498db70fe21fdc213880f1b7e372c40c859f155212ac53a8a7d10163a7441583dd1cd23b6c23e8b8119961b3c66f87d519da1ae468087e11a2e34ac23084811b6629a46e38def1bba37fc6f688251bf61fac70888511c422db471887ed096a374c6ea8831153620bc42b863f10b2283452f8a531cfa234c34386e311ce28245028b850b012e1e1c78a5305ce186c53f4b858f8214625c1c88716d22a2a5c0c47d0912173c4ff8caa8d3f13d42698677158602940ad89130d3e2e04486833914f52e0653a80ed006a0cfc4848a7a96db39a45b6404f809e29e25b6cdfd1c2238847188b6c96d7385c1ee89251c0e0e3c19c882305ce37d43f58a7f1bfe214430d8a52823b0464552811c96c701a40368246859f160c1674a9d9c3a167654e8e2d0b3913be47e804d07c1070e52584f50cee13bc5b584d31586070c052824700da2dfc3538a4b0cea244c47c88fd07ba2d8a5bfc7cb16dd2dae0408b6b14e92df6473868696f729fc2c8868696db12d454d8e7314ee2a742ce8b6d1c5913be33b84ef149629e435384bf067229ec5bc81c50f912de648486d28147028c054824696c720ac4148b62814b01c4052824696d71f2c5b54b6396ea251c1538b6294a7385c76d8e07071e383c1738e211cf6294a5b0cb6107c12dde01080190c62025c05d4b758ea61d441b94b738042007c00c863113c52dc661e8c3b025d297e53e8e69141a39cc52f4a7794fa39a47378e8710fe1f942b88a550b261f9c53b86b696df1ecc59887b0937726ec25a4b6d9c3a220419c8df496d3374c1978dd48ff7239c3fd8772910f37541958dd2895b221c2564b2d87b6013408d467789a613d433b8b6900e6090c1488b2c8cef292c33b86a70ddd2da63008b2d8cba29d2353c867067229ea25bca8b096e07ec294467789ea134c525867710ce2da233bc6a7010201cc124829300e219dc1ee8b6d14e91a9e27a84d314960ce41218291048a02941498a7507ba19dc53d890d11f22dbc121829114ea19dc305875308da2cb41ee8243048a24f405282a70d4e04525b7cb6516621d443d9823110520dca418c8311ba92db65b28b6d0ea22d9a5b6c75316c9297e42e8e850fca3a542b886b714bd2dae3d98b310f612da619c8a7a96cf2c042f7c82b0bdd2d963da82a716c71f6c53c804d02292d860268a788a132a0423c8af10a112d7e3eb87c10f691b6e09486db14e92d7632b86090e8e2cba07ac0f514e92d6e0a1837496b3090c039824896af33e436f8b559a02345a574ca7f097611545748b42956729d46088ab296a71adc4cdca9b13351a6634c8a78945f28045174b5194fa27f438949e389d6278a318c26b0c612cee28e850c88af113c08884568eb729f437d86368a6f18b43ad8536966f21b44388372965f21c4316846c8f4f119423746d99a1a343c36c87a71519118e092812708c613aa58cc66b16311b1e68e86c719f23402593c90910c629c42f68372963321bc49286ee95cb0c6c572831894df218c5374b09942e27ac1bf4a4994ea24442e487589133243447c448d891a121c294421180aa0164076420d841a0844545480d81361cea2b7c0bd017e0dc2279ce211d2a38c474284b5034b2a6c739415f85ce1e62045c15b14fa15bc0af808b1496135c27984e509f213dc406886315561d540d2873d12560f0c2a98b2702fe0694415886f13be23ec1ee8393072e0ba40858a4909822262582c2db072d2ae625f842293df1f1c4d8871093ab02841c8489982fe028404f8b090f062c141ba480d8ade203427b84e509ae022c0af875509f227544fe89fb11322c0a4eaca4b0dde0f744f98b0d14fe28941738396901b139427984f913aa203453e49d5815629f44a08a4e901b250458c8a7e8adf13dc26b808b0ade24ac0af456f8cde0f0c3388373105213dc27284f309ae022c40686650c0a15bc4a48a7c8adf0f743b9856f13de119453f492b9212226458b47d18bda23e4415856c869b160c55542a3810e) (ReplayFast.packedGroup 6 0x2fcc550448997d22fcc24443f197d20fc22e7cbf30b9d1ace5f98be90d651fc65f987f080172fcc0058ce319ed15c658385708b272c1c2c94c15973e37b2609cbf319c130365f98cde98172e7c6f74c09922e25a2603c03b00612b76540850b15ba11e24c3c793130d3016049811488532fcc5cf8be91b7e10a2530cb070fd22982601c27119f1300623983d113512ffe540841d0436136a5fecd1919ca1b3a5a7c547169d14ce299854316c51f4e3e9846094bf2a044fe8a5e97f7147c5a58ba280b3029c02c8b5a97f30f642334bf790162f6a5b5ca8110c62daa583cb0714fe3b6c5168edc960f3b6c2a48edc8d8f341c36348db854e1ed2100c8db040203f227fc51b160e13fa5fac28304ff09fc1ba4bf399aa1d5c66b4bf19ba6213c6ea4a6d897e29b25f7c1a51d092fb62968360927729f44c88712834f069c49d489d921a22723eac7d50d712ade1ca8ab7072d24fe181893e88fb2fa46138a3d08f92fae4da849a95670dcc59b877288e32fa42388ab297d32fe40608bfa8b4315042d04be792120fe43c04be5944e372a5f1ca7b122e185c33e4be18a820ce428e854d15f615e25efc09d07191cfe3a5874d06e51b2653d867d16821cfa238c47107e21b246134bdd8b7e20ac488884497b729ec48485b297b329fc45e82e7159d2f5e0b5863693970eb446889ca97ab00e442244e78142139a5e9ca7502462f125e8c3a1012a1e825e7c4611a2e34aa19bc33706e12f3619c8b8695db0e34576838e97432a142ce4b878a5a0b7c1c9809506e911de4868476945f28bc53d44778c2e2272230cba108c1109e5d087f31a0e109c68d880f1a5e207423b859f144e208c6e584e11bbe21746f78b8710911ae65d086b897972e8423b4801974220025e4cba1084d10a65d084289397272c1ba45118a2214545b14bc794fe0b9c2c580b9089d0fbe28a83ee978b29d401b889097870cf44338a7a958b0f7451f806f16b517c6203849c88b720ac2f8426390de2b1212fc26304be108a033c17d08b5017e02f806707192f0605b837480df0e5c037838c977f14f42a4870e968f23ec5a388fe977b29d448b85c90d0514d654088630a692eee5408a4710de1c325dcc21d068a026c03a4a559bf6384441684e110ba1f942b88a550b261f9c35b8e951d0a06943858e21112a2ede36e8e0693e3346c36386df13e12d2602683f688e711cc52d8374911322245a48bb4963739a4737488b94b62c6a444c88b11121b8a5dac88b111218da3b1ca7f0afa2d243b14bb39ba6375407d8a1c936f26dc56985b4976300141bf4b1b88e62c6a5d7c67114e1293653f8a4d097202e422c4bad963e1bba5b9c08116e529365268a7e961b291c5864b4f94fe05f45a74b19948e2c625d5c09302392a9618f8aa506352ea66e9863f1ba92e9e2618ba5809a0c52379c7050de52e8e5408b350e192e8669c82931a6d0fd61fa8cad19692e7e6f48de7067a219c53d4b9d8cb224fa215c65708552e6e3718b490c6d2e6633689fb06c52e5e16d839702860c7206ac24301aa09125cac51f051e225a56cc0870522090c56c8240972700e414881d4972324244898b17027e0d7a4b6ca81067e25b24dbc407136d2e3e0d380be971b15bc20c4b8b94fa1dbc59c8714971329e40d0842296c707ec0fb8a8a8c63182c23640a586ea18c404280a501462d8c05d4b879bfe3a547078e851c421c2c0d24b85993212ac6648ccb13fe32ac22e489987f222623fec7fd07f21dca5c1c33901fa0e523ddc6510f752df670e8e1f0dba381c43e4b7b810e090a59ac33d10c629ea599c5f70d092b7e2e6883e93b31ffc4b346c194ea184c3608646840b218c4ec4201840208142964aaf9a1a09fc6874a9b94f60d945578366940f14941f749d993f616123fbca070eb91fce3fb87f31a1a343c6828adf19f125ce53e89fd0c6d257e19e86ee855f1d64157868286670d4c19947b394961eca2c2ca810a062ccc2c249379ba6215c6ea424d897a093242ac96f0b22234c4b9893690a329e41cf839b117e257a3f5c7eb10a91326264885489031324428446188c21202224c44919990fd61fa8cce90ab2a6c42a44a5953639d2249c49313b212946de4a35892636e2513c4931b6d12d671984b48beb289c53f405b80b617d234fc1db0d3d1b3600a86cc8ff720443fd47d1966a1f424f1c02113c526260d989889467218c5194a15922e285205fc0bf14692a3e0d58a8e92671d34306889a833b067449949e9950227ec4a089e889c7138c53e4419801a10620cfc047033d18ae438862a92d721d44b54b778e961bd438c86f2939f292c33689cf0a0d110e044844289571b142554b6d921a194c47e465f8e8e197a5b5ca010a3d2c4e512851e95471024205837094bf1d3c2814a539502191423c4a33948e2c4a50ac617106127b62e288449063202c507889c903f101c53f470b9c6212d234fc69f14f91b3645e86cc8d3f234c37e876e8cff1be4379467794fe264440987608ce71d24562465f8c1a2cba266c90d09990306060865f14e913be405896682330464551811a899719dc56184ca89c31fac42844cb89ea19dc0ad84d3014a070c32e867314ea020407b803509b5070e4fc8677075e1c2c27a8cd519ca1fc43538de909c238a427b8ec909a6292c0e1815b158602945b180a314fa39a46df869f11f2)))) (q (q (ReplayFast.packedGroup 6 0x12fc53c402980521baa50bca170d2131ae51a8dca962b00dc3bd462198d62ea21f7c2210c410a6614c83ee9307136c40648c5918a260a05fc0bf14e60dc23c6cb150f19329e4738afd06e532462408c9098e3184c6384ca593f6302a2fccc3d0bf230ea651c9b503d515ce28e83390ae53286583824298eb138463a4c9f9b6a36ac3a04c9d982631da64dc37311ce1be431b4c978cda27ec2844bfd817a2ff264ac743130e1dd2254c9fb161911ee23d84a89927138444a8c74992312d46394bdf8a822f7a263c339098d323e52389fb04c52ffe29e8bff042d32365ab8c32991729d448b85bf011904ce61e8c3b0d2204cc0028c18933739a44cd4c8987e21172643cddf1825091e28e8087048d321641880a107460e42447ce711d023a5c35b85a7090611ac61f86071d2639a44474c839b561d02612ca730d11307e19c80fd0725302e4a08b0c97fb026c08d4b0f99ca33b435d8bfc945338447104009945200223a0c6bd182a36fc3f045939d22164a35ccce50d6a1f5460186b88cab24245ed8b0f0e8118c632a863097b33a344458e8e971b129453b49338026003c5ec4801802600545c647fd9052075c3fe47fb832e24ca0d7c1af03661fea249c80109252f265e48492901f200440745719792203a241c571090511ee2b8847a9043302c4104c1d98163802609cc0b1bfd11262248c1287eb0fd46094bcb9a622f2a606cccb181915262a48a2d14fd2b164928ac4927f196c49f4805900a29ea604cc25150114162828a808b87170c53a4b9f973e29d25a7cb4f14fd2fee5fd8a8097c32f8454045a18b422a02444c88914f91a7e0f1869e840b081454049e3803e278a4c4c1af13111d1e43287469773251460f4a8f981229ea27fc4ff14e9236e06088da94e702f45dc4905951e29e2468c751128a1c14482443f809e10fa21ec04f0879175e0278a730bad10ee027843a82f723440bd4065806e048c0fc804100c92aee55d8c1d151532063828aa09657087403d8242954318bc595478f94561c143c743e98bee0fa42c842c585b20b1208bc4eb022d026603f809880f3023c03c46b995421ae263fc085017531f63e787c10b21265e4cb8e8e980b04bc6024c2d9d2a3b246164c7b9a4630ca4ddcd170fa5118670889ba8807100c230408d811a29d23a2c7050e8a1e1a63cc22d06e531de4118e0f09c2388463ac70b18e739ec53f8a7d1cd2186c611498b90ba262a287c50f142931c64628740916b173c35d4477941e11da3b1c8b9116a1d8a5e9cbd30a592a7e0e98a9f03a110162028c0c970b2e146064c159bba3052637c6510fb631622e9c6df1a2d107e7108dc70e16376c264841f0ba51b9661e81331875164e2d386070ae21b94241859308d5312e1ed8c4691a305ac38a4805900a23445ed49338362312a09bc629126504d661d8135026d31b647189c306fd31ae1f38bb298d301f44064c6783aa05ac31b48118d22204220fcc15083e16722dbc7db0b6d31962528e848883013c2204c1f8e8a307a128c2510d05318e297854c98a7326453c8cad13fe314a5fecbfd04e2345a630c4f909ae090a40dcbc9101e206a1d4ce171c320ea41d88a8a98bf00dc0ea4c5d9a5e2f2a62dce8d08e63a3a62cc7430f8a1ed262bc4a514ed31566648c0c988f0d1462345058a3a14125efc34517bd1d1e30687468d9b136c36683708c47376c60a4437854210da301c6230c0510c621888d298a711742e74c51843608741b84c4f80da02a41c84c4d87ba18124b4c039107d1dc653e880b121225a45078771176a2f6a625c657113129466fd8e0a8e8f1d1c5284c499c2e386460383b107520832623c09b07191c5e3a985568e071c0c4c986fd0f261c5a122c2451586091a622c5cf19dd310e2e786ce988314b433d49379ba6375449b88531519272e70b8e1913f2272a61fc6e50b25272e46b89ca9873376c60a8dfa864f374c1938dd4925324a460a4b0980b20e3a4cecc19000a2c2240dce071a0a27c46978bcb144e340468b881b1b9634ac6ef8461181636cc4108dc713392ff66778bfc986f00143484c2f834a3b246174c3588c233bc6958bfd99f22d5c6808bfc8cf70e5c1c982db0cf530ce695846080f301e439d4147872e01bc0a34c3185c20e32617ce851d2a30b635b8a60826f04dc5454c2b83f201543bd4c29972e0dd2612c52f0a26141a611c85d034a262e4c58848984317144204c019d1a30047474c1f8e0a19fa08cc0950231307614f81168d131a241b84c1b813e044a43ec68510f920466d584288d0b1f843f645c38b861b0c34247f990221fe233ec80b0cf918c63a98630859329f41bf88d305921a1a128c2510a3518c631686309813185c6044c0793f20dd4585ce17075a3862531c21b180d24a66df8db51b8e298a004c929001124ee70b8e1913f22c2c30c45578c16155a404ca7d101224ea60ccd0d17ea343a603c15b0e7916ae38285aa97e700cc6034be99c2e0ea470c4b9f8cb616fc3414b1b812a22a2344c4db0d111f9e3f38592960f0a4c3d84a55960e29522e9cb07094a174c58d4b8197e62fa45c04427973e2c1c2134a77960e29da60bcb070ba526765cf8b071339212658388488fdb2e7c3f6440397d22fcc2014821973e20822cfcb9f0b3d06a65f481a88f9b2fa45f987cc8d6b2fa45f986b488ff2fa423f4aa197d2) (q (ReplayFast.packedGroup 6 0x1ec1fd803f10ce107429e8a7f0b0629f446882c087f7105c153866b1496032c22d8946858326cc3f741e18a722a2a06aca7f0a7a293a03dc417054e19ac01f8583121207842068407082a29fc53e89b300f60c0c5bc83010dc61c1c302883f13ce2904522838b1242170426d872911a2329c42a87330e5901ee0f08a7d1366101c53f840d1212105c153866b0b0612fc1608a41148a23441fd8a7d1366101c53f841515f61034484803f0b0612fc477807b107e279c42385390b820354025864509b62ad410e860e87f723fc66a845b0c52180c026843115ca1cb437d863f107a1cd439387b886f30df41bc8314858319ac20b82a70836251a0f0c66b007e12fc53e89b303c20c0c5bc86e314960d620f0c417054e12fc4c6849703c219ac25f84970e3a2d545228a4103562a2453e89b3121200fc2c18bff09b629fc4ab841d11a228b416084bf11de29641ac80df19c50b0647f8cd508b62b94314860311360fec3dc82c1086218fc41e85c70e5e1cd41bf888912f610b24c6c2a70e6319ac52589a8882f160c20b8731080e29fc46eca7d136623443f7cb4110ca0fe42f784208e63105c5a088610cd600fc2c1873106060c0453e89b3107e17041fc83c30fb62dd44688a7f17fe292c4a347318b0600fc20b86408aab0f7425f85548c8329f45a088671366190452588f5083a20fc29e85c114fe23441fc464190ca218449c866b0c8229f44d98b41097e0f74475883f0b822f9c46885548c83032c4158b750b6d155653f86410865105e335803f0b0615542068407082a29fc53e841706062de418086e30e0e26cc5208a450716242441f89e7108e18142e082fd09b61ca43ed88d1194e215439986868e5315045f0860f939e1d6c17a44319366234c21885c70d7e093c41e4431931a263c2184417958212fc2aa8afb17f229f42038a7f081a19ac2c1890913661f6c468807b0c0a335422d838b026e18a4301860f0c8a01340d68ae50936105c394821911be0b2c31f883d0b8e234c39a872d0e4e1ee2394c291038a090a20bc4170e521cc43dc407b880e29fc53e88d10fb626cc4848a451482103401f8583097e23bc41f89e7108e170406a804b0c8a087403d40d594fa23444d9866b14b22b94174884f15fa329c5ba860311a60dfc37d872c80f7248449283dd14fa26cc2038a7f082a2bec20684bf0c8a136c1c5807b1812329c17487ef06560cbc5ef885515f21cb43368a0f02d62cac06a88dc97f314e45fc4ac18cd61f6c4d4c41b128d1556335803f097e2b041818b7914961b8c2aa83588dc7086c10e870686b3279c484858306b214243368a7d17b6240c15982f50df61b8c44489a90b15338e10e8cd699c3283c64d435986b20d2423c4cdf8a7e019a66cc7c30e7e1ec2560cac1158b12fc38e849714962ca433587db08361ed2560c4bf1582068424b464194fe012c022853d05ce24cc5e3864109b62b1266ac9090bde23fa5aac41b0b6d2b06525841b0b6d24066768b5518651806563837488371d443358a7108b62f9a13fc02319a900fe431803f080e29fc6528a7c807f291c01f8b290e32180420d8cd9120212fc026803f0e3a1c6420d80c10cde125c3e489b5163e00042c189090bde20fc2e5803104fd180653a890d0cba2c9c2e48580822f0c8408b441b948e218c480803f0e321c7402684bf16f2295c24b84d709f2291c4318b7907b62c9c089831500b6028403680df15821e7c30080ad0add00fe20d803f19b3197453a84bf14e61c1c5d58863194a29f25d5ca7f0a7a24ca01fc41b0cba29d453983db007e013425f831501be335a190c10b02760c8255ec1211755106e01f8a4710c62de425f81a1092d00fe66c87550cde19c45238abd054e1edc14987c3007e323c53e427f94e60dc40458121012a2cb201fc65d14ea13e426b84e509ee29cc13f808b0e0e00fa13fcc4f0102048404a80a3017500fe32e8a7514e60f6c55e82a1054e13e426b804d011600fc2198a7e807f1d543378671097e148451183150216197453a867101820ba406f87fd06e22c7c0d687050de600fc3c5827f08352af632e8a750182240455e4cdd821604ec18b4c8f8eaa225c6474abd87b629cc55e808b0e0e0f6c02684bf19a1336e085813b154933664808a4714ae1d543d887cb14ea218c5bc804d097e0f6c5398113012a022c668ccd10629306e1ed8c1a99af12fc5448cd3092d335609f867a932f265c7464901948e19ac54145c394ea19743e589010b86234a669c1ab06e1334606f8371035a016a667c1ff04060dd2666c51f169a140a58ec7b1163a1eda665c7c5199319743d84c819502250433c4bf59a2e2f2a5d8c7a317622fd2631c3f108e2309c6378c108a27144c631405980b21e8213bca2b1901066e13b819a859729f44c982cb0d0d322e0ed86fd19291b0e53a85c50d861d6232cca750cb2322a5cfca75122e2e7a36cc6d9179d324e2e2875896d72a045238b6a88fb29d4608847c97c739a47038e0f105a324a59fcb3f17c5331e6ef8820998b1f5436f86b899871ae43e686df0fa932f64da8cbb901620fa5cfcb9f07f132e60028986996f2ecc1e88ba88b0b225c2c2448381361e82235c48308d532ce2908b0c996321746fd88491c2213ca657c7570e9e140209ac13518790bd615982f50b6532ae70e84b4995326b44c687128dd7) (ReplayFast.packedGroup 6 0x32922e5c59f104516061ee80ca8583004c00b82c0884331444b64321854a119a164c7db0cc503761ed80dd14ea245c53e89b310161724026843314fe20f42ca8859109e1f2c2c08601059229d448b87cb0b92160453e89b3101610842ad88e70c26220c19042c996ce156c38c86f7128a184c16487388583105466b40dd94fa180425f80dd009a0f6c6408a7f05ce0c5206eca7d1366172c484880b0842180425f80dd15f619043ed873081bb01341ed8a730cbe0b0417082e7019229fc46887ef082e329c3a98947054e037232fc04d07b60c520f9c1a1115207ca301cb8f06e1172e3978a7d136624244058421097e0134394840d080e104c20a8a7f0ade197c2b283db14e61bec1608645019200c457285cb107a18fc468845b082e180c653472f9502218c3008a7d1366242440584210c9229fc1ed804d08651ca602684bf07b629cc18a82e119ad190653e880b10c6190238ac85b01c919265408a7d101619244f48b23128225bc3fe856c8cc71d4c4a34601948e2a043008a7d082a198c181870709de29d4539466394fa26cc33188e911ea291c540860114fa101c53f88d1082a104c2068b21097e202c22d85ef0aca0e2c301864501920134572863f107a172c2e4803114ea15ba331ca471502180433188e1009a1bee53e8415082613bc65d8a750b9629cc2b78645019200c2331c66312121812331ca47150218042038a7f0cbf29f440588dc8c0329f45238a81149612fc484880b1366198c18183010dc6142464b851d0c0223443f7865f0b66240c37d88888cc7292c25f81a1092d18063008a808cbf1fbc17a460194fe2eac5ff432790b6249466a40fb8c46327c19380fb18321f522bfc2a10de1144e18189090c0913be48b84ee864329f44698715101215fa01fc03f15020c841818a4710c629bc338866f0b0a29f2265ca810e9e291c29a40678a8e0b9c03343218a2600fc54084bf0eaa0c84594871b0e3221a43318569071619bc37783dd0c02013452b87290996044c08a865e8cc712fc53f82e7009a0f6c18a465f825e2922300c6631505161654089fb0b090c8601f8a810eaa144c300804d07b6197c33c894f129a2c7c52b84cb02260c8453a44cb87b6013425f809b012a1ca2190c7cb0995045e1ed804d064213ac08b8b2d054e27d232fc4bf07b6013453f82e706291806289803f15021d542db45c18f961eea2deca7d13661bdc4a585588a2700fc5238a8089f72a043aa8b1289b329fc0be8b4289972a643d8442d87ba15da0ffc1ff15151086415842086f711d465b40c5818a09021acc08b0e0d037606e805a86930a842a2432b8cde197a072c9250cd61bba06ec095022503260d68cd2817302e4064875e81b305fc211407b850209f41ba403f809a00fc2c184bf14fa0cac4338349068a2bc41ed807b06060c0437187070c8a0f0c0d58933136624241ac8847107e292c2e086d319ba19bc20b88e705d21dc418b84cb0662180203dc72f07b629f40268583097e26cc484831505ce29fc39a84bf00f601341958a7d13660f6c18a837b06420d141a4886701ca16f4206841509f6136432287710ade06b40188b2d01ba036457a426782e2099a1fdc21b03390cae53e807b009a00fc2c184bf07f6158c5258afb0ac21e1418186e313662424423842d14ea0f6c539870707861fbc47c80c10a260cac18b82e905ce105c53f47858e5e0fea197c9ff18a90cae026832f06562aea39bca7f0a7a2f1a397c3db14fa01342c184bf1366242418a82e714fe1cbc39aca750ab607ac2e486130c162b9441e88e70aca18fa397c4bf00f601341ed831505ce29fc1608a4b14e624244d9858311a21fbc20b88f908b6251c153872e8e6701341508c1a8e5f044c04a872999a206ac02d43f3824e0fca393ce9d0d6d183e42b8a8c8b8f05cc0f943fb94fa160c2e3841507f61c1c484842d14e629d21fdc5c7080e29fc2068a7d0b0626cc2b2860f0b06171c206840714fe29f44d98565082a03fc02684bf0ade242446e83db14e60b041b88afd070206b401888d116ea172c58f83730c060fec41e460f94ea1f2c48b85c9107a160432e841b055e258c37b842f06fd171e53e85830b8e183c484842c8c1f171c01f841d14fa14f453f88d107b612fc0268583122e0c5406f841b0716335a2e3c03f083a29f42c184bf0b8e0c0c37189b30a7a0d6453f88d10fdd171e53a804d07b629cc2de45c38f0a2cc43c345bd897e335c06f83148863087403a4081810203da20bc6710cde329a03dc58300f629d453e890d085a105c43385bd08621c5c468841a8b7b01ec20b858314ea29f4486842d10ce039438b834519ae101c53f88d10835159653e86fb13261cb220bca7d00f629d42c1890d085a105c218865115f61f2c3ed88d10f661c6c1fc8ac48863292c57d86510f9615545b6886110ca1f6c49c87b2885b0c0c4b3441780f600fc2168a7f086210342c18a7514fa243446885c315f2105c38b841a886312fc0d08496885b101c29e841c882f29d448683f91106105a20dc5ef12cd105e2de856487f718fc572431b821604ec18d42c185d20c5203dc58300f60b0420388dd14fd0b0603d8867007e160c1fd841d0a7a29f453f88d105810fee1fd807b11da105c430886512720a9c33585830f66251c3a887370fdd0fee2c183fb00f6101c46e8a7e87f7))) (q (q (ReplayFast.packedGroup 6 0x6842c1806f006e07e453e81cf13fa09fa3e9c82f0719157625f81a10765118e4848a7b1222244c25f81a1162e08042968037008a08440e7848b0631051e25f80eb04ea13dc27285610ac62bec399814701d612fc13a84f709f22bec00f87370116288c5198a7b0dd625b20a3c76514f6218c5008b0d14fe10045d5858b05ce057c0bf856f08c60e340a38805152202840018987054e15723b2c27509ee139427c880912de022c383896c8dd725bc38343b383ea1cdc53e859113fa2e2c38989b512ad09fe4da87d280df1cec1ee85830e9e01bc2c1827f0cf631041ba8a7b0766218c50085b280df0dd42db87db0f8e249c1ee874f00de0b9c53f8a23146629ec2968393014222343c482bd0eca037458688eb0dd6154a39dc13f021628fa375c229108916360fa858c81d701d42c1827509ee139457d8a4b14ea197453c81a101d6023c4f0886f12221bac181830111f60f743a787c50b2e0a9c53c84bf09ee13942b08563009a1a2439d88dc8dd712fc0d0849d14fa26d465186ea8e7702d438446eb92e61be42a9408f922219742bb86d307ba29f40474663918616442aa40eb94f6218c517407580ea03ac03a866300ea244c27b84d71212021c1af4663922229d2075c90914f501d653c807510c629ec272886f09ee0f6c404808b034212fc02680eb14ea237445488bf160903ae53d827509ee135c27c8aab12da0c044bd40e981d203ac0e7458d82e207ba194ca79097e06844448a7910a214b2177ca7f05ce21a203ac075149623f43698a7d13fa0f743a7827509ee13940478a75171e0bbc46189210d6224943da87c70d120e4454a897b14fe29ec4a089f30b1a202c19442ef949601d43698a7d0ac2158c57d8b8f13fa29e46058662811f1d3c3e2893314f2165c0d0804d054e016c5478809144a2d744d44077811e01da03aca7d0cba29d439d8b8f04ea01d41b8808b07a20f0c58f81a70cde19c444b898d0dd6200c4fe89b516a228e42f7898905de22ca375cafb0dd612724c6c27509ee135c53d897b155522ce2d1837e80eb197453a80c109ee13e404d80748e77197453a80c109ee13e452583030c0a263439d830104ea1a2239dc73b0cde19c43a783c3163e29f44c488b313511cee38388010e7629ec0448a01120629f24d4c9fd112e27ca4c6c30104ea1a241818c4d0602197453a866f0ce209d427b84e507220e344bd82e714f629fc5008cb28d13025404d868892f713e44b783a10d1125be04d880092db15bc0cf8c6906e11a26045837084eb2bec13a868892d70a9c3c1495782d61bfc0e9494d834229e2344c0170022005434448ef93fa23ba499c19703321b5a13ac0e101be29e425f891884e7278c1398275151521460b8885092330f6c5d248ef90de2b9a474c9b5093923865a889b5093923763a787c51591226e3de87d70f6922363ed8a5c911329e40d084bf082d220e488832d94ea0a4401b8674861b010c441820d061a0cb454580d30eda14a2441c59514f11db60d08a788c7319740608a750522030c54b8374865318e42d9876d176a0ca43b7486994fe293425c843306ea00f456a485993f62284451888d13e611b444b4857897e29e22bfca4b148e2b72212ca79097e01342bf413996c21ed206ec0dd10961092053ca7501060f1409c80ec80d7029c035839290ab1b1453c8cad196a0cba427cced1a0e27c2404c01f0032025429683928d6729d430b890d0a3501ce054807306c102ee1d08095024202ea2e9c2e700dd102604a87a1014e045217bc4710d8a32d462a8cef0d66174c17b42e594fe0b942048b4e8ab326d42ac47fd9d2a192635b86488fdf2a0452388630a051ce62e489b30e711f4e0fc803718cd1eee253849a8f0b0c0c422475b8536237a08cc121023119e66138a3d08fd19263f48a610fce292c23d431d862e2bac18e460194f6219448c44cf865a133a006c00d067e01fc39d45cf95021d5455f45bd950228845dd4565966a0e7455544558a5a2aaa20bc1f9008a1752201cc1114ea309c51e86b885ef11c43628cb518aa11742e78b0f19ca1ad42018c030fa506be29e82e718961c1a06ec9c1109a109201fc0dd0c0200fc5bc81af14fa202c4d988d10fdd06be06e8601060600fc5378a8116f2216c06583dd097e29fc5d5853d05ce1c1c623403f8c0219bc338803f081a105c53f867901ba197453a830114e6191201fc1af10c60bdc01f44178c02101c5408a7d10c61d5439a403f8ce2180401f864885ef03740d788630a260c0c25f8a7f07ba0134338866f121229f42de89fb101626cc44b85a3163e2be43ad89c712d60bdc1bf82e907a20c5c198817314b611520d7ca810f7600fe06e803f060219c432e8a750f0a144c1ee82ff18a201343378909060612fc53e88e7101626cc2d18565138e30941e181ab163e105c0d782e906fe0c5c1e88ac706611eee06e803f0602197453a87bb15010b7609084eb06620b7418b47bb897e2eac612478587f20f0c612477187b610ca39aca8113f61cd23a9c60b1779183e429860e8e6b225c28143318662287208ec4eb06ea023c08e47318e620dc2379c5210de51cc6628856f00f11cbe18c810d06291ca63e58cc88df70ba418a40d9854e0362331ca7f009a12fc1ed858b0e6e2eac344846317f9197e4a08a7e8b831f6c3aa85c08c83086467c461390c6) (ReplayFast.packedGroup 6 0xa4404380c3048e13dc2b0856314de1bbc47c8b1107ba24ac5c8835f0152059c1ba8583042200dc076813d005a054c02b864315160c7425884cf05ce1b9c53f849512822654015877a806729ec31e89fb121229bc405808917b6181415986710cde091463082fb112e110c0b5876f0c3e0be41a585e3191e236405483ad0c7100ae4d9872c800f21bc4318a7b09ee1394003839d05b61e62003c4e510c629ec27b886f000e160c02989111496197447d83dd1012022c43b89e510ea177402e827509ae13e42b0802b05260a44561893d054e29e40d088a9006629e445481a1051629ec1178361049a1a5c13f4033848a022403f868306e21734023848d03a100ae272886314f613dc43780070b06014c4888a4b0cba23ec1ee880910ee279443a85dd00ba09d426b84f9005601fc0d380e909ca218c53d84f710de2024045827500fe0dc40d38877149619744f288750bba15842b18033007603ac0fc8a7881d71dec253848b006229e4246829f020e307a074c37502c6092453c80b7018e03ac183402b90c621bc003858300a621dc525865d13ca21d42ee84e514f613dc48888fb07ba2024045802b0cba29ec02e827509ee135c27c85610ac6021c5398aab03e615bc0618ab1034e0e7c1cd852d041a2fcc24580e88057201c4e989df13c2017426b84f90ac2158c1228c6101862ac41b0816b06ea052c1cf8b8b077600ac0d08a7880570dd4525865d0bba244413a85610ac60f2c1e682890056121c32180d30d2d00ae3bd802b0066014434483e11112000c161837f0f4a1e2c143817f02b909fe5e0875e81d7121c3af405390c629ec02e84f709ae13e453a8291010e091c2b280c300e603aa021ca79034212ec16f86970765001e13f89b505a609fc4d989b509ca218c53d84f710de0f6c40489d313c2017413a84d709f215842b1805302d6058c5c58007034e1254625809b00fe0b6c1c8824506ea0e7c1cd830c800f001c13f89b3136a13944318a7b09ee21bc1ed88090116017413a84d709f215842b18afb08321a241b88391071a01fc1cf839b0a5a0b9c122820d008629fc3bd899500a2045418680d30922133c07e405389ca218c53d84f710de0f6c404808b00ba09d426b84f9048609241ac807f034e0dc402981d30092031c61442d384ea21bc272886314f613dc1ed88090116118c53a865d13ca15842b18afb14960a4c49e82a714f2068425f804d05a61272231ca73011d106618088e9063312fc53c427f89ca218c53d84f710de0f6c404808b13a6279443b887513c2017413a84d709f2292c5eb840114ea197448885dd0c6e09fc32e8b07057607ac2a9427f848609241ac827f00fe2b4c2438371107e211c02485cd18ce0c64063833085a72b2405a83010d121c2213fc40114ea090c03f81a715be0732003c007149619ac4318a7b13a6278402e84d709f22f5c389840114ea244447d88a71242249c1ee84f909ae01744318a7b080229d44f28a79034209d457d824316b201fc045870706e215540258c7d09be016a003c9b5149629e44d9805d09f2139427b886f10c629ec20c8307136226b40d0866b13a6278426b8afb097e23a41ac816b02b62e2c383807f048a313c2c58a4b13ca29e425f866b10de218c53d89df09ee13942b0856315f60f74493892108c6001c3ec87b50f820b4c53a827f0f1202843128391183e1c2444584cf0a59162e47d8911172229d4454855d962a0dd2231ca8d0b22269c2c5435989ae13e41218b5900fe0d6220cc66b114d10061488b7a876729e4454837502e61d7a177c6ff12e507ce34484f709ae139427c8a4b12de25ec1b8839301160f7404188fb0196244c1b141478606127208bca7503ea22a427580f5810603d2075c4eb04ea022c1ba856f1789017602e8a7880df29fc2e982ee80bb03ac037805d10c629ec0f9405d828e01bc02e80eb0e9e292c08b8a0103e629ea13fc4bf034213dc27284f90ac2158c13f8acb07660e441d08201011607b438383110626017c20c43b3813a025c1ac427f911212fc0d0858d188214b418983910de2027438341f387b61d920a3c06f00ba292c4ef89dd03e60c0c47b866b07b6051a0f9c9cd13ba277c03780eb04ea13dc2728b8f07b61a2458687d280df01743a78a4b10de07cc52584f904ea03ac02e886f0e9e09fc1e18a7d13fa289403789f284ff25bc04741f394f62804512811794fa27cc4a5806f92922eb202ec74f1496017403788ef14f9023e383860280eb05c40f9406f80ba21bc525806f09f201d42c180eb00ba21bc4e88a7f009a0f7425f88a5175610cc3758bda80df29f44fe867280bb0f7425f807509ee139457d8a4b00de278404781170cd61cec2ef829300ba250453e405d8aaa2eac39b86d312260f7453f855505ce2a54383805f00ba1e6a08bc9dd13c2274407580750b061d3c13a84e515f6292c3b28a7b1126183408b8baf0a41045e39984bf14fe10045d5873705ce05fc2b78c4b0e0e045a037c3dd01d601d42c1874f09ee135c27285610ac62bec52581470cd6230c493892100de177c484890f05261f0c53d855d08c609fc041808a84ff242453d890f09ee01d449089270cd60f7425f81a101d6160c3a784d70ac2158c57d8a4b08c601f438388e10cc629f2037c4bf0342160c3a7866b1186249c49085df05261f1c1d987c30526)) (q (ReplayFast.packedGroup 6 0x250452f44cf832e17bc26745658c2a19322acc707092d07c653c81ef154e07c22aaca0f0f2e233c4d1875c827b1c4c4da813c8a6f225c52f4527936a126228dcb3701d514060618bec89f70ce428142ef93660bba27bcb39108912ce25984bd1515139e54088630e6913961ed82e7174d137e4848cba829737ec708882d09c221740a5884885df0bbc53e44d78b4a3872267c71b1269131e04b8c7e898305fc0be87828953150404f82a10cce0454035837489430c045444491922e28244d887cf0e2109e625d8407093d04ae13c812a81eb29d427580f506e9123630484fe891329e425d8a6a890f154c54041e18a5e0782236c5410cf5087e10f82210e0d113e3d887b514f20a9c02681a3084511262e487cb0d19110e206840714fa29fc4fd8863161910e62248cbf07ea2aa464c8ad71981106653c81a30e3d0cf653d833d10f10f2e53a891d079500e653a80390871105e64d8a7c8803066437943ff90c61592024c48900910fbe1058c8a879b218c25443bd97fe2a02042c08514f50eee4378b3510c6202453d43ad948e29ba1a4c34914f10e8e20b8a78801b087400640eb928603aa033c4c300cd0a661e38298873f131c540435f995229f21acc9c514f90d5e6388a7a86a72fdc53d434f898226e21a5ca810b3214020e0c3410381059e181816680ef02f403b40bb810602ea19ac78d0f150cce1ee86fa863f1e945d8431986022e3a004c7e300110c3e42f863084d709ac70b430d90ee0ffa081ca7906220c3c16d88a903d904060808103089d0be632a8a7a807b0c7c01e83148587383c41182c285ef125c56984a085db29f44a089fd04ad0b7e5408ccd0a0629fc20682ec858739a416142d387ce176a161ce07112a2a1464842b3999a2a02154c1a1060612fc24b428d92723362144c24b01490a1e2578a0684ff0efc5b14275857a31e2135ce1913f20ef2133c74f13fa1c3a022c0450a5103be0de81b901dd04ae14f812b056900be0f7802f0845092606c81e995a207a2123c7c50eb2146c2e2861111a50216042824587420d8a117c17f084508461ee86ee841b291c3a7881719b107ce5408a4710de13ec5a58a8683a327ec3f741c180fa0fba0dac3db0229059e174831482bb27043a188de82a3384441684e110ba1f9423587e70d6e052e74a8e85034a1c2c0a1c5a51c4104f60d0849a821f19b428e870e821b0f7447d41078e0e16d2075c7ff051903a66618a170fa9034e53a891112ed022e54087491446149a03cc94114f901be25c82e30629017624584871549014e53f82e71499012617b8c3280770224043855a806709ac133402d99ba0dd2003c00714f900ae53c8375115202dc3af400780ba09d427b84d709ca13e457d8a4b000e00cc015802d14ea0a4404380c316060c0c5c7856f0e622a5c1ba83190063336c5558143021e2a92016c007167a00b443b857707ba09d41c581a70cba00cc41588290ada017426b84e509f215842b18afb149600c413a8007006600b41c58b3d10ee15dc1ee81a70cba20ac414856d060613dc27285610ac62bec044808508da139c04588bb07220dc41cf804900b629e418184bf0b2a0a7c0a885fe8063091401d82a701a624f4630815b06e20124153830314f212fc15085ff094e06d40e081ed006205fc0838537183d00ee13a81a7105620a42b6805d15f629e425f804d0bfe15d401d81b518c100ee14981b7159100b627c805d0066292c57d85630ac2139426b84f7000e20ac414856d167a0c0c01d857710de277c01683db1012014c42b8b970bfe129c03c403b87ba01bc4fb80e901d600b4491891f0bde20ac32e8829060629e425f803b0bfd03ae1818a7f14f201343b840e9939a20ac414856d060620240168053172e215c2ff84a700f101be475882b105215b444b89f3117223ac1ee830301d20e74605806e81d30e5c16d8c0b00dd01e653c805b11520a9c14f82a10ebe26bc60f403b87ba15b45af87050b2229e42ca804d1232043437d85a9089a1d7c0da81b70075014e0268a7880772d64454402d834229e2015c82b105215b443189fb101600ac37783dd005a05ac2008a750076218c029403b912e17bc4f9803b05760d4c04483570f6222743e087cf10b20bec19a8a8d072e32a4417402d90c620ac414802b0dde202c4fd856d005a01e40438b0308c501e60298a74805b20ac181802c80a7182c1a7889d0142228c1d183908067001c41588290ada2cf4181805d04ea13dc26b84e509f22bec5258a7b0c7a218c4fd880b01120acc2d9802b0dde0bec019827500ba13e426b863d01122c0c231403394ea182c5b3889713e622841a980330d5224b4154803b0dde228419a835314ea0bec1ee830317162ed417c89ad106a26c446c8333075a1f04599806e807705ac15d8ca0806727ec431856d112e27cc1a9880b14f2068425f855511d200b438982bb18fa2c72016c8970ab229b453c402b8cba2c7c53a83c308c5001e02e84d709f2292c0038b0114ea0a44019805d1496001c5808a75052209d427b84d709ca13e404380c30056030454b802d00ba292c5808a75010e0a4406084f909ae030c5e9402d962e313401680870cde03043388b03011e01e431c8c8f1556042c09d831d009a29e2016cb870f32202453f86390c26042c555402b89f2135c02e8a4b000e2c0453a840102d6) (ReplayFast.packedGroup 6 0x2154286452f8fe614ba29ccc5d179114be44e8bc88a1b143462e451987e21b1228bccf90dbe1e6a200c74303621c6437a84008a1b33cc68289f08a03309c51e81a881f313ac07c420999f2002c3fa87f30dbe339467842079892081c10483a889db1bc42a3865e80d702540358114898b1fb466187e088c71ad466243c9854e18c2079c9110cba198a009ca75079203ca006c0130019092653c82a702fe092221bc0870a3a0e121f1c2a507c613121c2c21b16050cce28b85190c0905860438b0281e307f45c940e382fe25aa02ac29f03c100b636886908003000432e8a748003000458f83c307b629e402684bf1142118a000c3db103e29ec060808714e6147433786710a42197452383390eaa288c00088751052015440f8a7b0cde19c4290882910ea29cc28e83391226181453c804d097e03c40608a23103e29ec335866f0ce20f6c53c84bf009a000453980c902320f1c1e28875010e147452383390eaa13b429785391576058457080e3005a26a453e4161897e013421b8b2d169202841c282a70f060c740bf81610ebd03c607886e30666239453e40f1800e143420a8a7d0e0e0ccc4c440558bfa1764122839d0ee60ba453c80c9009a12fc18e83150e0e1b8c0ac837509d60154078402d94f61404061802c8b2b271c2ca4879853e0a942fa45db8bb613aa233c4bd08cd207e3098a7c8e7b22045be4437809a10da33ec31910f10d1e431834683d329e4261817d10a20a8402681e8879b283c33e416d881a0f3440f820482b305640b684150e79268e492860488ab29ec19c8454933f381c54246618a7a19824c6c7b716421ee24bdc56b087d135e6fb8a7b1102135a328c651150525de53a85c9055d238e3a187db11c525ce38e849a898f27fc53c426d84da0e8426346a78d4e256e59a8a8092af14742a68007080e143249ecc151b7e1f8249aca79060613e427e84bf05ed21e61ed887890a329e402684c310a124ce3ff8372925b068413c492b9cd239bc53b8a4b182d2466026857492170684011801f003612ec1d948fd8cba2dfa06ac81f01a9023653a865d011923ae54084cb169a2daa470c20d16ee199246eca7f1546293a2b3c5670e19191e518864691b329f437c890a919f03043d746fb86721bea461c1e908451eee3208dab144d176e00e82db0b190b5e53e8e690c3606942ed4185830a0b5a258c4b10f7520165e18863100a2ada450c2e1114122e61ca8799014215243c148ab85c212fc450c2ff062922764278c5c8fa70a843e9485f8baa1f4a2a6c50715f6153242cc1a1157117ae48885ea905f19b44fe8508903329f453d8a8f192e202c43081eb0ec910466fb8dbf146a19046e5859f14d239a420841f183e21ff2402c39d14f51ff62a0833918811f3e0f88a78882329ec6fb85a51939103e00b80111502103c10b42d385a609aa1fdc41107f5190640c8dbf1b9515ee29e8bcc8647346c3208d0484f709ec61383f1170a314c3e742d992420572142c04d097e0c5213dc27b182211c45c28c530f9d09ee53c804d080a1f3c6298471181e2164402885f19ca086410e8ced1a4633e46808c331a2e3434687828504f60684383808f097e22343fe82d9093a15ec2b183230c851ff61488c19006e1ff2163ca7b058e20ba42fc4050f9e314c3ed865114f2201442f889d0346223244ec7c50eae1ee2446c859094221a400a8c509117160c41e487986e2136c6184869897e156222ec47108b9217e5258c6287df1f1430b8a0f07dd039e07383f690b3003c00b8c5090af197462c4027804e23221dbca7b01060edc1e283648dd71524375485194f205f45714805900a10143e78c5308e20c64607484984ee2cda41fca7b07f22a3a417c023003a115453d480994fa201c4c88668900b104c62848038bee091a3fecd0d075e088c455413f821604fc1cb47ef996a31523f1cd2318b919a63348a7c8fa72d5c63d47cf8432348c61a47c79d9213f476345f594f603f455545bd928216f20f7c9fd0a8e29fc4a086f0805f00bc2fa81ee8f03219c3c042a381120a8a2c7ca750c96163a3e0cb9b14f916ce53d885b0b651e9653f84c317551e6e6828d1a8f1b267c4d28a8c888f1b944ce443395da29ea012c40b15461c1c0128432888b111422384228ecb29f4300841687370f4c1cd8ab68ebb2cd419c8bfa8b8324e42e0474983d6239a39dc90d0e6f185c34647359482124238bc8650e2d1c7e2a48c6c8e271d543874711948e218c3774709917e0e4237dc53d1675162e2c58a808de72a0429e834a8de315242a0870e83e305c40fa81f08aaf21942ab464d8f8a1932171c2e3174d1bae0bf826515411b9e53c804d14f205e426184228d132a0429f834a82ef05dc48d42c5858e0b1228dc3730bde146a33dc80706fd131626284668ce736fc5d9881c8cd31c4c592872c8cc723ec5a288f88b3724442cd45e38c8a103454085bd148e21bc2f14655936a095a117c22f0cfd193630884fe8407080c54546398c121a0a022ca7903f20112315c6090c5518c63d1895a8c3f1c2c2ce84c91719091653d80830489083643a887712720832301c00704f1178e4668a7e8bb73a1443987fc8ba7292c33589468b5319a42cdc5ef11f50a1e1e382868b33030447b459597aa211c4da81ca8b1b0ce429683988b1714f42cd42ab8f160aac3c1456d9502))))) (q (q (q (ReplayFast.packedGroup 6 0x19b429285230a962a0415384bb0a8a1f6c20480430a922efc5ca84328a9729fc53e894114461d5408740db9996068c153804f0ae9033e488865d054e013c044854b0d1a033c06d869507ed1cee53d87c50e7a22fc28e873b06c51cf666581a3054e013c2ba473b8112021c2a5440988120f7c1ea8b6288b329fc29e88bd08b11cde094873a8d43299c42a44f389e61922341c271179d19ee6728212810329d409080808c771b747038e0a8c2b021c55645df86ce2aac1b08a75011224743e286828a6f14dc540448d8f8a12322ecc51719ca213a2e1c4bf05ed16e63e287368b030dcc59b881515f9159e47c8303136d13d648884ff0bb216fc59b8609194d10d6153843514f1135652385de801f003c464815489a736d435e44718466210a237c73d09ad11960bc833786760cda225c7c915f625ca066c30311f5031606680c488671e241248786879b0e9440f42ad8d7a1d0442a8dfb1cfa054415643ab90aa0e966df8dc6871f0b6c18e438d8bde1fe41b943518ca624445a3434390c61a9c2c540d98f1203642e142fd880e1e543c982a9125a26d448880dd1082211c2e2867a80a322a4028837485f3250453e405180a21dea16ec471181a32b422e42ad9bea29ec73e8a54852f230c53c426f8cda27f4283425d9446159a109c8b5179e1bd4100c2711231045e4ff8c5481ef129453b40f585422b32061c70709c9028e0d784e480df22a41d283ab16c5018653c82010ebd00f6030894115022514206803d00de29ec07a880b04ba01bc53d80f51016242417f8303007a10cc25c8061014225045408945081a065c051806f14f603d41818909032e202c17f84b900c22504540894510b6030c53d885b12a20d4c45185128187137c42381eb042629d466a896907ba228c1a982f90c7619b404483850dc60a442b780c301ee045c16e40a382de14f41ed82e7034e0e3424f85270d4e32f44238213014633541a882fd0d5224bc31a8633055a0a5c31d425d91ce0fe412e88930dc6325a08bc04d14f103d601e84b9081a0bda037c06f128200f420686f280df2504540803d0972103437182f6807b00f44738943128a25045408b1f14960184050806f02de03d44a08a8100de05bc01e88e71286251458f8a4b10b629c207aca7b022e03d43ab8801051e29d207ac34102de292c3da87af052608c42fe86631226244453a80bd00fa2004501826f01e90a3e2f780f2822f0d0458f8a4b01420a9c53c81a10c8e17bc079866314ea244c05e807d1002045c137c4d5172105be29e82e7189501be01e88e7128625144a08a81163e292c03080a104de00f44a289411502018405083cd0bde05bc4a1894512822a0458f8a4b00c229e402680f314ea0fec03788b10ddd09be53d826f007a239c4a18945163e292c42d8a7084df14f41ed82e7071a1a9c538416f92822a0438383fb14f1028e1818b790b021a9c42d853d152500f64a18945163e292c030838b04de00f43d780a309ca29e2051c4950f4e1c1a01ec061051e250c4a2894115022c7c52580a1007a0c0c47b88bb08c900f6030826f1286251458f8a4b086612e4050803d054e1ea453c844f009a113422581730c5a0f6c2dc8b09036900f6030828f04de250c4a2894115022c7c52580a1081a1ed4149894d0dde0f7445d838b097214f4173838f071a2bb426984f506861804051864f154a00f40b78b5a88cb14f4173821080df0f74037808e8867119425c840d0866292c17b443380c21aac35080a112822a044a289430dde0a3c2d48b41086629ea232c06112821aac0508a810a7a0f6c1738465150214f4050862f15d9119653d85130d4e216c1c644338c5e0f3629e83db05ce2bb2108cb79042210ca10bc3390a7a31444ab40638c2a0ab448483cc80c301842728a7880c307a44be8979042e1d5c3c18a79054e1f6c23784650e0e018c0308434842f2504540821707f629e210bc941081a1db410b89411502292c4a18945163e0c0c53d89090cc606ba10bc9411502103410b83fb14f1085e18082168edb2a0429e850488df1db4237471d8f86251c5b7871d08dd269662e87ba8c9f1c1c32783708d9339a46fb8a7b190e1a1441284d709c238440a1859d0e16315a15cc93911f90ac615882b90d91262652580ca886b013421a496b90162424423491999f2310a485c5c912222102472c3dd0ddd177e33585de917300043aa87ae913b34045fa43f187e230346568c8890b3216453d486d898e311242cc80b141e2cfc547452f8fe214ba29cc6cf0da21fcc28b853883e307c453c422f928a08ba0d4c519035121566f08c129043378460e481f9bc22082320ca350c81201651a8dcc8fdb289c32047e1944e37323b9cd1917951bd668c8c32887310e467846f1887233ca005c43900150fd61fa8cf08da30fd467946cf87ea002a35dcb810d751b165c086ce89572e04677447188e212aa35ac4710d890fc61f884aa848f091c53a4661956e22e20b6ca4702d90f361e68a7a82b306ac0ac465f8cc229fa326c85914f1191e48c8a788c6321bc40245bd8b7a2a020e8c1d11501099e1338a808a9b193453a42ef941627ba14ac2ef14f90a1e14a8286899f066426742219502150411083450a9917f64858a788bb3191c53a42158a9a2a020bbc21502ed1436414886d01d508266918cad087233e41048c631792) (q (ReplayFast.packedGroup 6 0x291c54087ad1482292c30b87c507f21be43ba873d01d5043653e880b03420e042df8659194602341fb80bd0c8a1262075cbb914fd039e014865d01ce1ab406540e78cba00a448680db0c2e03ac08681a30f8a013c3fd88f911f62264430806901ce29f4507880b09221be464a8775000a28ec3c388a9136a1b543bd40eb845a332a073c65d05190236486865d0f8a1cdc04640db846e08cc2dc405b812a044c02d811480d30a9c04a811307c2016e09786b2805329ec01483391502291c353865d122217b458083031056139453f82f904b900a606d8ad100d20a9c0278029060620ac326817f0ee229fc075805b14961eb4154840d14fa19fc5ae858080b7013c181877114fe12fc57282a70c9a05fc415891d14fa0bbc02d87df0fb21ab431580e511ce22b444f88af0ec2263c30783e880b729f402783030ee229fc25f882b123a197415387c501ce0f6c067828500b6059c1c483d1022a234c0978ccb0eb2123427a88351066239c15d872c81d7013c56883030ee212fc572814d03ee07ec075804f15a20c0c3b88a7f097e0a9c326817f10560be43ed818481d72a043ed82a7009e19340bf882b060606141ed840d00b617fc03584af03c100a63ed8a7b00d2036c088812d149604fc691891d054e013c0738135005205240a7814d022a0e2418e40298f8a19740678a7f0f5a29045228ad1054e013c1ed802916ba29f45dc843b0c9a12fc2f4817f137e03ac5dc8b5d145622c459b80d90b7e261c403873a81d723fc075876306e60d3c18485bf064a210209acdab195a002c4ff8c270a3232d462a86f10fe615c402782a701ce303c74e8ec9150238a40fd81f503f229ec2d28df71c0e060c0c781910326052409a84a908fe145c6228c5d191a1fb46d9859f100a0eac4118e0f1c4205d20c1ce071b5632b400589ff184e146465a8c550de21fcc2b8804f054e039c6078e9d1d922a047148a7b117e2b440fa81f907b612a428b8c5d0306062425f84990936104420a8707191a026c622839508fe0b6c5b888a8830b0c0c153804f0bae0f6c2f4805b02ce26fc03585490ec215f4185835b069d060636d854c80531eb45258a81117e2b4432e82a70f8a013c04f85410732119c53e82e90a2208842bf85e30052016c25f8c05045e13d20bace6918e904fe540858b15b608fa096c0db00d2247432e82a7009e23ec356813f029a04b445483dd009e0e3a09fc0db009e1974034891d11f60f7408886630d5a0a9c0c18189030e062c0ba80db03f2013c32e8069123a23ec1ee81111502198c0fa86ad09520a9c53d857b117e2b4409f864d097e126445084ff082a0b3c0c28180836b32e4454418394f62a0445f81f703f60784035839705b622a2088c069123a29ec06d88bf0cba291c2f685eb0f8a013c15388fb0d5a039c06781b507ba198c58081f503f204440a7812d022a22a40508005130e060c25d8b870a9210ca0c1ca7f14460ff43a2837f0396154a088c069123a29ec06d88bf0cba291c2f685eb0f8a013c15388fb0d5a039c06781b50cc62c04088806907ba036c53d8175039a291c034804f054e1ab4073817507960f3c0c180db03ea07742a983c303021932088c069123a29ec06d88bf0cba291c02782a711f60f743318b0115a207d40fc81110312061c0c5822b07ba2b4432e804f027e12fc24c8cdd09d20eec454422b845612ec5c38445093d08ae53f8a230eee29f2088c2a707ba291c53d80db039a29fc51181110eee29f20e5c5bf055d04fe1b085df0b9a172411e81ca822329ec45f81f703f607841dd839708ce22a45b18511027e04442a7823506c106d632e8a4711f60dac35683dd0cc606d455b85490a8e0ba453f8ccb045a09d429084410ec215f42f4830b137e0d3a0eec22d199507360fa81f90a662e1a0dac66311f60f7457740e781ae039a06dc2a7009e1512067c237192501c64d9890a80d329ec06d8a471502147402782a701b6292c523823b14f622fc0d087c506c6033c2e685c90fb606d453d88bf06ce0d8c15381dd07b63374454806900e106d65c4822b047208f42848485039901c603881b485671034154424596ba160211fca810a7a101c285423b809e0a9c2a240db94f6013c06d820f0a9609143c988bf0cda1ea453d804f01b6083c2a582450f2622fc3368a8112221974159855310ea21dc4a7870f06aa29f417786f915362e2c2c185f7048e105c41d8835047608fc2ca47a994fe29f43a081f30a92057a3c9c2a70a8909162a580db041e29ec32e87c5048a1e4c45f88a906ce042c53e8a8113fa1d042a48a250f311e4e153804f0a891dde540894104cd152e25f854a848b29ec1d0824506c5152e53d851d0f8a1974153804f034614a453d88bf12220d8c1b38245115213fe66e831b07ba0332122c089054e013c122806900e213fc34a81b48347068c665412d812a04b41ea811481b729ec3e280db0a96033c665822d0f2622fc1b1866d14fa1ddc3a04793854e013c2a247878fba03723a0ca8104ce147c43b88968a9729ec28e854a8e7b1f7417e47238bd21c8a39dc7dd177203742f788448a971f140678a7b054e013c1b188bf0a89036e06d854b0f8a033c53d82a7009e06842ba88bf0a3a0d8a2a5c1f314f915160d08574881308645f040db8e762a043e280cf199608b40d18a7b009e036c45f836314fa) (ReplayFast.packedGroup 6 0xf6c4b7828d1142023c5238c0b14460f0c2a9822d11720a9c2a28113014202540da8432853725bc04742978e86189c3ca80d8851b29ec28e847884cb23c4177859084c3098413282968363238c3a187db036109d613a81a104ba101c15484bb1212202c507803f047632ec10780390ba215ac21f866b046a0d0c37982e70b160bd41a284a106b2257422c427990b6268a13aca7b067214f44ab426f8f7a1f5c3c8877884c71ad462a8cad196909764da8278847f1d0c4fe8a4704c508ee1278470846f36cc40e859f17ca1a844118e0f083d0886507880b059a242442d85a3118a23ca101c08d0cba06842d88303080e033c2508203075a1e941de4203811a06842d882ff080e128410b8a7a81b7216c28740cf8e860234067865d121a036c01481a10b6209e418189b5075a29f4405803d141e19a465187c104ae25d44b886f90556102441f40cf94f60ce4046853d0052101c657841d0f8a165a046c65d005202345258c58811b29fc11b808d11c6033c48b80db00521d0c0d08a7d07de0dfc46982390f8a155c2f782030a4e103411d822d131902363a180cf14fe23ac1ed82370e86033c48b80db14fe00a43e2804f034200fc25f88a114fa283c1f78613047e02340cb843f0ad61c84110898c811b29f41ed804f06fe234c11c85ef0406149c5f5840d082a0c041b8823b041e19640468bfc847f1d0c0ee87950632314453988df0c8a018c11ec51d0a1108ee1fc838c847329f44a288d8846f033c014823714961f143d987b5045a1d2c3a685ef113108de01487c5046e08b43a1898c846f033c0d084bf0396245c06d8a7f005208dc53e8735141e202c3e2874b0e9a1cfc2f783f911ce1fe444c8a150d3e0d7c1bf8a45047108de4758235019e00fc53e8a0f1016245c06d861714fe00a43e287b9087a15ac3908419057e0aec11b88d884730adc37442378eea102415888d2846b0eb422182a8844329f411089450831088653e822d0882234c2b58b8b0e421be420c40cf8052033c54087c50e9e165a0f0cec901d507763a187950eb615320c0c04f02fe1932067c7430cba00a43e280cf14961ed2067c029034229fc3e28911047229f40ee80cf081a25142e18527060607843dc822d08321c8c21e40cf847206040ee802914fe12fc0d0891114fa1f1406789ad1362149c5f5841506061c1c110838b046a0d4447f87b9045a10f442485e50ad61a4c390833d03ae1062067c239030207740148a7f11c636ac74e8237047233e436f81dd19322aa436787f51b5610143688517101e033a11ac927046908de53f880919f21b7c64c8aa90d9e1fd46df8a7b067216946fb82ed0362261c1bf8c6d1d9209ec46f822b0a9236cc0508e070722371c20283a10da20c8c310880f0fc62074311812d0b3e0b0a0eec02914fe12fc0d089110f8a07743dc41b194fa095c404871f04dd060674e82390dbe33e44888029034212fc6df8df71cf629fc3e2804f184e0f6c28c88a10d9e1fd453e8e690c3627fc6d581811a461ee42cb85711c5208b47648cad0bae32d42b58c550e421b4428b8c5d0f76167c0ee8c99083232241e18c450ade32346078db3025a10446e380eb1c0e08ac0a441819b5629fc11c8a7d1cd233e436f8c270a321b3c3fa8e9d034236fc53d85a51bee097464c83f10da2145c40780cf03020794403899117e220742cf81b1097e29ec2938beb082a1c1c04d800c83630bb40f586691d92239c5ae8e291c0e208c2708c730e1638847078c8717ca348c62e418194f60ce411c825d14fe00a43e2898711be028459687b90b2e08b421f85e50ad618d4390841903620f0c15e83350f1618cc2a48181119619f20eec22d14fa17244d988d10e4a08fc381823b101208f2067ca7d097e013c1ed88a11d3a244453d83390f8a08dc2e280cf04421a3418182a90c120b044b68e2903ba1f1c13d87e31c0e104212eca7d122229fc01485c91366234411f825d10120acc178425d92221f1411e87b90e4a1c0a11fc2370442112430485ee847b261c1bf88df0c220a6c224423b8dfe1f1420688e7092e1824181896705e2255464a423994f600a43e28597081108860f08b39044108d635282d8845f24f46fd4117996a045a115ca2b1385088612789ec840729f448881e106fe201c3a4880883c3093c61041dd94fe28ac3a18029138626043e281a1097e244432e85c317d61034404837f046e093c2e2868d108217bc382876b066907365208a451222197440141cb809e07f42ea41a38382023a0c9c51116c614c428341918576138c64a418f8aa627f4605418b8e9e291c477407580ea0dd2014c7430051062653e880b19c1061e3368256830b1c6414741498c4624a45f88148830731ac350412d9b6604b20bace171c320b4c1e083b90405053e62288b4829b239c3b0414b96e22eca0a4c691198504fe43e84ac826b16bc0fc857a825f02540978114825b20141d541118b9218e4146410d90ba13ca075ca7b1bee052a073c9fd041a302a014c65d054e1f140278029121a039c181882b105206843b88a7f14fa283c405805b0d2a1a8c2dc842b106a105a073c7db01ce291c5408a4514961974014890d01b6185c153804f01d623b453e810d1062110417d88a50bce24c4354405b87b6016c57f40eb81ce291c5408a4b0cba00a448682a7009e29f408688ff141e))) (q (q (ReplayFast.packedGroup 6 0xf6c6138a7d0c3639a476486df1d3a38a401683e70bfa2ea473d8dbf103501a62d283db009a186c60786b5195a32d419786d113fe326422e8c450d8e1b3c3f98d2318ba124c6d587ed14ea244474e81a1097e381c42b82a7008a191c05a813503e207f473d8c8d0e0636cc65b8805079a208c7148b0109c221743248e951d0a06943858e211c1e321c0348df68053332c5dc898d1496291452082a700521f6c0228b9d184e20fc02683db016a07c46468e291b6620141e6802c857739ec48a8a750cba034c3ed833914fa186c73487430dbe303c35a8cb5065e1b444ff8c9908ba311436787f31b563a7467c83231c5236fc40d418784ba061a0c8ca7d14ea244432e87c514f62a3c30086590c2e283c5cf88e704a206420abc179035d00b667c8e6914fa3b246078a750af60ba416181cb07de330c5b8802c80d3196453a865d11f60f743e288990c2e221403482bb04a20dd40028c9482ab0dc4322815702a90d0e490890711f50c6e703831a867b286446a87f6864b0f74065432383ca2ea43108c6d0b0e0e842a489d4863722541848e0e8617381c41388231c1e16946fa812c86130e9441042fb83ca082c49b8a1918d90b0e53d85a51c0e37dc55483f10a721b4428b8c5d1b561fb42cf882309c239ec53f8cf91d9232246228c8d1b6604b47078e210e160694161898b19063a347478997198626642fc42f9987a1b8461d42cd84660eca0a4ccf91252188c0a48cc303c60b32086ce6914fa08cc1058c011396043204bc09707420e4209ac04d09861a6409a42f58d4e13ea09bc86b026d01be23683a700dd0bce4c3843285bf343c3d18d0c8557008c0108bb2841707640ed8ba883cb07941058ba88467006400d8bb283df2a044fe874f05bd0606540874f0ada2334380402580c62a043a78025148e07bc4fe804f03e60bbc53f870109861034265850314f61a9c15540ef950229ec3008863007329c4273402580c62a0452382ef14fe07cc012866b1c521f6c36f8cf90e9e3b1c60886b50d5e36fc2728e9d0e220c0c6d58a7b1bee23dc2fd895f10ea258464c82dd0da2145c35a86cf0fea203c16e8a7f07b62f442d282e7098627fc703804f195a284c22e8bb3188a34045fa823710be1f4c45f81810cc100960318a81148e0bbc53f84c307b627f43a78a75009e228401c80bd004a15bc0bc87a7149e233c2a4822d0e8100e603181f31502291c1778a7f14ea00e453d85a51bee3a7460886b50d9e33e436f87f50a020cbc36885171b56203c272830307b6013c26182e7062e36fc4ff8e071c52309c7638119195a17f433c8331176619cc62282f30b3e3404119882317ea0be411b8c9910be26cc04382f501dd00e60b6803885f336ac53a8a7b0b4a37dc4ff8e07147a1b7c67c8c11195a1f344dd8db3025a383c710861f133e320c69187d485eb244c42042f39c0e29ec2d28df718221ad43678cf90dbe1fd453a8501065e1b4428b880f103a167c4118a7f09763a744ff8e7d195a19e46228d0117ea2f946438e0f1c421c2c30f84c9133e188c6e38db310be07e4600898b034a39a2177ca8114461dda176cdab1b650ba67348e070b4a31da16cc49717d610344044187807a0ce429e840705da061c28541e19c522c640f0406380c629d40d08319041f22342098c50839736ac64186bd104100e60d084bf007e0a340e5820f007225ec2e8418f91a2063a169ca7b16c614444548083077e0d8a167c90f05dd0b365b8862085873b244cf859d094a24aa11dcdd5126e037411d42bd8da20c8c3f1424f849e08cc41e42b78b3e04b441284e119610ac619c852d072109d63858ec91845095e53f816f0f4a030a11dca1b086506d66228cad08fd018e0da8063097e06840e5c80b12120ada0d8c1a11016283c293835904ad018e03181b5007e068469184bf039632646df82751cf629fc60886df0c261c0c76481b104ea29fc03181b5034212fc0e587030c2624245078a7510b608ec179834b082610540d141b19c0e06c46fa8e2905621504484880b141e013c4b289ab10ce097c1c842b19cd2186435a82dd0da227fc30d86cf17523a746d58cad084e117462242578342242440583470552149c17a41b1809e064a031c1b51016283c13a8a7f14ea12fc01f81a112120adc03181b504ea29fc53a83390536068401f8527051a083c01c85d10ad610fc3a388e70361018e3008257081a104c20a869f00c6234c1bf8655027a1dbc00283010e0e05ac26d8a9f115201da031c7431016283c03188e30562237c047856f013610d212bc80b097e068401f8909056e283c293828d041e00e447385d10ad610fc4718256856f093c11982b710790a6e20a841305350ade3c28bea856724242d9428d83420aa429384de836b06d41468a75009e0adc20a82bd09ba0aca15ec40914f50ade0da857314f50ace25f854114f60ce40d085d5111207d445f84550722025c04e88a90e0e0c6a0c9c5a10a2a12fc19c81a10baa22240fa87fd07a60f640c942ab8baa097c384428d836a09d453f818b081229ea11dc4bf009e09820dac4bf14f629d40da8413082a0a6a0dac1b50466093c0d08a7b067229d429382a9047621042c189130c2906d653d8a75036a104c20a829a836b29ec19c874304ea29fc53a804f105e06d40d0852704ea29fc47182ed14f60ce428e8478836b) (ReplayFast.packedGroup 6 0x1fd42028c110ae21b4428b8c5d0fda167c41184e110ba01dc0968e0f1c421c2c0d28e851d2a3a743244077993232346228cad08b901a654080cd0a8224240348a7d1016283c53f81a1097e01dc181882910562fac0c487650c1a21943cf8339190901de25f8a81019a1504484806914fa202c507805b14fe068401480cb148a290407a840d06be03c453f8069019a2a042a080f5082a12fc0d080290602087c38384db07b62a042a0809d17be199c188807681e32fac035813d19761f043ca8625131e05ac36585650dd203c413740778baa22a403b40f5897e29f454082f7043e0d2c0d840cb8e862a042a089090cd629f440582cf113616dc192878101960d0c493826504722f9c1c08229051a137c4228645135a037404e8a8d067a0e4a066c05b0e8e01a453e880b141e29fc0d084bf019a0c0c414882b17d6105a066c4bf00b61d1c3ed8a7f11c624240348a7d1b5639a473d81a113fe3b2454080291d3a01ac18080cd148a290406784990c8a03d2066ce2919322aa43678cf90dbe1fd43ed8743121219ac30d8d23059e31bc44d840518221b4406689271b7e32b422e8c4505f6206a07aca8114e5033e3a1890914fa202c50789b5197a25ac1ac85a311e60dfc473884d109608a44c687bd151a28642aa406b94fa202c5078beb05b20d644594069950229fc02d806b097e19ac57d8a4b14fa202c50781a10e861d1c44d85b700d2150425f8a7d14960b3c484866b15f6202c0d08989064a0d0c3c0892704ca222411c8be7070208a465e84df108a12744d680dd05fe087c5468a190fee23542368391013a0552035ca8100b612fc3358afb149629f44058a0f14fe06843a18747113616dc03487db14fa292c167866b13120d0c493826504722f9c11484df135a05743554069860608c441488e9082d0096067802480b7326461383f113fe00a4691873300b632346228cad1911016e74e8e691a46326455486cf184e0fc436887f31b5615c401487330a2e31743f68cf9063212fc02d8e2914fe06844ff8ec91b6620141e6830b09c231cc385831b190632b451e8a811986304453986450ab2149c10d823d1031016e02d8ec91c5232644ff8c2700b229fc53e861b1cf639a453d85a51c0e37dc64c8aa9184e0fc436886c70d9e1fcc6918c5d092636ac3f6859f1046138442e80290e6632340968e0f1c421c2c0d28e851d2a3a74324405b9a4632645548c2707e21b4401487330a2e317429c83db0632013425f8a7f14fa186c7348a810ac2158c57d8e29147a39ec0d08ec91b561fb474e805b0cba30442558c8d1b6620141e6830b09c221743248e951d0a0694385831b14e636fc450808f1b8e3144311815900d1016e53f8a7d0c3639ec7348e291a4632645548c2707e21b4401487330a2e31746d589ff147a2a045258059191a14e43f68db3100a0f3418584e110ba01342b0856315f6068476486491d2a3a140d2870b0636320c6df8dc70c4601a40fa80f5184e122c0358c110f8a3164153805a81eb058c54f406b9a4633e46568cc280d30f6c02684bf14fa202c5078e7b14fe3b245408e071ba62da465b8bb3021a0d6404a8e0f11d2044c1d58305053e2e0c6fa405987e231146568c88805b29f44d987190e3628da014c029005a291c5258a7f1502101c25087a5077900b653a802900b21d3c3e28597054e068453f84bb0d32244432e86e700590166540802904ad00b61ed804d05ce12ec272831701860334369809b02722cd402c402994ea1974014802d1502291c3a7820d102e2a04523874f14ea15a4304855a80af12fc02683db054202d42ba80f500ae3102016ca7d005229d4468802d1496033c53a865d0ab6244426786091266106a016ca7d005229d43a184bf0342215c3948817054e191c53a865d0f8a06fc225891106062764088402980522a0452382ef14f900a660786b5195a32d419786d113fe326422e8c450d8e1b3c3f98d2318ba124c6d587ed1d3a068425f8a750cba1f1470387430052291c2cb8b6f054e064453e8e69008a191c1ed85a50c26186c0fa81fd03e204d46fb87031c52323473d859f196e36cc09688231c1e1384710885d0e1606947428e950d6e169c2358c3f0c0e3a447408e6f0b3a2a143118dbf1b8d00a60d08cad097e29d432e8d231d9200a41818a7d005a01a463780d3122a292c0c382d905760dfc2a08889013e0f9c1584069805200b425f804d07b6059c18184e5184e29f4734882b14ea244474e81a113fe32646078cad0cba348c19c806914ea0a9c1248aff025e01ac123848d0a920532034cc591496291452081cd05522fac714840d0cd2202c20482c2805b29f43a18a75151e064447a8cca80531d0c60786b5195a32d419786d113fe326422e8c450d8e1b3c3f98d2318ba124c6d587ed1d3a068425f8a750f8a29f40148a7d1d9232b469181a114ea19740c88339005a31bc06989151496061c4a982ba805b01347348a7d1d92068425f8d2300d2292c5228a410f5a00b412a8192805b309c7648c0f0d6a32b465a832f0da227fc64c845d188a1b1c36787f318ba124c6d587ed14ea3a740d084bf0cba33e46468db3100a0f3401686e503f2330c3af8c83039638a45f181570b6100b660786b5195a32d419786d113fe326422e8c450d8e1b3c3f98c5d092636ac3f68c8d1b6620141e681dd19f2)) (q (ReplayFast.packedGroup 6 0x101c32f402f81de018459a89fd034205f42a384bb05ce1c041d18097073611442068473171605ac37c85530702237404e83910a562bb445f852d07b22a7c23484af005d01860168181000100e60008733005100be0d0829d16c6122200bc0550e9e291c0308029000200b453e802f14f625044fe82f500720bbc25d81a107460b9c2a3840704ba16d40348cdf002e087c4ca817b00cd01860008733005100e602a806114f900b602a8a7f148e29f41778a7d097e01544fe874f14fe25045238029005a00bc53d82f5000213b40d0800700d20e8c00b8a7b13fa1d3c52384ed0562027a00bc4bf034205c43e781f503da012c01c809d04a619140aa801710d100e604b8391065212c4081831315d900be335874f11d6001c11a402d80021ccc014400180aa00e43e184d5007229f437f805513fa291c3a788170f8604343a080010cde14dc44b802d01ea2382000c05500720434014808b14fa27f43a78a47102e1d042a487c30dfe039c4d9818f000217cc0d0820d11ca28dc46681ef07160c0c0178119012a048409c8598805f12ec01781790e0d043602a874f0072291c53e8817031e095a07ac77d0f6d022e01c8a4b00aa001c0458a7b0f8600043a7881714fa27f437f87410a920b9c1ed804d15da026c07389050185039e1538a57131a19bc016408b807e00e202dc5490a7a2daa01cc055148e022c02d8e7d0dbe33e464c8aa90d9e1fd44ff800100aa1d3c6918e071b5615c471480e7080a19ac368851718ba1fb401c805501ce19ac0458001046a29ec0d085b1080e128417f821680733b1c74e8a7d1cd203bc08685a5191a36cc3f083cd0616138401c8df7025a383c710870b034a262c7468e8f141a11d465b8dbf046d00e6335874f10c604dc01c40e79c52348c36f8cf919322aa436787f51b5615c4045805b1cfa27fc0008e07184e03d41f88c450da21b1c6468c5d0c8236cc3f083cd061629f40738a7b1bee16940968e0f1c421c2c26481111d8e3a7473481a513163a347478a0d08ea32dc6df82368223022c02d8001080e25643d281ae81cf29f4045805b00aa1d3c0b682a914de19bc338825709cd022e6918c991552292c02a874f0116101429c86d10a2e31746d587ed0fb6001c76389ff1c0e18740738a7b1bee16942cf88231d3a38a453e810d191a36cc0968e0f1c421c2c30f84c9150a0154003800100b63a747638e7d1cd20694742887f0c923a547468e8f141a11d465b86231b7e371a086cc6f18223114656845c81cf19ac0038a4b0e9e14d409b82bf164d033604d8aec8117348c64c8aa9184e0fc429c86d10a2e31746d587ed00aa001c7638a4b00b639f44ff80011c0e03d46228c8d1b6620141e6830b011629ec6fb85a5025a383c7108e9d14fa39a42408e290e16187c0d28a851d0a21fc3248e951d1a3a3c5068475196e188c6df8dc68117292c02a874f000e0004431853514fa1efc4a58b1f16f2139202dc05514fa01844a089fd00b629ec51180010e9e00a4523808b0eba01a406640619496001c177405b80aa184c53e400180aa000402d87c309a9016e0308a7b0b4a37dc69186df19f2326455486cf0fea36ac2b889ff00aa29fc000805b1cf6381c5238c6f080a3044368851718ba1fb42cf882314fa39a430d8cad1d3a11746228c8d1b6604b47078e210902217453e861b1cd2238c3a787db143e2ea47038e290e1606947428e950d6e169c23d8c3f0c0e3a447408e6f0b3a2a143118dbf1b8d018602a8a7f0c2629f2000ca7f00aa29f44a0800108020a543ff8b1f01cd000653f8a7d0c3639ec734806114f616947038df71a46309c28c8c9907e21b4428b8c5d1b5627fc014805b01ea3114646812d1c1e38846d98cad19f228f40008c111986320c54284b5034a3a1474a86df0d9e1fd42b887ed0b3e208c240885d1c5216747378e811d221a2c2d3847b187e3a74303400180aa00a402d8a4714fe29f44fe89410116000462c82a71222032c0d08a230e9e12fc02683db0632044c08880a10136001406c86450f0e261c15485271841018653f8a7d0c26015202dc05514fe292c00382ef14f90156540805b00aa0ce401f8a7a80ab01845408055080e14f420e40cd8a7a12ec06684e502be04d40d740619502018419c805b007e29ea030ca81021a29ec02a85610ac614f4173816f02be01341ed84bb09ca2284327849500c104d625d81ab00c305e4030410d807e016a02aca8100aa016c01f840914f501de2c1896680ab01540868a7b00522a0419c84bf0a3a01da086c03f00b501563a1805b00aa1f6c2e940559502292c1048dab1a46309c28c89ff195a32d462a86d10a2e31743f6810d1bee167c7038a7b0b4a208c714856115f6068473d8a7f1d9200a46df84bf009a0c641ed8be511423a7402a8e0f1c421c2c26482d680ab0f6c0268a81190e221c5b482ab18a2044402a8504822314a458d8112821b00fc02d40f5984e32b464440f1906e20e433440678a7a0ce404b840700ce0ac41ba809d028a050438385ad00961b3202dca8100b605bc1fd80c2819b0f7c19040cb94820b3a034c4af0531016e02d806914f600a425f8a810672147403bca73009a0c641ed8a531142314202dc05b150201a453d8a7f1cf627fc2048dab1c52292c53d85a51bee29f430d8e6919322aa43678ec91a46381c67c86df18de) (ReplayFast.packedGroup 6 0x9e4d683ea804b234c0784021800207cc18c8743008a002c1048d23000207cc6d58e9d14fe17f42038e7d097e36fc0268a3d0e8633e465689ff019638a40108c99080a2aa4368851718ba1fb45f280251d922894003886f047e2c641548b011292252c6138e6918222c7c6618049113623e41d686ef1b6a24a40e589071bee248c4d083cd1bf638440a1882d0e1612040d2885d1d0a3a5435b85a708d630fc3038e911d0239bc2ce84d70d0a375465b823b126e03743c688a30fed0096000800b14fe01340128c1101e60c0c3b840259b7e00040f98dab1a46008464c8aa9080a1b4428b8c5d17ca002c10487ed0e8632b44ff845d188a32346d983cd004e039431787db0049009e00081f31b5636cc53f85fd1b7e1d0c67c800b195a27fc71480611252009c0e58dab1d3a37dc6fd8e11028620b430f84d70d0a08cc1058c011cd20ab2022ca7b141e202c42d8bdb118e29fc3d283db09b6016c06182e701360e62013ca7f009a1e941ed805b01862ff404d85da804329fc0d08743000207cc00587c30dfe00e402a80211d9227f430181bf01ce191a010c03f1bee002c104800103e636ac6918c110d6a27fc13186d10a2e31743f6859f0f863a7453f85fd097e068451e8743184e06d4646812d1b66009c6fd80210246011446d8291178901563a18b5d030a1ca201cc66b0fb6251a013cdbf1b8e0c6425f81a10c4601541fd8291067e1cc417f82e30be207240df80810212191a012ca7f01aa22bc26040219cfa29fc71483db0a7a0b9c2c68e69012a316c0a8400f8e86234440b8939163e3362005c0011496291c540800b0042109418c800f08261914464856f034629ec507885b120602244c1400f834212fc2e18559043e07040d88a7a8017291c54081a1149632b4522800f080a008425f800114561d0c30d8c99019638a40268319052e019c73d8027082a0aa424f8d23007232b4005800f19322aa420286d10fe6145c5238a811642292c76480211b56203c0138d2318ba1fb420a82a90342149c1e180671cf6000425f8a2b009a0a5c734861b1d3a27fc71482a70fb61a5c5c48647016a309c13580af03fa32243818c45175200946d98805198e36fc6e3862310420adc0758df510b625ac1958cd5069618fc1ee8387062d00e61158ba91b7e00e419580ce8073002c55486d10fe6145c5408dab101e31743f68be5198e10540d08e690e863a7476489ff000229ec6fb8c8701d6188c6e38db3041e32341a58c451912298c3758c26804f00040d08a4b148e2a0401084bf06321434013830310560aa45f586450716062403e4027800206845228a4b148e2a0401084bf1456013414b83190e86032c01c840d082619142b7802700fa283c405885b121201ac1af851304f20f7448f89c102ba0cd405088a302fe044c08d83530ebe0a94094812700d207f40fd826f15760fb4199407d8632068453d820f053500e600081a1148a292c5238a81004212fc515804d052e0c6406585c3093e156417f838b004e033c2108a7a804f02f41c5800103422c840138021097e28ac02682970a1a0a9c3d687db0d2e191c05a8bb903fa04741b98703000a00e2033ca4715020fec5258a471502068412e8027004200f400084070552088453d88090bfa12fc515804d052e1d0c083838b00ce292c5238a81080e0aa40d0825d007a20245908001054e1eb43238bb903fa1604381803880cf08ac1bf800307b614f4173809b0b1900e6168837e804b348c646402194fe07a45238a810f4a291c5408a4b0e86008452280cb000200e454081a114fe16c417f840709420aa412e80dd12d6009453d4039866a05fc06a4027948e2a045258038804332b4005800f19322aa420286d10fe6291c54081a1149629fc6d58517101e33e473484070b6212ec73e8e9d1d9227fc7148001054e1f6c34c8d23184e317434b8c890fda09ac6228c8d1b661e9c25082ff020e15bc08e802118b600946fa8859056e30440308c82804b1084540400f8342291c5408a4b164200043e180270a1a0094267873f00ce003c03381a1148e2a0452586ff0f860a9c3d684bf007e29ec034864703fa07ec0fb81bf037206f439c849f09361054383807d068215e4298853b09a22d8c521836302a603b2007c98d12720e2c25f800f082a1914383804b093606fc2ea400f897e06842e1849f10d20bfc0e2800e80cf0004013850d164206845238a81149600942678a2b11a20dcc1c5862d063212fc0268645093e06fc0314027936606845238a81149629fc20384bb125a16c415481bf0e86019c395871b0e321eb426f8a7b011605f429f85d5004e1a22045ca4b148e2a0449681bf038e072420382a9034212ec4d98a451642032c000875f02fe0cd417e80dd108621043ff891306e619d40448b2e80cf06845258a7f148e2a0449681bf0f862c843dc82a70c8d009e080802680c707b4294817f054e2972030ca3d184e348c661405585560b3201cc20300c500be1df8272805b33e436f889c805314ec1f14017936a127a000c0550e9e0004016802f148e005c2068407119a238453e877f04cd005e000801705ca00b40be8547097600a426c8039007e00ba01cca7b007206ac0d680c90ade0cdc04c403988ae02e457984eb04da0dd2017c055148e015453e8017000200b43a78029007219ac017817d0976)))) (q (q (q (ReplayFast.packedGroup 6 0x20c38585a5021105ae1fa8068813b36cc4de8dc70e16188c528809c82bf309c6728dab1b66371c0e583090d72057c3118c3d18760f9c36d8ba8829b309c0a6415f9b5636cc6e3814a82b306640cb865b0dad052e0a58c82829b03a40a6414b8c46052c231414d99ca303c53a8685029a07941f38aaf1021055e53a86570ea5055631081e30d21054e6df8be4829b339434282ab04662ecc60c814c82a3321c35082ab046630645e7409d904a2a74270809c829b2dc421441418b4a050453d414394ca0f32074cce5181e117462180e914e9050616f8aaf127504fe23080cf94fe39ec067413999ca131c62189bb13d60ebc5ec40ef9c0e0c6c6fd870b1c16039c5f78a0d0116186402e8a9d08d639bc077413797ea08043b9409d9cde027208dc2f9088d03a607481df023502760498095812a0272045c08b10f6186c73e41358d221b12094c213179e11fc08ec6e51831046e67287d5088e118a04bce8108d63a5c04b40a79c0e16940534111984e28f400740a79046029a037c1f903ea07ec0fb806e81ab022c737805d01260352086ce0b195604265f78e950d6e209454e84e11cde02547408592820729ec07e8a4306c903be74080591d2e1ada02dc05b01dd033e5f7861b019d032e6358db30616371c270862310ba0c6c0654101953a1f5443d813f111d03de3858c65099221ec61640cf90ba033a004c00914f9029e27080a681eb22a42e38374813b018c04e40f193fe1fba05cc05908d5000e0ba8003017103be02c847a81d7209451480ea81cf020470584e10106039a076ce0b041630e2006c9ff001903ae27080e790ba1c2c61740dd904626f42708274819f017474a80cf08f5026643d80988197017438580cb08f5035674a846b019f1adc02c40cb96a60162053c9bd014d02e670b8e1904d60f041dc81fe814f2174385806317de02762358e95012d02660318e9508f6025e35b8060812b12944394093894a3a1a045c1a510e5020e7088e228103383c413407d9c1e388a035c6cf0fe901a636787f280cf1fc43f940639d8e1f92030cec70fcd017676487e480b73b243f440599d921f9a02bca471501015602b8a7880930acc53d40458cae0c3201ec36f06da214c3ce85e10c7d00c62b08068805f1024540402784360562007c00f0d75009633884ce801f0b74255400d83523152005c59f10490026004800b000200c40d080090542002c000800d0316143454081c111121f3c25f8319084a191c383808f0c8a0cfc0fd81f7058a0dd427580830126009c01e882b055217fc39f85630ac2003c3e28139099a009413f8272801f06dc0dd8083001e029c0178a42807b03cc33184bf03422424489800f0946158c2b0802505a500c653d87150e65009e33580c1157900961eb83b70043037c142400f837606dc076400d801207a453f40098002068425f804d004228ac14b874300b62ea40c58ec91b7e28f467c800b195a27fc7148e9d1b56348c104800d001239ec0008dab1d3a068425f804d004228ac14b874300b62ea40c58ec90c3636fc00589ff019638a46918209103a003c32e8b5d16be215c6378055051e1f746138c99080a251428c80590da239a4363802d191a2f946d98cc71b8e188c18481511bf637dc507880b10b611dc1af845e801f36fc00081a1097e01340108a2b052e1d0c02d8ba90016082440e8d23001239ec6d58e9d03163b2430d8a3d19f232b44ff8e2918221ad413186d10a2e31745f28cc7001e1c5401f8c271932330c0248db51252072c3428dfd02a239a2007c001034212fc026802114561d0c005800f0cd618bc3ed80d90ece1ed2007c001034212fc026802114560a5c3a1805b175236fc6d58d2318221ad44ff82630da2145c62e8be51bee321c0058209103a331c74e818b1d92143451e8cf9195a38a461381b5191a0bb46e386231bf638440a1882d0e161fac07b859d09ae1a140308c9911a2003c58f8b2f0c5a1dac06c400d903a29ec6fa88590dba1c5401f859f1822309c64c84050d6a06d466180490da21b1c01689290d0a04b46fd888108de20947088e230b3a12d425287eb1255002600081f3034212fc026802114560a5c28683190e86002c01e8407001219743e28b5d01e6244442b844f051e0c0c41582a90bfe0a9c22684650df223a42b185610c8e0174142842f031207f40fb83d70e0612dc288863f06fe00c42e288a9107a0efc1a64009801601340d084bf004200340008a2b0a1a1d0c06589250cd6039431787db0b6e212413b8aa110e2036403187b5045a16a44bf89750f2e07f435f800905aa0374013400d801a0004286874311a2205c0078b1f166e0e2c38e86ef02f211341ee87070509003664c800103e6101c01e82091a4636ac515850d063236fc3a18cad13fe304435a82630da2145c62e87bb17ca11746228c8d05da0f340068a0f1016216c195804501822c7c1e186f917721c1419f87ab0f060284218870711d218da006cdf7182200040f9802114561434026874319f232b44ff8061125237ec3b8802501822c7c1e18bb90e0a1c1c3d5878301420032012c0011c520134010818b1d9233e465689ff182201843b883030bfa068425f8a2b052e36fc0058663010e00f46d58e9d12260cb413586c91baa082c012405b83421c0c11581fd054e191a022c4bf03422de453888e90311) (ReplayFast.packedGroup 6 0x18bc49287db00ee029453a865d122229f453c81a10052202c13c885b061e0c0c415845b0bde239c3c78705097e19dc5f582cb0c961afc127837f005e0d5a014c0a500ee2f8453d400f94fa01fc53d8df5184e01dc1388c0f0d6a33940b58dab1a4615c40528e9d14fe186c73d8e2907ea04247038541013e39a40948c9905ba213c62e87ed0b3e00a45e78a79001e0a840198b710dca2ecc60380dd190e36fc5f2402994fa29fc03f8a7b025202940848e6900ee027c2a08df51a463a747148ce5181e29e415080330542068404f8e070d6a05ac6d5857114fe186c73d83f519320b744278c5d0fda04b42cf80dd07b600a40268e171c3227e45858be9180e04541d8813100a104a64058a75122204aa084c07f14f6303c6728d23021229e44ff803f19320b746768213195a1172084ca7d00fe29ec36e8df5184e01dc60786b519ca05ac6d58d230ae2029471483f514f227fc0d082a1007e013464c82dd109e31743f6812d0b3e061c0a58dfa80ff01dc0528be080ef303c35a8ce502d636ac6918571014a3a7453e8a7f0c3639ec53a8e2907ea33e40848a79195a03c4676884f1a0231743f681411a46303c35a8ce507ea3a74052810914f232b4078884f18ba33e46768d0113fe29fc53a865d14fa04a453a8a7f0212046c28e8cf919ca3a740528a79181e1ad465680f119da34044ff8d2302e20e7c19c85091cd20ddc1c1841500ee339460786b501e233b453a891114fa084c5e7845d05be32642e489b30f96163c142830305e101de60786b519ca05ac6d5857107ea03c44278c5d0fda37dc2cf8ced1a0236cc40284bf009a29f453f861b1cf629d44888ce5181e062418a8c4306061c1c22e807f193201dc1b041299c0e169473481291bee055c109845d02a632620abca7d19ca303c35a80f119da34041fa884f18ba04a46fb816b1b5615c43f68a7f0c3639ec7148db3100a0f3406e8309007e326422e8c4302f1050653d8df50236167c7038e69025205045e7812d02f5054e3e581928253303c35a8ce502d636ac2b887ed14fa29fc30d8e7b1c52167c06e812d179e0b7c4f58ba902a6321a08dc65d122209e4187832708b609da084ccf91a46029474e8a7f14ea244453e81091cd204a405281091cd2381c6138cf9181e1ad4672816b1b56348c2b88e9d14fa29fc30d8e7b1c52169453c89ff001a31743f68cad01e233b4680810d1b6620141e680dd025a072c6fb811b01d104a653d8df5101629e4094812b8f9623440ab841a8253303c35a8ce502d636ac2b8800d18ba1fb42cf8a7d14fe186c73d8e2919320b740028ced025a34040bd411b807e3262086cc2719ca303c53a8129042604ac5e741099a46029453c89ff195a043453d851d014a348c53c89ff195a043419c8509082a0e7c1c1837702e2169467c800d18ba0a14181870700fe0422086cc0f0d6a33940b58dab0ae233e40068c5d0fda38a453e8dbf007e2f9464c800501f605340a1815f1bfa063a084cc0f0d6a33940b58dab0ae21fb453a89111c5229f46fb83610b3e160c4b38c99000a03ec0c540a5814a068453c40a594fe29f4052861314f5029653a865d0a3a04240528a79021a12fc4448541148e229c12582b1009a097a086c54106720152028c64300a10296523891101e621bc181842d14f22224150804d097e191c05a872f093606dc052410994ea291c74e8a7d14fe186c73d8e291b56303c35a8ce502d60fd467c86131bee046c70385a51a4615c453c89ff1cd204343288181193236fc676884f1a0231743f68be50b3e05444de870b0212382c6fd8179188632b422e410d93fe348c2d28e0714fa29fc3098df719f2291c74e8e29001a3174656810d03063262086cc0f0d6a33940b58dab0ae21fb42cf8c2714fa29fc30d8e7b000a03a46d9812d1906043208dca7d14fe184c6fb8cf9148e3a7430d8e7b1c5236ac60786b519ca05ac1fa8b191b7e060c7348c9905ba046c676884f09261fb45f28d010b3e348c07d81511bf629e465689ff02d9063e6d988051d3a061c36e830b06361c2c0c7418b825a062a0c9ca7509de20ac48885c90d82202c4d986c302ae234c20d88e70dee1a1a0c8c04d025e2bfa0c7c4c91cd2033a0c5cdfb030d06266fb8dbf1b5605440bc81e0830f3a744128a290e1613240678e68830b36ac0bc8308830729d44888a7d148e26cc2e4865d05d61f2c5248651122229e4523865d14ae06841ed804d025e0ae443b86d315fd05563f083aa8257055423f411d83ee0a2c095400d984e303c35a8ce507ea29d4427879b023a00340aac2df186d03ee6df8dab000a36cc6e38c2719ca303c07d815516e21b120aacce5181e0b746768d011b5629d40bc86230d8a07940aa409d830602720c0cc0f0d6a32b4078417d8fb629d432989110ba6162416487510b361a720bdce071b5636fc06e8e171c3227e40a088d70c422f3c06541799b7e1bd450880fa826b382c1198c38823b1ad467283f5109e1e6c08e800c8237339461383f119da33e46808c0f0d6a0fd44278a7517ea1dcc08d86c4800b339461383f119da34046078135179e1bd40028c190dca1b120bacce5116a04da09ac3f119da303c53a8d01179e1bd416f813482e30e1c1be850682df0b6c318414b9b7e36ac6d98dc7195a303c53a81490dda052a086cdfb145204320b6c14d1102)) (q (ReplayFast.packedGroup 6 0x283404f8ba0811739bc04980950116186c0318e7d012d02364d987ff0d1d01fe5a5851e80d729ec31e860b1502218c0ac8584805f1c2c2648c650132292c04a402d8676120a002c00514fa29d4017806b005a21645258a470672147423c402d800a00b453e86fd081a00bc2038a7f13262e2c3368a7500d629e40d08a4710b2292c2d0806f94f21d0c5158703138607f4153864680d700140008a78807729d448885c5007601ba016c005005e292c71480d501ce00b453e8a7510b2291c5f0402d94ea29f43e28a79034229fc5ae8b21122200b420688e70552149c2df807e805b29fc5158a79034212fc06c80cb175236ac36f8c0f0d6a33e40358a79195a03c43688517101e29d453e8a7f16ba27fc0468a2b10b239a474e8a451482291c1bf80db100e033c33b80b5102637dc1818705136626b45598c99127e2f7422e87ad109631146df815d1a4600b440e862f0b3e309c03b407f85e201fa06cc7430f2a189c02680d8819729d45ae8743122229f45908a451482032c3e2806f04a217bc37c8bb90e0a2e2c3d687690669039e53e8a75000a035442c802f1496291c20386f281ab00140008a78819f068425f82d88197200c53a403b807617ba03fc2af0b760dfa03ac07f00e902d653f8a2b100e19dc0f587050489027e1bd8622805f29f453a802f122e001430b8a0f013e216c41888c10f8a197405282510df2325204fc005000229e2017c02f000a29d453c80b4805f027c0178a7a80df01bc53a409f94ea001404f8a79016b1d0c000886f16ba28940ac89a914f902965ae828e813f00143a18a7519f2303c35a86df00d638a46fb8a7b1b5629e46568001034203c45ae80f30da2176474e828f060620a440780030b6229f47348a7f04ee23444ff8c2719321174622802d0fda167c69180779b7e36ac6078a75191a36cc0968dc700fe052403ac4e11bf6033c04f870a800736ac67c8c0f0d6a1b7c0358a79195a03c436885d9101e36fc74e8a7500022d743a1865d034212fc3e28afb0ac2158c24e8d2318de1ec43da82b9136a317461382bf054e32643f6804d14fa39a432389ff094e11742cf80b503fa000c6228c8d1b6604b46e381491bf6027c38580750c36202438180770d2232dc262888080eb139453f406f8b8a16ec4b184f6807729d4304855e801f1ac435588de800b29e4002800f007e326402684bf03423a745258a7d14ea32b401d8cf905420d24444826104be19343e78e7b02fe39a40378a7f0922197448880f3061e13341f28a2b08b620ac0b388e71246247c5af85910ec101be1588df51b7e01ba01dcce5181e0014007803f19320b746768d2313fe117410986b507ea213c62e8dab1b66201401d8c2714ea29f4525880b1c522bec0038e9d01d2072c641807519ca303c16e8ced13fe11741098db30d6a0fd44278c5d100a05ac2b887ed079a29f46df8257029a186c6fe80a51cf60fec051407587b6013425f865d01e6133418188a501960a141bc8049070e19b410a403b94f200140078a4b0e2a2bec06a8cf902ee00ec73d80a28077003c0028a4b0e2a035467c8e69007e326401d8df51b7e3a74037ca7d15f61c0430d8c0f0d6a33940b58dab1a4615c41fa82dd109e31743f6859f19da12fc0d089ff1c0e29d432e8e290ac615840038a4b195a222422e82131b6604b46e380e71bf6188c15583db009a0a842ea8075038601ba06acc0f000a00fc64c80d5195a117206aca7d001e292c0038d23000a1c5401d8df501de39ec60786b519ca05ac6d5857107ea00fc64c82dd109e31743f6859f1b7e2f946768d0102a227fc7148e9d0426310c6d9817901aa39a2077c3fb014503567038dfb1c160c6c385808109c203bc0738bef03b2082c5ec89f9075e040201dc00f149600146918afb000e29f43b68a7f1cf6186c6568ce5181e00fc64c82dd19da1c540178cf91a0216946d58dbf0d6a0fd44278c5d17ca05ac2b887ed13fe381c7148e9d08ba084c6218db3028605e4411831b0e16132442e805d08d6016435b8e9517de39a2006c1d710c22d9a002ca7901aa041c53e800f000e29ec57d876d14fe186c73d802f19f2381c28e8d231c523a74525800d18ba001425f81a114ea19744888a7d0b9226cc2ad88fd00760bac49c849d04d21b4a002cc9914f616946fb8c0f0d6a33940b58dab0ae21fb42cf882301f600146fd8ba1025a027c07b410794fa003c0038a7b15f603543b68a7f0c3639ec0178cf90b4a381c6fb8c0f0d6a33940b58dab1a4615c47148e9d14960fd40be8dbf19320b74676884f1a0231743f68be50b3e054441189bd0e16132442e805d08d6016435b8e9518ca2e840bc8a7919ca33e460789ff188632b422e40d594f2003c53a8a4b01e60c0c53d8afb000e032e28283db070e0a1201dc03b038a071c12140a59c0e039c734409f8b4a28a203fc5a5104901de4128a9d09c20352028c1a1040e0ea414f86468067202c502898f027900a66918178801f29d400789110cba00a42c5840f068a069c08383fb14f100a62038a470ace218c37d8a7a801f29f453f80a500ee003c0178a7b025232646078ce505ba33b46918e9d1bea29e44ff86b507ea213c62e816b1b5615c43f6859f005219ec656845c805339a47038a7f0c3639ec7148dab025a037470b8e1913f2235c3108dbf0195003e53f8a2b001e) (ReplayFast.packedGroup 6 0x29d402580290076292c0798829060638a400284f91bee29ec0198003014900ee014803b0dc6001201dca79009a00cc0d084bf005226dc53f82d9000a0bdc27e8a7d1cd2348c6d58c0f0d6a32b407886d100d215c44ff8a750cba012c74e87c51bee29ec36f8a2b04aa0af406c806f008a1fb41bf8691184e167c01d847f10da234464c8e2900ed012e019800114f1011601980050eae29d432980d30c5e0bca014ca7914ea00cc0148a7c807b381c2d289bc805300a4000403394f200cc60786b519ca0fd40258a7d000a0114540821900a229fc0948c9905ba213c3f1827b1b5605ac69185710fda36cc4028143061633e46768d010c3639ec71489ff1d3a39a4270885d007a3a545f7870b063605e46218cad08b9014653c80451502001410d80330145012e53c8033008a2a040028a7b00a2292c7348e9d14fa012c53f861b1cf636fc2d28df7181e1ad4672816b1b56348c2b8821919f2381c1fa8cad01e233b442787e31a021fb45f2859f02a238a406e405194fa012c53f861b1cf600140228a81006629ec2d28df7181e1ad4672816b1b56348c2b88e0707ea38a40288c9904f60b746d9884f0fc620140aa87ed028602044de870b0992217474e899b0079014653a80050eae06840228a810dc619743e589470072292415383db0321012e00280451502087410d80c2808b29e402683db14fa01144318a75122200143ab84bf0342197452386d3009627a453f82e7062901166728cad181e011464c845d14f227fc25f8005034201346d58a7d0066381c7148a471a4629ec2d28df70d6a05ac1fa80f1109e203c62e87ed0b3e208c676867b025a26f4025825519f2310c74e870b099222d40bc8ba1011639a2025c21b043a13e427e8558808b29d453c80050eae068425f8a470cba01341ed891114fa17243e5808d14ae17744a38759089e0e2c34d80af0e0e04bc57f403d80ba1adc02d8a4b017100ce60786b519ca05ac1fa8a7d000a1d5c6d58a79195a03c4676884f101e3a740228a7f1cf6186c2de82190fc633e469187ed1a0236fc25f86e317ca38a44ff81a11cd200cc49a882b0096292c27885610ac61274253805114f200f40264051993209ec22e8db30286310c0bc818500d605346fe805101d5012e019882b000a29f43ab804514fe16f449a8a790dc639a40d089ff1c5236ac60786b519ca0fd465680f1109e1f8c6df8be5097e33b410c8cf91a0205ac40787ed1a46087410d8e9d14ea21a424d8645009600f464c827b08ba36cc0a18c4302f2061402a86dd023620940a684e11bfa04fa035c84901c900f653c81a1097e28ac46881bf0a3615d40f6862d01c500ce53c8a7d000a1d5c0228a7f0b7a1b8c73481a113fe38a46d58c0f0d6a33941fa8cad01e2213c3f18dbf17ca12fc676821919f234040b5880f0fda348c10e821b1d3a29d40798a4b148e2904522886917d610343228381009600cc53c800514fa1d5c0228a7f0b7a08740d0821b14ea03cc52588690c8a012c25f86e317d6126c10c8a2b15b6197448885c90f96156c5248071037e07140e382f112ee022412d857504820f241bf4033993209ec22e8db30286310c0bc818515ca0154187896b0066146c30787050fae00f419a405594f637dc03a404594f20014022821b043a030a022c1f314f900be540807f0e1900a654089fd0e9e291c488886f02b214dc2bb851f116e0112002ca7d195a29e40028a751222197403580970002303c35a80f119ca33b4368884f150225044ff805519f234040148c27013202546d58069101e38a4017809314f2303c35a8cad01e233946768d0113fe348c08640939cf63a740494099981e29d40ba8bf508fe0b7c09940939bee36ac3f6859f14f600145408df70c36291c6d5812d014e39a2017c06b00aa00a46df8a7914ea19740028a81148e0f6c60786b5195a03c44888097000233946768cf91a022504511875513fe2e8c6d586d100d2213c407809514f616947038df70c3638a45e885fd176619cc6918e9d0b3e31740868092805329e460786b5195a03c40028a7512221974035809700023394676805519f234045408941148e17b42e7887713fe170464c845d188600a469186f4805336ac0028a7512222a04523865d00d638a430d8941012a29ec6fb809714f200043aa8a23174617b42e788771d3a0f6c6568c0f0b82326422e8029181e1ad453c8cad01e21b440348ce5109e203c67689ff02ea1fb42cf8dbf0b4a381c5e885fd1766348c33d8092805339ec70385a50d6a03c4368806919ca213c4078ced13fe05d43f6859f1046015467c8c431a0204b44de802f00522e82049ce690139015653c8a75000a2a04035894114461d544888a470cba173c5d180970002025453d810f0342015453c88a7097e0f6c049405594f212fc026826100a9025e540886f0fa216f204aca8110c61f440e8409382de0e8c144406b94f20014035800103e629f2035ca7d000a2a045238a7500d629d448880051502291c32e8e2914f2303c35a8cad01e233946768a7f0342214467c8d010bfa01341ed8a7d03e60b9c4ff8dab0da201a4427880f1b7e1dc418e83030da629bc59a8df717a22ecc198867300e2167c64c845d02ea2f946438e9d1cd239f46d580a7012604e450840939c0e29ec2d289bd10461c2c2648e7d14fe029c0458e8d1d1e))) (q (q (ReplayFast.packedGroup 6 0x1543cc8009010e06841488ad90482059400681f716c612cc1ef818d072a0aa400b80a104b20c7c0268432801b00040d0829103aa074c4da896906060052003c00114fa0044029800b005e00c40048a7b010e0a44003800114fa01540088053001600bc0188a7b03420a4405d811d01520a04042807300960f14259800d0002048413680bb00da02a41418031010e0a941ef8bd114fe003c0268112801b2d8c0448643039e056c111849d006a034404889c8800f0dd4046800702c6031425384af15d20204120800d003e09f403184bd049a290c01f400f8fb60044029800b012a003c3c586ef12be1c140138b170b51001e003802a8047001c0114063800e01e2030c00700e90166003808a80a7001c0294039800e00e2017c007005d015e00380b480ab001c0f94049800e02ca01fc007014d00ee00380a48067001c04f4031800e256a014c007090d009e003809c8043001c04c4011800e1542006c007012d002e02b8007800e29ec038800114f210dc05c4007802200041818a790342001c0ad83db14f2013425f88a1017d001e1ed8e691c5229e401f840500b201c467280011a4601846d58dbf109e31745f28029054233e44c281a100220a7c1528045004237d40a8800b09c20c64026830313fe326425f800d0e5e30645e7803109ca29cc05f80070c8a335c1e180270e1600ec01985ee806329e402684bf1141008618c8a79009a01c41488303097e14740438031086e2cac1208063067e191405b82c5028e0dd403d84a70152290c545836907ae0082014c00100220c0c0068029007629e4026801507b60e240894029800229e40d0801106060aa41608413017d004653c84bf001a29f4008800d10b60f7448486048023004402688a1000224245398663011e19c433783c30a361e92008c00d10b629f40388a4b00220004484880b0c0a29cc18c808f114a19146288437192e0122006ce29001a36fc6d58d2300e2339402c8055080a213c62e8c6b005200040388a790d4237d421b80b8805301ac3858e69142214bc320802909c2001c53c83fb0145015601f8a78801b29e401f8a7d1016242453c89ff00d2348c5258cad00e2339464c840500aa016c613845d18221cd438b800d01720f0c21285a906e633e4493892103d626144d686d880d3000453c8a7d00e23394691803f034210144848069063229cc05c8645084a056c29382a919f201142d1808280d301c467280591a4629e401f84050a5e213c62e8dab0fda06840008e071cd229e40388e290172032c05584371bea01dc03440b7818e02dc0f64035806a0002014c0290159004617f801081970fec05c40ab800229cc18c80b90c8a086c013891b01560114603408d9152023205cc4bf000229cc02683db0e0e023c170831480d3172c05c4055995a015464c8a79195a27fc0344063870a023a01dca4b0e2900ce53c8009195a018c06580330075032e7038c07137900ce1878402801700cc5db800a817313844de870b000d02be734870b0902001e73d8a7f14fa39a430d8006815b37dc53d85a50015014621180ad015e090a025ca7b010e0a1c0b483c706c5011614881f918bd001e42e8051000e012c022408b80a6022c540405f8a3a017c540407f928a16aa006c1b3001901be004807e80c3213c29789a4800f001c0374059995a29e40048ce50871001e030800700b100ae0158a808047008c540405380a62a0201cc0391501012e003804a816b0a8c54040b387fe2a02053cb99150102963328a80813f295c540409d90ea2a0204cc8771501025e4a08a80812b1f6c3148788812715bc07c4007800229e4004800714e6023c53e87a5086e184c53d400794f2001c20982ff0b8501c60388000811b0a440d083070ab902265b1808880bb017453d408b912e079a00ac3db050900465238a4b1502004400a86450b8629e2044c643153d020e4ce890080ff339404140799502014c389407595021d540298863148e00ba011ca790012008a015c0b3001205cc05b8a7f00be0902004c0090001008e000802b010e291c3aa805300be008a015c5fd14fd008e25f801f8046007c00d829102c60684015824080bf01e40874053944629fc0298a7909c9014e5238a7d14f2288c2a48a2514fe0b9c0298075040a29ec03f870700bd020e4ff813680bf0f6c06640538106288c2a48a25081a014c4ed89d701120f6c53c8a7f05ce000403f870700be022c33584eb01362cb2045c211013502265118a7f14f21392041ca79081a288c53f82e70a92114c26182e7028a013418b83da8103008c00f8ccf033501fe53f84bb08162b3a03ecc2b00c900e6523803880ef36ac0964075944600045398a790f4a1c1c1ed807514fe0b9c026831480eb288c25c8a7e80e3002453c406b807a01aa037c47b149611aa035ca111c0e01aa01dcdab007501ae03581db1c0e37d453d89bd00fa04d44e5406b9bea04b45088df514f626f403e80ed0c3101a6644805a80c728a431d808280bb021c2fa8523020501465f7805080b7053c34189190de900ee269822e805300a45db803a80ab29e428c811680a33a54393404b9d3a0172022ce9d00c500ee40f80808067167c0404029903e2092002cc450d8d000e14987b080030004001803314ea1f1430b891714fa197412883ef01b50006019800114f1000e01480050432) (ReplayFast.packedGroup 4 0x7ec45f88a916c60174521813b07e5004e000801514f602ec25d808703420a440ea81d3056a26d4253864301fa017452183f30f42160c09d8969194603d408280128033000425d8a7b03420a9414f8089076606541e283b507e604ec02e40178a86010a00ac00103420a441ef83d516c6022414f8af6801f000453d808714fa01540088053001600bc018800700be29fc00685fd0a5a0f6c016400d80020684022815b044e030c00080bd1019001e0008a7d0022014c005802f006229ec0d08291000e00dc03e8123008201144da84a7095e056c1ed800d0002003c0058a7b010e00ac1ed80650082048c00d80190022035c25f8319066222841b8809b16ca047c340888b10f1003e0008037003a006c53d808705220d7404980df01c20052006c891115615ba003c3db0002001c00b800914f6003453e80550022014c005802f0062021c011852d06ea2dcc05d828317a2007c0078a7e8057244c441401f800229ec05d8073023203fc2b740178002002453d800d001629f402a801100a600bc018839d00920b1c08583db072a026c1b8819f008e123c66e400d800202c40b04007800229f402a801100a6002c017803114f6021c003839d00922e4416383630096160c08583c5001a056c1ed83950136023a006c0010022014c005802f0062)) (q (ReplayFast.packedGroup 3 0x1540088053001600bc002800707861e9c01d8946800f000427282ff0ade004a002c0010022014c6d5800919ca002c64c89ff15520fd40338007018219743358c1108fa348c16e8111000a01bc2b8805b0fda003453d8df7025a02b453e802f00aa00ec01e83c3001e004e00082910186008c5e983db0059003e71480ae801b018453e4007800e018453e400780020044029800b14f6021c53e802f00aa00c401080070cda017c087805914fe1034006800f0026067406140138002004453d800b00a6017c53f85250a46068411282270176005400c80170026049409380888027000400a8a7b017620ac00b801303ee) (ReplayFast.packedGroup 2 0x29e453e8001000a0044029800b005e0084013893900c229ec02b800714fe017c03f803b0052000c0198381004a0024002801100710026000804f001212fc1ed88a10226026c064805106e1001e002801100a6002c0178021004e0ae40d0806114f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008006000088040000000000000000810048090000420200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008006000088040000000000000000810048090000420200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008006000088040000000000000000810048090000420200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 58, 76, 79, 87, 90, 100, 107, 174, 183, 187, 205, 206, 219, 234] 0x40008006000088040000000000000000810048090000420200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
