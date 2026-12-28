import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2bf)) (leaf 0x1101bf)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439835) (leaf 0x128820))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x112a23)) (.fork (leaf 0x1d62b45588b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21e434865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623c45883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1b432863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422744d895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102a03) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x20238460881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2ec5983b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0xe619c32863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43284d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x14227c48821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215429815) (leaf 0x620bc1682b)) (.fork (leaf 0x1f22e45b899) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x14622c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2d459835) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1111a7) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1d432855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15a2744688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a899) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043f879) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x6a054)) (.fork (leaf 0x1762dc598a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1131d1)) (.fork (leaf 0x1021c436851) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da39462865)) (.fork (leaf 0x16625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de3b4758ab)) (.fork (leaf 0x17627c4d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10a177) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c456891) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e23c4580f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xba15426845)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2dc59837) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e2644b893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x202304588a1)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b45588d) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ba2744d88d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233448851)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239462865)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xee1cc33863)) (.fork (leaf 0x1762cc5583b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c63897)) (.fork (leaf 0x1ee1dc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1722d41c835)) (.fork (leaf 0x1822e45a899) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1722dc598a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842f821) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2b45282d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19a3144684d)) (.fork (leaf 0xda1ac2682d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xea1941a825)) (.fork (leaf 0x1822e45b899) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19422825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x2022043c861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ae35469893)) (.fork (leaf 0xee1d439863) (leaf 0x12681c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ca31452865)) (.fork (leaf 0x1a626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe619c31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43b839) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456831) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21a433865) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3945686d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13623445883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53837) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023045f8b1)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc32835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62ec5588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d61b435863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x15626c45883) (leaf 0x130830))) (.fork (.fork (leaf 0xe214426811) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ca1b432863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17a2744d895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x85)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3a472865)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354668c5)) (.fork (leaf 0xce19431823) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1762744d893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1da1b43284d) (leaf 0x123816))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x10e18d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f22e45b839) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be36c6585b)) (.fork (leaf 0x14624c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635469893)) (.fork (leaf 0xee1cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45689d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43584d) (leaf 0x122814))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f89d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2744a88d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b859)) (.fork (leaf 0x2022043f841) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c428831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea39462865)) (.fork (leaf 0x16625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822f45d89d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63b4758cb)) (.fork (leaf 0x17627c4d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e22c456891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023846c8a1)) (.fork (leaf 0x10d18f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c27847)) (.fork (leaf 0x17a2ec598ab) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be27c4d88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1922a444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda1341680d)) (.fork (leaf 0x16e2cc53837) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2644b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19631461883)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d432835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2444688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1a432845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e895) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646b859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5702e)) (.fork (leaf 0x1e62d4598a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x1021c437851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x1762ac4d83b) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10f1c5)) (.fork (leaf 0xe619431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227448821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f22e45a839) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f636c6585b)) (.fork (leaf 0x15224444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1722dc59837) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722a452889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1fa2f45689d) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca31461845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d88b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1822844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105603262))) (.fork (.fork (leaf 0x10c153) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be3746d85b)) (.fork (leaf 0x20220438841) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec59893) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x104147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10d1a7) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2ec5689d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e42c839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e470881)) (.fork (leaf 0x10e1b1) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x10f1cb)) (.fork (leaf 0xd219c32829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623445883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1da394668c5)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x63e)) (leaf 0x2023045f8b9)) (.fork (leaf 0xfa1742681d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1cc32855) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a23346584d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19623c45883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x13a26c4a88d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104a07) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5)) (.fork (leaf 0x16e2d459893) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233464851)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(finish h)⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431843) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1942682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc4c839) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d6334658c3)) (.fork (leaf 0xee19c31847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f63746d85b)) (.fork (leaf 0x18622c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1ea2d452835) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822f45a89d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10aa13) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1d432835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844f89d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043f861) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x79072)) (.fork (leaf 0x1762dc59893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea394628a5)) (.fork (leaf 0x1a625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae324638c3)) (.fork (leaf 0xd619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10c177) (leaf 0x12b826))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1822c456831) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e634c59873)) (.fork (leaf 0x16629451883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023846f8d1)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda19426845)) (.fork (leaf 0x17e2f45d83b) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19226444809) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2cc53897) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235462855)) (.fork (leaf 0xf21d432855) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x114a27)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2444688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b434865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744a88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc3783f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x5602c)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0x10c16f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239452865)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x2023c440871)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x10e1c5)) (.fork (leaf 0xd619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b897)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c4568a9) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0xee1bc33827) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f636c6985b)) (.fork (leaf 0x13224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842c851) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1da2b44682d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1da1b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c22844f899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x131832))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b839) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e334658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1141d9)) (.fork (leaf 0x2022043c841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae35469853)) (.fork (leaf 0xee1d439853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43a859) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023f470881)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xd219c32849) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15623445883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf21d439835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045c8b1)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1422644b889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e4748b9)) (.fork (leaf 0x17a2c4568ab) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61bc35863) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23746689d)) (.fork (leaf 0x19626c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0x1ca19431845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ba2744d895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d2394628a5)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac32863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1dc33837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x110a1f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0x123896))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422744c821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x10f18d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce19c31847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18624c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x18620c21803)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2d45689d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842f851) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1942a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2c45682d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b43582d) (leaf 0x122894))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14227c4e821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2f44e895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043e879) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea39452865)) (.fork (leaf 0x1a625c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43b859) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b448831) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124898))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629c51883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11018f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11e23445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b23544a855)) (.fork (leaf 0xf21d42a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2b45582d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a23346284d)) (.fork (leaf 0xe21b43584d) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1d436865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043f87d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x5b036)) (.fork (leaf 0x1e62d459893) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1121d1)) (.fork (leaf 0x1021c437831) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3b472865)) (.fork (leaf 0x12e25449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec5583b) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1111c5)) (.fork (leaf 0xe619431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1b62744d81b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae34c63897)) (.fork (leaf 0x104177) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622b454831) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19224444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x19222424809)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22a452889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2b44e83d) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c32863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc54839) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1a433847) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d459835) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1101a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2ec5683d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023c470881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3a472865)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec598ab) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623c45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1541a815)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea35469895)) (.fork (leaf 0xfa1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62ec568ab) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x37c3f8600bf1742d85703e) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 95 [96, 93, 91, 87, 127, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbae0d58b4c85d30e3c1c5893105cf2bb45a942e58a4613b2171c997133e2d7a170c52515fe2d3a16fc395072e0672049c09304190b765a78215173e084216cc2cb059b0e341c4819c85970bfc13042c987260e440ce42c386d60dc40d142b99fe6400a117c22f1c750ad61178e38856308bc71b42af845e38d2156c22f1c6507760ee8d4c855707746a542a983ba3522153c1dd1a8d0a960ee8d4483f707ec69f42a383f634f2150c1fb1a750a7e0fd8d38853b07ec69b41fd83fa348214dc1fd1a3d0a660fe8d1c852b07f468d429383fa3462148c00b1a2109fe10b8cbe84f3085c65e4277842e32ea13ac217197109ce0f68c9c8403080464642718402322a102c20518fd088e1028c7c83d331bc11181e918c109be1118c5c84db2d242d9426b968e0b6204bcb47012d02165a1808484d32bb4133c843141109861f883e084bf1a7434f8b5e84bb208450c89e084a3393c4228e50845f38bc0008e30845b069c5a6422b80a22d32114cb1d14a100e61978039066d089e5a5872517a61c8a104cc95192e020e0418b5083fb34540dc8d1683f734cc69a812d969a04b436c8b4e83d7353c6a881e782b22d320eecd41037a350a0eacd031a022e3c66c40e781ce33b2005c00b19fa33b40ec800b0416085c67e81d5195e32fc668800b042e07b467e81d519fe33946738cd9199a32f41138cac83b3330c5c68cc483ab33b46528b83194d002e11481dd042e33041058cb30412328c1008c9303fa07640f381eb03f6075400590011ffe308a005c00b186107560ea8c3e83f707ec62441eb83d6315a0f3c1e718cd07660ec8c7683fb07f464241dd842e082c0f68201040a335466b8cc5197e32bc6588ca7193e323463f822b03d2077462f8c6118b6313c07b8c4c845731bc3398c6a8453085c10581ed19d233ac66c822519a232fc6588227993a32545be8c96844b33646618b871989088e1118c4b036a3132111c1dd189d085e65a81bb196d082e0f68209194107b6105821703da07a40ee8c7118e631ac62f8c6118b6313c07a8c4c842f0814640420b8402323a104c209040a07f4641420984023242102cc79000631ea100cc87036e32220fec1d903da31d20ecc1e703b231920f3c1eb03ce31520f5c1fb03d6311a0fdc1fb03fa3ffc7fe8c2083fb002c61741fb83aa30f20f6c1d903d2318a0ecc1e703b2314a0f3c1eb03ce31120f5c1eb03da3ff47fd8c1e83db002c61641eb83aa30ea0f4c1d903ba31420ecc1e703b2310a0f3c1e703d23fec7fc8c1c83d3002c61541e783aa30e20eec1d9188207740f38ff71fea30620f3c00b184d07760ea8c3483b307640ee8ff91fee306a0eec00b1851076661b81d5968e30ca005cb43184900260048bd10015074e0048bcf0015073e0048bcd001507360048bcb001506fe0048bc50015001e0048baf001500160028b6f000d06f60028b6d000d06ee0028b6b000d000e0028b69000d00060008b67000506e60008b65000506de0008b63000506d60008b61000506965a48b4516b5068e5a38b4316b106865a28b4916ad06765a18b4716a9066e0058b41001106660058b3f001106560058b3d0011064e0058b3b0011064659b800a831f2ccc005418d965e002a0c5cb2b00150626594800a830f2c0c00541859526002a0c1ca8f0015060642b800682ff214c003417d90a2001a0bdc84b000d05e6423800682ef20440014175901e000a0b9c80d000505c6404800a82df2014005416d8dea001a0b5c6f3000d05a6378800682cf1bb400341658dd6001a0b1c6e9000d05863738006829f1b94003414d8dc6001a0a5c6b70005052635a8002828f1acc00141458d5e000a0a1c617000d050630a8006827f1844003413d8c1a001a09dc60b000d04e63038006826f175400141358ba6000a099c5d1000504c62e78002825f172c00341238b92001a08dc5c7000d045e2e28006822b170c00341138b82001a088c5bf000d04362de8006821716ec00341078b72001a082c587000503fe2c1800281f7160400140f98afa000a07bc579000503d62bb800281e7001c2ba800481e3001c2b9800481df001c2b8800481d7001c2b7800481c7001c2b6800481c3001c2b5800481bf000c2b4800081bb000c2b3800081b7000c2b2800081b3000c2b1800081af000c2b080008187000c2af8000817f00242ae800a817b151c00440b38a7a0022058c53b001102be29c8008815b14dc00440ab8a6a0022054c4d50011029e2698008814b105400440a385da0012050c2eb0009026e174800481330b8c002408f85c20012046c2b10001022e157800081130ab4000407585520002039c29f001101c609c800480db04dc002406b826a0012034c1330009019e098800480cb04bc002406381f60002030c0f90001017e07b800080bb02cc002405b815e001202cc0ad0009015e055800480ab02a4002404d814e0012025c0a50009011e0508004808b01b4000404180d6000201fc065000900ee03080048073017c002403580ba0012018c059000900ae02b800480530154002402780560002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x153625a8009081215322a2c24f174a094a24ac3f703a612542a244f389e62d4a0a4c149169502d60dd80b48b7713cc5a944ed89da2d4a2dcc785169d16ce3c08b4e800f001c40545ab8e4e2d2a1d6c3ad16a1169e00088128b4b073454a41cf839e2c2a2d1c00510b116860e98544812b18145a38094812f181404b459580020aca2c5c0030b9916260dc80fc87570eac5a843af875e2d421d8c3b116a10ed61da8b50883b06fc20e43b387662d422c3c1bd0ded16160db806e805b06d401641ad835a2d32179c00505e506a60d48b4c8b0706e435c420f841e2d3a108c211169d084e1098b4e8b031c8c5a5457f8e3a2d2a2bec725169515ee38f8b4a8af3074c598457795722d4a2bacabd16a515ce0048b388ac72ad45a944ef957e2d4a14ccab716a509de2778b52840b06dc2ed41d98012153205dc2990176342c68086971a0502ee2b1827719da076413b8ced0ac602ec1028cdf198e09d429b820904e2088c2a7826f18b22dcc62d41d999b233740ec82048177330c05d8cc48ae33bcc2518ef4819b071c5ae40c9819a03240ce456f969a054c092822c8adb16742074085810602122b5c42b033915a6004854c8acf295c6038a508a9f153c636427784ee33d229ec53d1f8d159629e8fc48ac709dc67b42098412326229bc5371951158653d8a56834f03440d3455f9f422a147d1455d9d420dcc75141a7836e0e340d3455b9baa1e546eb45599c2a085c70945579bc637946ea8dd71b922eac6e045559d4222dc75145538efe2d3a2a8c33716e20cca206ca670a5d06be0d78b4c87d72b2c5628b5e85cb0f945dc83de85230b945a9428787d609e620283e684e72d3c3018318844b1bec38081a0842f0a1c3fe8b4e8417102c20681fd8c061a020fdc3c116a107b63818705034107760da858881cf1b3c5a5400b8aa2154c0ee81fb040234c40fe827904e6002c0f6820b042e34446808d13198608940738cc51a06190464b40e7993a32c40738cc51a06199c65340e7997e32b465e8cd319ca039c67c427384e6333414881d519c109e614881d504f2339467d800b1a25154e0f58d5a8aa335b46ae429b83d63562100c29b0aa209dc67d820104f2339a2a8cd0f04ee33d46768d0d1a062e4468042778402338c6708225040b07a4664420183d209cc66741e984ee15442a98201040a153c0f445538412326a2a8c5371955153e5a68c6b00a631a22a5ce21000e388a2a4ce5d000a397a2a3ce6b060639b22a1cf2d135a3cba29fcb4b1f2e29e47cc453d9f8613dc7e0453b9fc6074c7f2427f9fd600247f6427984e6334c13f8537041632ba139c2790a760824139453b8a6e32b229cc21d03ea01fc5a8420d841a2d3a11fcdd5047e375a29bcca50c0a329a0d5cd011a061ab435381a4834f01ec0374067969a069c03381aa8a6b0afc1d6452f94ae302452945258bce1d92289ca6714a9143630e85910b11142e09686050efa0832284c61b0c3a0682280c85d14ca295210ac215169d13fe02e805903e513c62788b5289fb2d4c5768ab489f71c845a544f795a214245a941398d0a04e4274c69103491396067840b07c5138e3ef8b4a89c302640d144df891e12545ae44dd90d621c40d044db887a10ec0ce44d7935a0d9a26ac8c31192069209cc68502721a02269c2c30661134649d84631261133e10d8212899b08341088069099708740d144c98d521aac5af44bd9436285c50a8a19034a1a8c3528b5e89773de450e8f7a896f29944318a5289571cd43988b5e89531ccc39c8b5e894f019c0d1432791ee0c9a252c62112e5128e4ab89510349127e28b83ac89332e6c0d64497869e2ad2249cd8b1b3d12066ea82211bad11fe57688ef108211f649d8bdf126904d62ff813505d911ee099814703410d6e49d8be112710ca62ee8328829305241ad44798df211de36186b888bb230422e446f95da282a235cfab039a3eb2231c13b0655117e140824c88bb1a544db43a790862bb41d342578fba0a0412b434b8fba0d2a22dc9a105d9115e1f18bc107bd11567628eda88a33cec0df8f3c887f3f3421f444f978613ca226c42709dd112e25c8360888323a447983de87070e0c7eb443f87063f5220dca17142a2d7a20cc6210cb9105e2028b5c882b2ba45718b5e882320ec19c440f8fba187c32e440396961f74201440795de1b5450444038dfe05921fdcb1715d21fe459c416596961c840b2871e87e71bfc58f8a5687df191c3278686870f2bb41c343bb8c36176a1d4c4b906c50cfe19f837906960d221d3c34f12610e9628384f08747141c278439d95da0bb40bd813f03490e6e5a684b905d50e1e4218930870b254c5af43839fa2073c7e943818eba1d6c0d0434f91e20d3a1bfcb1516710df63408be30d050dee3ac875703410de63ee861f0cb50dde37f8a5686eb189c32d433f92fe0cfa1adc1450e3d0d3e47781a0836306c45a6434d969e1e245fb878086971fbc12743498cb62f8c32c426b908a09aa12bc7ef04ad0d0e0a081a4867f26545a8838b07c10cee0be81a4867324e460a8932865706040d2432991ee1d6431385da864f23d40d0432396961f7437f831f96961674536871e863b0bec17a819c86372d3409584b3045905ee498817b126d0c665a78af10efd0c465a7811f04290bc60dc86c10df61ae2177c84112610bb649c8c05126d) (ReplayFast.packedGroup 6 0x1d7e6ea879f1bad14466b985c68447128428885a083d33b4c7738efc83ab07a40ea82228e7b3a0474a47359b0a1cbc6c347298bfe0682363cb4b0d8e1cbc2be47279eba3db2392c83b03491c8e6d58db28b7337543d18dd682c316e40b085528e4329b452944c389862d32185c30b060a067238fc93b027624c235dc6bb0b051c76578860304e605842dc471b9dd63c0238cce3d058e38fa38bc15704990b5e16b85948e230fd41f041158af604542be470f844a294a37bcf610deb3dc47c046f382ae2d32378c1fb03451bbe326854307061794137843f05451bb61458b5c8dd70f945de83e08dd336cc6e446e78e6e15fa1a1c603126e05ec1a186868dcb00040d046e38bc208122c7c58f03b91b863458bdf0d091b7e2cc86910cc11b7634785f90d0d1b6e5a986d98a0e09da367c5ff04091ae628d8b5c8d6f1a3c2f3865e8d4b1a6c35242c7858e2d4208dc9e30d36044c08d857e841f083c5cd82108d6b164c0ee46b396be106c53889e08d63205441885a68d5f0a0412c41438dfa1be40d040078282050c00346ad884a108c0ce46ab824e1622354c33117660cd2353c6f908ed1a964f289e310421b2c0d2417f93c605fc4ee46a39032169a350c7d70d3f1bfc3e9469d81fa067234dca191436069224ccb4d09320baa34cc50709ee0a62346c6ff14ce296a2b5c4290ad519fe15d85948cfb2d4c28384f08cf32d44283807b07590e961d28b528cef0afc2ca466f824a1622334c439086e0672333c42f0ccb140c27a440d8dfe1032187c63104090c36186830f033919662008b508cab3d647b742af9e9a3c8c15746539df23c32327cecf1dd117ce7678ee28bb73a9c75e45d984a23a422ebce7d1d21152e73e8e968a8f152c2a345d59bb637ba2e9cddb1be9174622e8dc48b9b36bc6e245cb9b5e372a152c2a51b3d17266b18d7c83d707ac6bb45c79ac635da2dbc2ad0bb63bea156c2ad0bb23b92156c2ad0bae3b42156c29f0baa3afa14fc2710ba63aa2138c2510ba23a4a128c25104e20a7c1568e4484a3094473f42718a9e09c42e68e068a9f15042e58df08a8314fc2e48ddc8a7f11742e38dc688bb11742a78db088bb0a9429f8da0854b0a741528d8c853b07ac14e8d7883d70a4c0f58d64837f261c0df845c877723c42f081b70e9e17fc1dd4329836e17cc194447983721d6c23c453d9516234229dcb01105d14de593880088272c9c2db42ab964a20aa14bcb250e79027e14b809e813b104c04e40878a82021a0f4c1e90555088e0f48cf1044614ec684429383d20a4c29b8cf288d711ac29e45e38bc614f22f4c46b0bd119362f185e88c973ddc7c346499eea3e1a323cf771f0919167ba8f848c873d547b346419eaa3d9231fcf19056918de7788f068c4b3bbc78346199de23c1230bceef1e0918567628edc8c273b1c76d46119d3a3aca307ce9f1d65183674f8eb48c170aa474445498a923a22117cdfb045d18266fe822e8b9f37f42e746079ba6379a2fdcdd11bcd17be6e98de88bdb369c6dd400b80163662155ccf1052507a615581e919950aae6638cde84ff3f6c13f42a39fb209fa14dcfdb1fbd09be7ec8fde817702ec6c0400b8176002c6c1420184de359a05dc5ed05360aac15180bb040234ba2f6c26f1ad517ae1378d6884ff3f7413f43839f9e0e0a29ecfbf0a7917a67de853c8acb3eec2b245e59f721592235cf9508d5178e7c9846a8a1b3e4428645439f1e1432270cf8b09c10ad679582b485633ca415844519e4e11442a18f3488a311447a145db9dc2176676685d79d76175675285d39d1e17461288e7a8553392c15445499c9a0aa2153ce49054d0a8672382a08a8f390c14f4251855a151c2a48e4104a2394a2a4c5491cc1151e2a38e6e845f383c11745cf9c2208ba14ace0d05291566705829484eb382413a454b9c0a09c2156c5cd055a152c70185591c2d152e2a58e248b9b37b42e5cdd90b93370c2e3cdad0a9f367429fcd89054b35d414ec1eb1ac10a4e683822283d714ec0f582a5053a349c682829283d707ac6a9453b99de14de6638cda8413316c10442b998b2082213fc2b904fe14ec7f4427f84fe3fc215cc2b90a6e14ec7f3453784fe3fba235c46b1f5214fc7cf446b88d63eca286c50d1f4e14fc7ce450d88d63ec2270c4e11f4a14fc7cd44e188d63eba15ac2b50a863ce215ac4511e8d0ac615885431e6d0ac62288f44855f0abc2a18f32855f11447a042a985520abc1288e5a855f152473442a98a8e39da153c2a70552094472c42a98a92399a153c5471ce90a8615082a704a2395a153c5491cc90a862a38e72853f0a7c15082511ca90a862a48e62853f151c738422f845e0a7c2ac8e1e853f152c7164295856a0a542ac8e1c852b152c7154275856209d42ac8e1a84eb152c7144271855e09c42ac8e1884e3152c713426f84de0aa405d8d2b054109be0f58d568447088c153829f052a34a2111c1eb1aa9082613a8537041209c4111826f0a9d0ace00083370072138415944cd844a13740d085af0a19074e2668b4e81fb06e40a9812501f901de0e98b0d166101be0db807700dd13062608a56899f06d42864477837211da264cb4f023e133a25eca15142e132425e45c580020af421182b28b8706e40a8812701f90dfe004837e8b8306dc1dd43fb80120fea2dfca6114f629522dec2170ffd))) (q (q (ReplayFast.packedGroup 6 0x1f8c5a945cf82a6173a37cc71d169d0c1e18389288d83037c3a046ab886e22aa319c8eb0c651a8e47a86a28be310d4355422387fa088a2efc7470d821be42c1430f8e9217c42ef830e928f13dc54f84f090530b1c5a288288f7f1efc6c345c98bd617224a2c523169d250e43b88750341250657684ee8943128424e8b5c927f26b418483e6927b10cc21a819c92732d4c26d82769257034c1f0492988661dda493cf150561248e069866892430554016c04f0059247e132825b16b9247608386608cef19dc0ce491b8cca034c375491981a6067248bcb530dd609dc0698666922b16742cf832e922710241f340e5818a0392488c69b0d96277a487cb4b0b222092486c6c50b05242e5a78281024a0852484ca191076282a483ca8304d124163a081a08ccf10b4217819c8ccb1994333842d0339240e20583e89203072c0e28b5c8e83036c06b874105e123fe06380cb033923f631f86408f5f1ebc5a848fb80a62d32023c047009607d23fec87710ea1ff247cca830d19239677e88e3903a3c44228420f804200645a784cb0122083a470cd850952361a46fcd850396361a02dc05900ba07d202ac05500b607d246ec02100322d3c14181d291b7197c5e9866091b31bfc3ee87fd0fa5235e3fb87d28ffb1d4c3a881a082d705ac0d247af9de60f1c77a464b9eae3d747b9864b0c9a0e0c3d7843f0bca1ff42a148d5902a169a469c10d034923467508bbf1d45194e32982ae912b2d340ab88948c5f0fc45a840b78c5e33140ea8ced100a02dc66c829284cf2a0c13348ad8c4e17843a188ac91972d2c2ce87ef0af5232605181a2918b07c402b81f691872d3c6df855b118337246ef47eb969616743f546f790361bda45fc8750b4d132e10d84ca917b0e2c28384f491771b244ee48b9818a201a279cb530a4613ca45bcb4f0f2e05841a148b391ce23ac0d048ad91d6180410248ab872222a615d82f50eed229656788008aaf37942ab8dbf1b91228e34d8a0e913f16440ee475f8ebe16e40d2489d8cb225fc196433186662ec4198489990363d8244ac4b90459224e5d883b09123181449846ab82a61aaa443c99d126122063fb855290f32d3402484b906c200fc1cd48738fba2d2a42ac8550345216e00181a290b3277c5f389e490af0b0c19b44d385f2134a42ac0030349214e42085a690a32b3c560484f858e0eb2351c8610d452136146822c90972bb4560484987620ed403d82bb0339211e03f83b0906f0fd41c786ea8c6718cc367483195de158a274c68f09d120be1628491065d20ae3428bdd0d1101b60f8806d03e9209e1608336823b040408e8588904b2d2c3668a670af511365a985030899208e311865e8cfb2d4c411843d0cf9208e5a985070b7519f6164867c8f6314143ba432d865a2eec19a46ef8a0e0eb22afc55f0ddd178e2af85e28c7f1ec431f42af9e921ec415744e18abe1382228c7b108a117ae15c85ea8a8f1c642a3425185721c6410482511d2d0a8638c82a08a830ae410485411be90a9e38c82a68c171c6430542018572080205dc2b9017509c615c8719041209c22ecc20905721c642ec45d1857208242e8453f8572082429f42ad84121c6415c82ac853f082415c8719053e3af20f5c209057207aa2a7c2b90412153a40fc209057215046f742a585720824152429d8572082414e42938572082414941d5857208240ea445d8572082422e8dca8bdb002c2f6464d8abe1932235c55f08d517a62af85e88a1b157c28645438abe150a321cf490c8519067a4864085631ec415842b58f623c6c15a481d9e923d4240dcf491ea5205e4c98578825304a42c4481382a205540ce48118256084a0aec15d02be0672407c4811bc5203652e8a6316bd10763ef841d16b9173e2598127045916ae5a585ab17ce13ea2a4cdd5047a375a14ac7190f623d242af8b4f1b8212042e68ddf0ba637e414a85cf054e152474286111d32115475786171d8618fc76b86411dd61914780864d1e2a0e0c15887af1ea610fc7b085e51ee23e042a1480b85fa0c040ce480996a61d545788562900f098c2a248059a061a5c68048039986188c66248018d36278a3ffc157050209523fec4bb1f011fc65a585910fd71f9c2bd47e984120ae46b982a48fc72c7427747df86da0dbc5ae47db85860b4c1b3458d8b5216340ee452d95da14b23e8cb4d05021f3609581ae8f87157475747bf9b0a1ccc5a547bd8aba3aaa3ddc3830bca10fc3d747b794da1c3a0c2c183030a283a3dac0c504c615123d4ca6514b1002e15c8d5d0f52002a15ccd2301ce3492104cb4b0412167c15c47b19e3e100478e47af9fc209fa3d4c201017517f631985fd04091e9e258848c8f4b031438847a382fa05e449c47a182ae056452942f183421b5c178479b82fa05e449d47999696068411286c1022903de07b80f50d011e5e343810b0d011e565a98af10aed1b7e34885990dbe1e4e5ec865c8f1f1a4c34a8b5e8bef1a3c2fb868a8f1b06942d6813880871a3c2fb8686805f00bc021802c8f1312cc24645c18bfa17023c3c84314251e160ab8783851209323c0cb4b0b3a29b4112816480ef29a403b477f857e1dda3becb4d009e2d3425f812b02aa08b23bbc2d50b2910062008b5086fb180c1be47758a4613d238bc2810e2d1db6302820c8ed72bc43b4c60312611d9e6c281c91b0d) (ReplayFast.packedGroup 6 0x4164d089ad07c5021e7c4808511e613ac043864109ee23ec2458745000e0234244848707a6033c455897d00c2018c0d6822d131a09041b080a983ee231403882c2810f02144798f89000e014c2d388fb09162d2c0468bf7090e2c345268a3714822c5404380cf115625f42158063141228440d6822d0fc62d343b98a17138e0cec113899b0951021e7c4848b090a1224042805311e6001c2d38a4d146e021c1638755169623cc5fb89ad07a60f24498835b0f36093c48a813b0fde13ec0b288d2810f2c744c783e280a7001c054884511f6001c7c48489090e20fc1ae400796960dec0da808511e602342758bf71f120d04022819d086a033c3118603000e292c52280ff010e190441d8ac70c56283c31787fb13560dfa003c7591f12122c2438085044a0d04046837b036a01140ce806314ce10d4311810511e62fdc244858d08662d34029826b112a06b442282170ed611f44d5899b000e0d047c4848b090e02143ac8225011a0dec0da8045033a018c4798489020a10cc13588450ed6266c4d5862309d6290453d8641158e2b0c1a68b5e800f296c5088b0d0d36285c20d84a90fca001a317c6030b6212f420d899b105518ae36a876f131116c63fa86930d151106115822c869b2d342c887e503ba014c0d684a90b550d060828f89091211043aa8f890916093c3f7824d020a0dec5fb875909122d444ce8456820b02141e98b4b0eb208941bd80850eaa2fdc3ab8f890916093412782170fde16445a68f890f0a1c5c28489ad11e6180c0bd868709d21a4c34a8b4b1f121b540b2834d14c229ac519879d06fe2d7a054c9ad11de21043b54085810a02a4420837a81ef04342d540a98c3a02144228f890eb21224243862b1322180c0da80d9010a3e2424587550eb226b407b80d112fa15ac41d8b4d067609543f78b4b14ce08942c880a902ca03fc1a040a9935a03dc4c880851f12210c202840910760f2c30180d9108a122c3ac8489090e299c11285910b1a133c2d88363169a1d544c281050fde09040b28895073613a403180a90cc622ac48f8b51010601d428783ac820b09543ff82170086069436a86c9020a0d32315c26b0c563e24244887707ce0fc45a8462b969610ce06c8966868313a4415433b97ee3e2410b828100861e5c343869b034a1b54451834d146629ec54081670f3a278c16dcac70f1d04160b4822681ef26443018f8909161d545fb824d049e085c3f7837d01ee1e5c5a580fb14ce05941a188e905962d42042cf89091218bc0428429085622ac4ca82da810b18bc08282db020a0214317837b1f122fdc2448487019e25f4311808704d60cec3b78a091696291c267433b9f12121c244862f06f6021408280cf04d6188c4be80871316291c2678b4a85b72644387426b8b6216bc1ae41058c5e0dec7c48bf7091226b408280750866265406786230796180c19c892912ae021c16d876f1412282c5a58a4704d50b6e3cb84a30d361b54505426b8b1a1a6a043cbf71f12291419d876f1411021631780891f1212241bd8105010a18ac31183de810b0dec0da8089020a1a8c04c8f8909161d543a28985090e264438780d112fa22ac26d826b00c2018c16d80870682085c120899f0b6216a40d6803f010a2fdc3a28f89091206ec462869b09ee2844520864111d2268c5a84085834601c40fb81f916fe02121a0c341045918be4778f890ed6268449f862e93470fc41f3499f9f120cec4c58a47099e2d2a387c37b1f12122c3aa8bf70eb21224126824f07be11043f7870e93233e243aa80cf0f0a2d32351cf8909161d545fb875909121a8c1bd8105133e1a8c7c480cf12fa188c5a5837b036a2fdc3ac87571f1212242438225099a0d842d884cf148a2644504499f849a093c1ef84410fde267638787851699265e2d885af06c10cee7c48a4501fe262a082c37b0eaa2fdc7c4848b0676291408280ff0416085c3b7824d12fa282219dc9ad06f63e242458bf70eb212242438995019e25f431188ab00c6180c3b583391542265c4ce82170f2e1a6c5088a0b14661b5419d89e4933b3e24243848b16962d34116822500a6133a4cbc0430d1e085c41585b1045926564ca88e916a20fc41f04995935a1daa351c75711de1a8c4d6876a8d473e2424484850d46263a4c8c76f1315263e1f88b508d4703641f38327117e1a8c1638336931b2fdc41f8a83080e282450887730ede28644c584e917ae1a1a1fbc3f716b9262e5fb8407141228443b98a19131313a4345498584c60314127498387e20f9a4bec433086a22aa4bdc1f716fe07e24bcc1bd09d125de067878492cf0894267495d9baa08e46eb492996a20ecc5bf83b4923321d443b837a8e1f18ac5a582250b2221dc10b858d13420d0c53381648c0f299c38745ef8c0e17bc6ea8dd71b9a37045d58dbe90372b3c4ee464390ee294a09ec65d027a196a0c3c9dd030e2782320cb5305322fdc27741238212170a088c12302221a2231fc63f0c850ad615a864285430ad4320427584ea0a8205dc0bb1b29190e40d86429223206c7b142a988a23be478942a7854e1c641548e8a91ab0a9c743481d854e3a12228c45110390ac678b82b09157034448c44c7898e2d32294caff0a522d3a3f7c7ef1695138e0a184e30fa520d607189108fc720d446a477f84c603140ab86ae8e830c141c4877e8e3b)) (q (ReplayFast.packedGroup 6 0x2a4a59bceab160e3b4a3dec7bd160d2cd620a8ac095b308e4002875e918736d46df88c31b922b6237acdf304e9153e2a785468abf191444c86f50abd1e0e067878296672ccc5418bef0f512cce5418500943b3de450e8f7a8d7b2c7c346462b8c5606842d781dc8bb71af43698a208bb317642ae85da9663175c2ed45c186f61702597c09103452cb657786129657039c2bd4b29965206820bac75502e92ca60da84cc964f2d2c2ce8a6d02c92c9648f8258962f09ec12d8254961f2d2c50d86c9141a053c11341138226197a3ddc50d0f752c2e092819c9613299442e8a5a8f7b3a347418e950f792bde4d585728f1b010c3c64ae38432085255ec0e301de1b2c40042399baa08e46eb4abb97be1a2a36ccb5307161b62401c1bb03491d0e11e8ae30cbd1c663a28aef0aed1c4646d8b4a8c272bdc0d045e58b5e1ad22dbc7430b8111462f2843e85732aec55e8612855f2aec6cd880308a1082655d88031b361c44157871904120ae42db8f0c8c972af4325429595762af414a47e99b36200c3f4455f957a157a2edcabb0bb509466cd88030e2209422a0c8031b36150230acabb0c29115655d84548bb3200c6cd85d88ba3200c6cd85d08a7f200c6cd853e855b2aec6cd88030e220ab20f5c80303d5153e4018d9b0a9d207e4018d9b103d0a964018d9b05490a76401829c83ab200c0ea44939b36124a22ecd9b100611722f6cd9b0bd9002e6cd800b1b4e36f21c1cabd070510fe55e843e960f2aec7604b059b363692581cd9b1b452c0655d8ec295ff2c7c3ad875d09ba07b452d4af78dae282257ac84314212bae1f08b8b07cd0f7e20580cf07bd2b8e200832e95c32c8c31687d2853f187c4d486dd0f1909c66cd8abb100609c42ed88d1053d1eee55e85e90f752b7e2408dbe95b7051c4ee4ad99bc236ac2e64ad594ce1bfc52944c38d8a206a114c4c3096608a2569cd9b100635741524235846a2d722c7c5a90b1d174e2e9827495a31e745294acd91f608b24dec10913792b265338a26957f299452946a18fee1cfc35048d191a23a3255ecfc915f63f2a55dceb716a20e3c75c45579b9e155a55ccb53163e15d211ec65f17aa198a11cc23d0472068a407cb4f1b8237344074ab796a6140c1c58276889b2d4c1c5844c956b1a1432881dc946b2d4c51a84ec93ef3db477e89f690df22647b8486990d221bc0d04aab81e203ac34d4a9594322792549c5d50a8d2a462cf8b4a951f0b1419b4a8d8996068c03f81f89517286442c48c19b5612046d988c0950f102c05c83e2950b24d460989328b4f068445985a694fb042407e4a7989720c241ae4a73900633b4402829c94e3132c10a429390060a4a4dacdb51b9226d2537c81d1d3129ae3e58dea94d3218c43381a094bf020c0f84a3994ca279251acbc709e128c63a38749034128b616182330fbd0a4e4028292945726b430183389453055c3574a2794ae302c52a4a25842e1f041264a2386f60e044e88b4e94431c0c2c14a0d941a301450743f787da0fda50fc4f7169e281e26581f6940b09d46ef8df293ff01c40d149fb80c608324fbc8e31eb927d64fa856280b30eb402c83b488a31c4422882b90e3208242db8f1284eb1c4413a45478e22151a2acc7110ab118263888608845f1c4411742718e2209c22ecc7110bb10a7e388829e93eb2fcc27749f395861e3a4f8c62112fe25ca4efc6cb09d1276e255857e87ff0ffc5a849d98ad61244246497192e203541f049d1850209324e6c2e104cd0106020820c939701a40d146f791f608b2309ce811d3627243068ec30c263b5c30b8eeb11fa3c0432289270dee157a4e4ce9b0f85271e5a98b2111d2158a4dfc61f0fb21f4a391cde30aae156c39149bd8a2e07c24ddc4f7159e07c24dbcd850e6e361a4dac4811bbd05ae08a816b0af926ce00281a49363086c0fb49a391b6197404187ef00d9267e59083811095237604888dc933b0b0c1d44995843e08645ae4991802e004416f498f82b2117a4c6c1bd0585262e1b38b7706c526263a6874f0341135675084d51d45260e25f805106b9259e36b8582927f08945a548d3898e120c52b483f96a623cc2b147e389ee140c2ba479d94ce2d2a3b9cb4d0502055c18d47119c021fbc6ff40bb817635cc6bd470f8c521ad2351c38b0e211a7e27b83b080e707c403981f28c83180c3cb42d185a21652318cb4b0fae2092317cb5305921b62315c6310c6a0682245c05108160d7221ac1a3099601fc1e4c05500b6011c05a403b94b22fb4528403987e20b1401c402b805600ec0d443858cce16221bfc2f713050d3657a857286831fdc30f868682eb2c7c3fb861f0d3d023658f81ed0fee021630f87d280a723bc17740079f12122c3a2800700a621d404288f309d6292c32084f70eb21d5c26e8175148a02345fb8489090e2b1c5a88bc109ca1dac4d589ad07c622ac4be862300c2018c5088b4d0c5e23ec116844b035a090405440f79696165c07b433b92960e12043c9ad0ed5014e4c7800710823e2402980870c460214479848907c626b43b540878c42014e0038841010a23cc00385a700a613ac3aa8bf706763e24245875500a612244be824d131e085c043878516990cee19d8f89169a25dc2d386030c5628245058a411382190219dc17d08fd021e082837c80a7021c7c4808511e6014c244898f0ed6) (ReplayFast.packedGroup 6 0x30e6283806c986f2d2c2cb85810af61fb42554be7963a09da49ac93717ce24d261ac94d12aa2d7a619c81910a517f63ac85fc986303145cb4c2f84123b2a616c45d0de921463a58850985729fc1514c29842e2d3425c806717aa0b0c5e28a0a96cf0f1426f41d3875e0eb405081a3003201340e9481b93420bba253c03f094d0176366881a80af015c02e432f875a0cbc0418b66984f2b3c5f2c8e910952ede5a684b900a22f92115c4c704560d74564cbb706bd0ede03f805b076d224e0ce831d005b204c01643af96a2224c1d7405d96a201744498ac8968f36cc4078dcf0e452b2602e8057075d230e0f38ac88387070c5a643e5935a26841f2445d852617ac6bd8b471b6a1174461827481730fd405c4c2594ce294a611c2c11251308634d825f0b5a1a125b6c78f0cb92d5e29f8b6c903f370440f45f58bea08122c2c00d059201ec2c24ae393422d5a3b3cd851b0e2d343b38ae28423139c108483196a61d54418482f87e220ba60fc7550ac53076073832298372d4c58e88e909f912964bf88e9094930665a98aed138d304e1128a5a9823072427d4b399156274203bc7e1158e01da56fc38b107d124e6d58b4f1b82120459c4275852617ac6bd8b470b8e124c42f8dab0a7e09d456f85d2981f0b842918b4f0c060d0a606c9ad08161b72604ca7b15021e3a603c6c705d515a620485210ad130161b0809906b92f5610b8bd4980726545a746a18c721a82600c9a10685125628a849497ff13a446d4bfb8a3a084a5fbc4550c2d2fd62388f6897e32d3c28d821f042108c61b5837104610d0e3cb834297db047c0d141b3838e06ca5f5c735136e0692376c7d70d9a15f211bc27b0dd908c611b823097cf211426b4be5851a15ba5f1c6c302292f86422884309152f763ef84df066d05ae0b589e28d1b250c3464bdb806a134a03ec4cb00fa068a5ecca8315fd1a0e3448be50d0502163ee808497af055c2464ae38386068a049c28d0125153602483608a4f299c4ee427d84fa2b8a1c2c527051e1532081c10302320e125dfca6114b50da60d182c300920da20adc15b177d2f56096822c846f08ec11b81a28a2314446ae48f9964623e25e9c51b09bd2f4628f851909bd2f3e3648a1b13c12f36591894312e52f2e2c8837887931b24274409b88120f8a047c08f01360d8a03ec07d079105b60b1816d0b652f262ff893091f321b447c425f942a285c12f4bc791f601443404bc5908a210c1b14bc3908a26725e0cb4f0a4604ac1064811969e148c40845118b92144458141fd8fee07f235dc6d30d752efe0a9819c8f23377c2ac45258f221492440cb4f15f222025ddc2d7142116662cc86910cb92dae0f68b6a97731b5c5074bb596a61d545778ab897673abc30a4bb19526156c11f4baf8f3a27722e8c23f0ba22eba2aac5551cf12ebe2ad8a92975b06e44554b578c0624da516ce8d0aba2d5a2f2c2cd14590c1610b824c85370c142f242398ebe000c11c427f853609fa5d5c937180224d25d4c7d915c12e9e4d48b8696db174c5b68274974b3bf41584ba39156117a5d0c4e90479240e3ea865e817302e44814af591aa3a6235fceff05610e8e57682e10745157e47e855e8b071afc2c142a395da2bd2137c26f05452e7636c8bc907452e6e5e4827697330bdc4814b8b83aa171a5aaceaf16092c0676f85f2945b0fc457543a387160e8a3a8c507010207d2368c7510d7e1b4451049f78e7e26fa42fcdab1b66172c5aa44f388421414279423f9b5614fc5498adf103d08c651682310fbd08d66ea8dd7047e08d2304c9f71efd0ae676f82b88bcb0e543bb438580260e122e0c0dd018617020bac7dd02e9176e3a385da884b217c30e85e48247109409142a78c120a9a117c22f054d182e304860a870708bc305429b87060a6a137c38304dd1856580861496e32c0476c4b0596023b5a05dc0bb160915666fc855896073644581499f91d2267a5b1cb6316a527365c58b528e331c645a948d38a462732219c0c3086520d607788348a5b14b45a9487b860621ea2dbc5e10b6d1d063ce88d28847108c3a045cf8b9e2d324dac7510dae1a9a136c8fb04d9230e5b888c28bab26d446145478baa151a440c6d711012e5e1c583f50dd522065a7860311012e5650d86d314192e4e2828276859f0b3c2ca481f903e151a5c8cb2310da29425c7cddf0ba52dc65b889b4971b3b7c77345418716098213ac54104e92e2e28182c904ed2e2634d8a10970f180c57c80430d0e1e5c34d8a0d14221b5441d84e8970b0fd416686ea957713a455d813897073bac47e8b819e02157e4938f691eae12ec2af4b7d8926172a5bdc2f709c917562e884810ba92dde1c5837e894b2c7443289a109492dd60b184e8960f3ab45834b7394ca1c0c5348b4096e32db46ef4b6f825206725b6c55b1b812d865b085468dcb1b944554839943220e45084b6b964621b45284b6992223dc25b3ca910cb52d963f7866296c7199c55b4b61967a17525adce791d1a15745984b598b5a20aa089c1130cb52d5e74a8b4296ab230c2408dde83d33aac1588b0703d12d266fb8558919300fc4644b479b1e2c0a5a2c36b104d2d0e7558b0684bf097c34d42f386d60bca5a0ca5517de2962599c85d166503a666c80e914e52cfe2498db4967b124c2e6456589c210fe2b2843e96773a0c74a4b398b9a)))) (q (q (ReplayFast.packedGroup 6 0x10ca0eecb4d1f1212e40ab88950dee0d4c1a281dd0cfe219c24283368a1f2d347c484b901aa0a040ab80d1036a22ac34e81250ade121437b8345066e219c0ee44cf9696299c47788f1044a0cb40d08b4d11d23e2417f8b5107e2001c5a788f305820aec2c884b90a1e001c5a78b51057623bc478832d03422d2c11285910e1e2d347c484b90582299c47488f305021f7426784fb01ce0b2c4558157048e049401881af03862a32287c2cb1156055c1408913050e1ffc0928031035e1fbc27d81c30396068c241c2db123d0cb647788f311d230544788007169e06e45a68f8905fe2d441f882cb1156055c14082bb0a1e2c7c0f6875b125230fc02c8f891696299c36184790fba15f4051857b064604b42418a91035e0cb40e188c88a1f23c4477850f044a2d2a287cb5111d23e2447982cb037222ac15d82ff07e20f9c0038b4f169a1ffc3f78b4b14ce1b0c2bd88cb152224541968485067a19fa208c75b0fba021448a86bb187619ac34884e909461042245c4e9034a17e434443b38c3a09ec336823c86831f745a542f191d23e2417f8b5107e223cc575418d8e962b3c2ba40a396961f7448a857a811f2d441608827014624a2003cb4d076623a47c482ff16a20fc40c6892f125a23c460a88f311de0b2c06980d101aa2bac245897d000e136c04783410fee023455c8b870fc22b0c604408f969637ac047818d1f1223cc5a888e9059623bc478892d125e0ecc245897d1086157474680d101a615ac25d8f5709b63ed47b4800705fe1e9466c82930bd602ec00583f115d633b44028e79124a3bd476f8f091d9608942888db90bde0e0c30884550c2e23f43228d7315a636d46e787231692207474c8eaf160a3bac780892711323dc47c085e904de11442868f7f1eda3d744718efd1dce3b4c5168e810dea217c3f3890f05e1122e7c482cb108a0bfc33f88ab037206841f88aeb02ae0354421883b16961e7411281750b2209543f7816509d21a2462d84258b5206921d9cb4d05122d3410b88e91f120bfc0c6892f125a2d4447982cb01aa0a0434387970dba2d2c1d9879d092220ec27486f90d922a8440043b39f1220ec27484b90df2001c5eb43a982ae25f43c4431985760eb218bc3090915023e47788f1169623cc0c6892d125e173c0d08a691f1205d442380cf0c462d340ab808f0fde20ec18b8aad0766095218bcf8911e60634496892f169629b447888ef0b9e29a40d08175108e188c11286b5084a023c5a687ef0ffe23ec4228309075229e41e58c1514b62d347c484b90612055c5a88321062e2f5c4be8007187e28044f5805918520c621d9c2170a1e1a1a047cf89169a2d2c11286230d6a23ec0678425108a0c241d48a79079612e40ab858d018a1e0441d88fb09d20694343823d0376085c04186f705d6019c25388c9011e0eca423c8f311d22d441658f888e1f2d2c3f388248b9f2d2c11287570d86259a287c21709d22d3414086f8891712e424544cf9696299c2bd43df86120f7a0c6c18d069e23c4477893f06f61b5c23b8b4a80f32d441fa8079075912c603f81f283df01fc0f742d1856e0b4216dcb510a1e0f0c423418d91d23e245a888f3031a033c165427b90ce07b4387418d9f120bfc4748b5111e612c447780d716a223cc4748f890a1206344d6827b098e291c5198a4505b628aa258c3f107cd0b6e7c481b50596101c0688b4b115605742c6843313b22d3447d81270b9e06b410b80430be2039c113872f034a06040be89e084f709ec47788f1044a2d2a13dc9ad16a223cc4748f89031a10245158b4b02ea164426788f311d22d447c488ef01ae14245a584b1050e180c0da821706fa010c3cb80ff169a055c13d83f1059603444be89d917ae1e7426f83c514b624a454d82da899f2cac51d82cb169a055c20388ab04aa133c2f84b2b9f1223cc2198b4d11f6055c2e7824d11560aec18344cf8fde2caa203c2bb060d0b6e163832a831b23a45a888f1182a23cc4778f8907e20bfc16583e715d603544d68603031a291c5968a11080e03ec630418d96a223cc4748f8905fe1e941f883e70596035406980d115d62d340ab8c1511de2db430189ad1f120bfc5a684b9145627640c686d505b61b54096860313da06045c384e9042e1bdc34442db942228cc5228a7b15020b6c09684b9042e1bdc2678b4a85b71a1c274817d129e0b6c4f2418d8c062824505890914f62a0450d84e90d0e1a243fa85a901ea1a6c19d813f0cc206343314b6d869e0dec36b84771695205e40b8b6c98c328ac344818109d1317e38788fb112931765a6815709720a045f64c5b83760c241ef8b4d02ae12e4165837f01aa3034344821711f6019c4ce4c5996a2141c1c583ac98af26540fb4c5586d60cd4181879d14a52fb624c81af00922fb2629ca83007500c60d7803104593146096822c959312fc0288ac91305313e3668acf02fd29c65388b4e989b2d4c5908c4b91d220222bbcacf0aed2f4e2908bd298931b3456789e2951f124454748bb969a2d3c25f812b045a01245e384cb0c0a0b722e2c2d50b890cae45d832b13c91c8637f8720988f3bb431b88fd0c8a193413f84510a863e047b88899124e31165c68f0298872c74620ca8310da00ea61fc4f70a0e15d226bc9ad09ae2de41b24c3d89ee2b3c13b4c3b8cc619740418401075904260a881090cdd) (q (ReplayFast.packedGroup 6 0x2d343c7810911560af439189551251090605b8aa5018a2584039863d11b61a443478a2f12ca25a440082410d8604dc4a142418d221a3c34d880110b21b243d184e8816f28bc521807312c218f406288db016e01cc05480c512c218f446d8691148625941ed896907a20c0c12081b90c66250a120c8ab057a1c8c36789430d76128c49440b7816e2a040a540b7816e18cc4a140b788ee1b0c05b414b94f604e205bc9e302fe2dd2054c0a910da21942ae8e8d1cf221d443b807312da25844b483d7060618f405b80c501a6034406785eb19b233b405d8805001609040a5897d0d5a19a47c48a671186289c1f982251bd617f45a68d730a222d3c6e08ad3050212fc6dc880f025617542f7860b169200c437a8611103a3a044e48a2d0c2a2dc432585290e19052e12080c512c201cc31e88db0d221a3c06880d3015225b44b283db12d20f4457685371476293c26d85631146052c4a1813702f62c3c274453790ca21d41818a6711b61a3c348853709ee289c1f9822503ce1c2c2fe8b4d169e0a0412a87ef0cb6167c35385b68e1b2d3c14084bf03b204ac12a821304ca132c11882d306c9192e5a78b4d050233646b98ad31b8237ac7da8f570aba3a3473c856313123b2c12a8dab09263b4c3f7848116b63bb432d8d5d0c9e18dc3848f031b0e0a841568eff056222643258edf055d1a9e22385bd888a24522dbc6910d1e1a6c4f08a11058e05e402c8335131a13a229bc4ef0cce136c53388010e16289a120c0c512c201cc31e88db01a2034c054896d12d228bc1208667028d090651780c512c201cc31e88db0d261a4434a868f015225b44b289690d362a0453d81390de2200442c84150d861b24560894309d204dc3d141ad837a15c20a3c6930d2a2a0453d81390de2105438e4139958e27ca054c86d10ca21d4039896507b625844b483d707a20c0c31e8b530d4e031406980d111b619a433384db14ce1c34054821702722a045a98b510a0e19ac34786910d362d4c27882e1028e2d4c27882e10cd60b1c02c87a3169a1a4c2748829037a20b4161853706ca16f4422876f1415051e5e7817b09d104e646d86910d1e1a6c5a98a2711861c2c12a89e313c21fbc27b82c70cb613c402c859f05c20cd450882c302f225e2054cb5301a2034c3338a670cd20314067896100e618f446d86910d1e1a6c26d886d10ca21d443b896d12ca0f6c4b483d707a20c0c09c8b5301a2034c3338a670cd20314067863d11b61a44347869b09b60f6c1eb81370d0223ec0a380d1098e0d741b08b4d011222ac409806100c61e240d6824105022d3c2db80a90a0e2d420a3ca2704da16d4155870b13c6278427b882909e205e41708a10827308944a18a570372051c0a58b4d098e22ac4f189e100ea022427b805906ca0d7427882c311f60b840de8a0b02f204e2386ca6711b621d438688b50d8618cc4a148b59486299c348868f0d36278445a86bb08ee13a44fe879a916b18cc4a1470d944e18cc112470b8e161c3432d4847898e295a3ddc9eb12611a9e4b686ff16a601cc4b2896112d218f406280d301a2236c26d8a6714ae1eec3e0866b040a250c35389fd140224c23ddc30307ae21b4125824901a6034426d896d0dfe299c52b84c70f120314039896106f2167c31e88db0d1e1a4434d8247169a21d443b886512ca0f6c1e8808511b22f1c5188b4f026e250c06980d109b6295c2638667169a06e40a388ab13c601d427b833518aa01641b882c309962fb403581f68f130d74116808900c622aa34cc69b13c113fe07f838088f72bb42b1413585860d92098ca910af502ce3718879139501ce23d88ab026203445a6881300e606e42f0894280e7018c03081b9169a020c4b6896507b625a41e88b51128604cc34c83b1075a07c403981f309fe0284132824101661b8c25784c516ba0ef409a46e3835e00c44ff413196a211ec45581b9169a0314041896d12ca0f6c4b0896907ae0f44181863d10da250c09881330d321ad436d83b1075a0b1c5338bcf0dc6211457689308dc70d9409981310dc604d41ce83c70d22165c4d182c286d324c449b8845078e0da21b2c36516f20d9a23dc3db07a21e24000808312da25a403a83ad09ee11ec21d8b5315da13ba23dc8770d6a11ea3c4cb510576020c1d684f716a225b44b48c5912821b6a23dca67010631642778299026611ec11289e313d2289a3c0c8ab0372250a3bbc2bb0eed1c8e16b86f795da24ea378c7ed0af11ad65a882c5093d18d642282d706260d9a014c01900360dc4269802906c101f65a88081075a0ec403680a100f9094e3f787dd04a506fe4a4899b037d185e7bf8fb50f75173e5a58a6d0b3a100a2c5c7ef0ffd143e45a858a899f03c4245432d8e6e13ea178c2c7075907be10e81ee83973bd43d786f0816310241f3400791de23c419681a1169616440038b4f169a0a0400382f1169e23bc47988e9182a23c419684cf01622d2c1128b5103422c7c53387dd080615ec07381ca884b1b2440041dd8ece08fa0e5c6351f120bfc1f882cb07ce1e944d6850f080e0774096890909d230ec61f87c1181a109409c40b19696299c11281a1169a3e2417f8b5107e20b2c1f387a502ae0a0406a859112260a1c49487ff0fde096c132857b09f60594073850f080e0774096890909d230ec0588b5d17ba072c433839b11f6) (ReplayFast.packedGroup 6 0x90658f8b5107e219c41208083137a0b3435a46718fba2d2a120c51711ae08f43538b4f0d520dac1b884cb048210d2035c145163e2d4412582490c761d2c3ec8b4d0f3a19c4162848d018a0fc45a586ff02ea2d3c3a18b5107e2092c5a6848d058a1f643a58b1f0492020c035866f01ce15ec0518a9114ea1aa23a1c6a70aa229d4354448d892212e424646718fb21d2c0a28b1f0c76031411e80830ce22d3412585348ce301ac200856d169514d65a5832302ea039c519406b81a62d441668aed11561f8c29a406580d601940d842bf866e100415f45518d4e1d0a15fc3331522154432e4145828a299c5a542b395220de210fc991107d086621188aa828b1a440a282bf16a21d2c28b82c5169605d45a787dd0dfe091c06983f1043204245a6421991560b340008aed05ae016449483810b22100c2bd84a301ce11f40fb88e90436087c10c82871226128415942bf96a205141628b4b0dfe2c7c1258249057e2a441f8882f122a29d419a42bf963e2d2c3ee863b0dfe1f4c0ba86710cd62d345a786910496100c2bd80e70cde0afa53ac37106d62d441f882c514a61d0420e8aed0fc62b7c02c837f03460d1403342bf96a20b1406983f111560b3416b8aed0672128c3f183b4828b2d2c0ba8b4f0fba1bfc58f8b51049618ec19185cf0b3a039c2748005028a1bfc58f8b5104960924123874b0eba1d6c534851703ee132c5a6810900923044455839b00021eda0a2c7d3169a19ac33686710cde22ac00082bf0712108c16b827b06722bb40c08931141605141a74a6d8bc218ca52ac59d0af528ce3378b4e93ff16445a549f78dfe2d2a4f9c2c7058a27923a9c5ff169e1fdc57c875302c127be6b98cd9100a2b4a4e5c2c1066915a623a8f68896b2bec5768a34850b20ec4a4893a81830a1425a8568806720dc5a8402d818200cc01641b1969a06bc5bc81b0935f1bfc5918a529037180c57c881a934723dc43a8a5891ef089451348f58c0626843fb86390d0d200e39a88030ecd235e3aa88d681370bdc04d4327963a23d447b8327044a190a4c6c6ff03ce27445a649799506137452a483d834220f42d34839950620e249bc5710006072a481c6e30242068a0b5cb4b0d9a299c42c822502d5236657d8af1089d23360408c3891932b3c14c48bf85fe2f5a45aca7700b921e64f78f6890b31b34533817e905b1f3c3e482988fb72d3c1bd8af1116d1f3627b877507162d423dec7db03451e8e409845e8f032a0c151477795da24c22afcf571dda18dc622855e884b10940d2476995da17745f985628e47238c386cb011dfd1c2e5a98b9b09e11bc661a83ae8d772d2c0a1857a81730e2c05c43fb95120fea23dc52308f50fee4d783fa8d5b2d3425987cc8d4f2a4433146a596a60d3c27e44b18a2e12c22dccb9316a5050624085b9169d04ee0a0813b0d051a761b988cc8a572d3c57e852a8d1b0be45ee447b88f62d4a325cbed169909d65ab827488bb2c8c346408d8eaa0232152c2a508b900b6008802c8c7b0a94616458b8fba162a13dc0c304f508ae541822a80ef264c03b427d84fa2d3a081c00f020518d65ce8b5289db1fdc4fb444f96a6113c276429996a615d460a82988b8b0bd42e245fd885629f2279c4f316a50a6e21b829a8beb23d445f41cb83963bca2eec94116a516de06c80df16a62bb424b401d803a00643b3459f8046007c3b345378d26240a294c79d14a514765418b08892b0fac59a449394f630d2231c5dd0be910760398b4a86d32b3c352431984ca1252170c91f04a90ac61588eff1d9617ca15eca75158e1bc209bc31916a102de1de8b668153307c5a94073818a25a44b08073015218f446d86910d1e04dc05b83db057a01cc054813716a20f6c4b483030db61ddc2fe8780857b1a6c5a886db0bfa2bbc5dc8942826f02a41ed813706d204dc5a7896912c225b403980a9016e25941ed83030c7a0b8457684ef0a0a03143ba88db0d222d3408488ab057a0b5c3918a09126228440b1846286d32d4c282827685c325a44b682e115322a5c27e42e1826e2d3c05480b707b60c0c4e28b51058a2d3408488ab0b8a2eea120c10f03ed04de181896912c225944b6807310ee21d443680a9016e2d3c1208a670c7a21940678ced0a520f441eb83db018a201446d868f0d2214dc2498a27070203440698697169a162c14084b90ffe055c32d8879091a096c132859f091e0b8427b8a9716a216dc1c2870d0eee1474455878116ba107408e813707720da22dbc4b90d221a3c2db869b01ce284431a869c892715747468dc103aa17ac05d800b169e12042fd8e79070237ac1c18611131236ac6db8dcd1bc62d2440e8e991d5e185466c8a67149e079c3858f891ae6144456988c109261bd43de8b710c962a5c400453792da25a427e4529969e11de4b4896112ca01cc05480b70482299c1ed863d018a236c347869108ee13dc54c8aa50eea1a6c3678a11128620ec5ca84e888ef1a4434782e190021a6c57686c910b21e6c0d2424194ce0f6c31e8b5304ee13dc06288db09da1a3c34882e10d3621644f1879b079102de05480b70db22d420a3caf90ed102de521807312d202dc2fe891912861b5c23b40b7945e01cc4b6896112d218f406288db028e2584039863d016e031446d8b4f145e02a44b6896507b625a41e88303154a1bc41208a8114f6))) (q (q (ReplayFast.packedGroup 6 0x19ac41c8a83026a210c13387c51422058c14f466b80ca022a328c0050bbf01940d1456b921204b40d8436b86d6272a29dc80d0ac113b603281f900d201c40d844d99642298c3f08981158e15e223bcb530eb63062224cb530eba306a220c69513361a1a151c83b034a13a41518462885f23ec263822c83b72944263822c82e727945f489e080d73a04035410f83b61d2c5a9810f087a10ec455410f80722d2c36681db0e962d4c3a487470f921f2c56a863114ce0c0c534894301f228c40b989e114362864274810e882705cc0d0434594f628320edc1db019e104c34a869303b60f4406880d30fb200e460c84db164614a41a28ba90cd610bc4b48a53101a2b9c29d84e91076253c542442f8072076c60c8b23068a13b45a789a10c7610bc328870e885f25cc23b8b4a8827306447a8b23169e00e420984771695104e06880d309b62b545a543458dfe2d2a0edc0d301a2076c26d8b53159e2bb455c41db83b61e72151c92f125a1a1a10ac9a918420a8a0edc63b00720bdc06281db01a2034c1f58669042a1f641a28b33047a17842f3842f14a6159c53485db121a1b144f6825d13c206944428598868b00e40ed83eb0c760bdc06780d101a619a410a8b5107160fc41f389ad021e0d143e2844103d90d1617b81db019e00e41f5863b0492092c06280d101a619a410a810f16a20e2c1f883e7135a1f642768a530a5e295c26383450d0623ec07f841110f6068443e85e10826198c083826c885f033c12582490c761f140f68b730002131c455842f00c62f7c11688fb0d0911062ff8686868b2d441f8838b018a0bdc3ec824b049218ec30285ff068a06e40d0890e868b22ac03a83450892243a1a2c22d041a0d1426c8335152230ea087cb5107160fc41f389ad018a336414985eb0176002c0678ced0a2236e42f789ef1b6a155c73c860b1d9603440698669169a3e2478480391eae092c124863b000222ac031844109da14bc0878a571d1a15642638edf03621574308881d006208b422a8e9911f63abc3448b050c0a3bac48589fb0c6e01c427388fd03963edc5c044418dfe2d2a10ac79d0a521a44347869b08822b744f1821513bd1106348868f0d3615ac348868f0d362d4441d821509ee2b3c56b8b530f1e0e2c53d844109e115ae27486cb13c62b5c3c785610dfe2d2a29dcad70d961eac41a8765058e020c62c452995e61fe45408af688832bec508421590b22d2a0edc0d101a600e458f8b1316362d4c334879d088228f40ed84bd16a20e2c10a883b14222bec4a388591695085625e8a0d0d2a1a4427486cb029e278c4f0894715ae05cc57d878f14221694421887f0d3a20a429d88ce83b71e742208a3d01a2034c58f8b530cd21f1c3e780cf05ee1f64124863b16a20e2c1f883e703b626b403a86dd0d0e2e1c34288ab0c0a17fc07f81b913f6068457d884114221a6c07b41db96a20e2c06880d30cd2033c17b82490c760f9c4d68687170e1a1430285ff01fe1124106821509b2076c1d64449825a018c48686e488832c6c58987c705ee00e45a084c714f62a0c22480d101a62c7c5a9866916362c4c3e380cf0072092431d860517be180c2ff84410f9e1f64125824911f608b42088063115600040d0890e88831a1425e878f15ae2b9c4f186cb157624244a7812d0881112621784bd0f1e2b5c4f186cd169511060e787ad042910be067824b049218ec343868b135a23ec3c4441198a224321f5c8c916a50f3e263844080d728b4769403980d600e45a9842d085e22aa188c21b06210c2e61a8ef484f70dac1b884348073034403580d30ad62c7c4e788f111de07b401c852f0f3900e6123863b049201ac06980c5019e26f44e78b510ad623bc47881ed163e199c12580390ace131c5408a7b06160f3c20083cb0f1223ec13d834f07020a642088b1f0fb2176c35b89bf0dbe06943f981bf07d51046338808308222f7c09c823d0f661a2a208c13908850c2e035844500d6034c31d80c5137a273c47788f103da23cc22481b911560c2c03a83e7135a2d4458f8517076a10445a5444980d6034c2b58b1f048e18ec06280cf137a273c478824b0cce00e453487211695110e11e87b30d09043e42f85d509da370201ccb5111de23c40f688f3163e0bdc1f88223058a0dfc1438913135a177c5a888f306fe26b417b83f112260a1c162822311de23c40f68aed163e043c5a883f105ee23cc3a58755169e145c22284490072023c503410f85321f8c02c8acf058a043c16282310a520cdc07f849d03fa300a087c1f70886043c42b45df869e0e0428b888105320eb41da808314ea2c7c221849d0f3a1d043678b4b132a158454087dd010a07dc5658ac50bbe1e3c5ea86a7068a1aa253ac2c507e20bdc58f8411169528ce6768c471da628b474085d313de17324e7c2f7139e0fc45a849cf963e199c2ee84fd0f922d441628445139e275c05142958fd20a5227fc05309fe1a024dec06b01a615ac58f866718321f243ad875d1286294c3ce49b1821e26c209aca831721022e17b8134810b1bfc04240278116009c0ce48d794f62842035c2f700d51fae53b86cd0fd520be1618a91066914a654785288e87275c05146cf8f3a124452b42419082282a035cb5100d62ada0a2c8f10d9d01ae03586ff169501ae03581450c76091c06980c5048119c628b8c1d03e1) (ReplayFast.packedGroup 6 0x17b466c82930bd602ec6db85ef0a222d1c73c860b1d1a184422a8aed09763da47da8b4f1b8212044608559103a3a647578b05006a001c51940358bba13f427b89bb0f7223140fb8083043600d4269402780e23c240878dab018a336414985eb017636dc2888b47007e2d4c58f8fb50bda17bc01c8f57004e13dc14c87550eb61d745a78dc1090223042ac82a7016639e440e80f909ba3a342ae86111d323abc30a80a712fa3da425d85dd1d96001c09e40a7816600fc5a98b1f004e13dc14c875b0eba03e426e855d021e36ac2f680c519b20a4c2f580bb1b6e17bc2888b470eaa2d3c6e088c10ab20a9c74686111cf2207474c8eaf0c2a12040388f091f6a00e47ab8f89039e00fc5a98b1f004e13dc14c875b0eba03e426e830301661d545a78b4d021e092c1248247025612fc5a8813516fe14541f881f9043a086c1e883d3081210144ca81b3011e029c3e841b3899601240d941cf9ed212ec765813d960a28ca07cc03f16a62c7c07c803f16a62c7c01384f7105a052c05982990eaa2d3c087824b0492091c24484870bba2d4409a88f316fe0fc40fc808f09da08742658bdb0c9503e656a8b4a816700fc5a98b1f004e13dc14c8755169e1d743ad87b9105a031408782490c76091c53281350b3229a45298a5b16a225f45bf81f915da14a453d85dd04420d3c62f8593025a04f440b869b039e24945054027807e2d4c58f80270f921c0c38286a4804f091c0878027026a07c40418a6501f200fc5a98b1f018a18ec52d871115da14a453d8139053213bc3dc875b069e164c1a4402781f2034401f8b53163e0314087863b048e2bb45a8813507e207dc0f88083004e2c7c3e487b90eaa0d245a78a9104360bdc13d814b0661009e27e85b7028a20fc0f6814b056606e401380b306820cba159cb53163e1a944ff83410cb5052e2428ad081f300fc5a98b1f018a043c31d824705662bb4294813503e2020c07c80c5048e043c09a81f101060b4a07cc4c509ae1ee41a4865f022603e43478381069e1a6c42085dd0296284226bcb53163e1a9407c83791695131601f8b53048e043c09a81f1010607dc4628aed0606031412582490c7606e4381875b1156220403a821b08872d441f8827b066a2d2c3ee8034856700fc5a98b1f018a043c12582490c76091c4be813503e211a42308529010614dc1598a6500ee218c433822d07021a9447d82990e062b0c2b08b5f0f1e266c22142b38492043c5a6803f00e211941238135118a2d441818b53163e0fc415989ad13520f9c1e8838f10621322159c63b049200fc2328b5315da11a41818b1f056620c427e820d0f82181427f43d1858612fc2a687bc85a722341bc8b4a856700fc5a982b3169e05d45a542b396a20fc4123810f026a07c404181f7018a086c059827b066a0acc5a540b3807e2d4c0628075115606e45a58bcb069d01c601f8b53163e18ec47489a100e200fc5a98b1f11d202cc27b85dc816704d45a8803f16a62c7c6258b4f021e091c0fb821b04f62d2c0878247026a07dc01f8b53163e312c5a7853916a225841eb83d107ba129412582490d7a2b542638485104e23e4059407192e621d443b8381183501a616182d306c500fe0878b510a0e091c125803f049204d40fb807100d206c201fc03f16a10a8e7ab83d71e123b7c5c1406190720a7a01fc10f048e141c1c5803f118a0184455807507e20eda01fc0d101a619a41d1824b049200fc0028909098a068a01fc2f7007e0e2c28380c50c760a8c28385cf09ae1f745a542a381120fc416082c30545131609684c489af13a4062810f0c76091c11e808303e204d2253c3f1058209ec151c3350f3a2a44201408989d20fc416182c1066a2d2c54887dd187500fe06880d30cd20e8c26d80cf169a092c124863b0346000c34588ab004e022401f812d04ce012425386850ca2283a01fc63b0492092c5a680cf01a2034c33484db07461a2c4558089004e000c2b586850ca20a8c5088b95108606940d886dd007e135a253c4c705d6129c1b14651819e18ec328869a8d0b1f143e386848d17000c0dc80630ad60a8c34d86510f8a1f1c342c79d14ad194636e89ad13422dda151c56b0006284442081b103922d2c3ee8a670dfe16ac52b8b0f0b221f2c3e382a3034115ae2638030898b20ec50c8a1104d7131c01840359696299c54886a702ca13a4002856b006a068a09ac1350fba2d2a09ac63b021e04d403080d1004e22ac03a826b01a62d4428382cd01ce092c12482470d0a13140738322898b0fc41bf8b4b076e303453386ff0af60454548833505860dc40de86510349076629084c503b11a165a8850701ce092c12482470f8a1fdc0328b4f02620c8a338c6910d1e1a62098c0e707e209ec5a5833514ce04c2135cb5300c222ac00080e704d61ee43ae83810cd509ae09a82490496043c0308b5101a60b3406880271156000403a826b07962d4c5768b1f01ce091c27e8c3f11e20edc5a583230fba299c032882f0d7519ae5a58a670b221aea135c37f16a104d60678b230c76268409a8b5311d201845a683dd07ae22ac000808915da271c3e087c90eb61d741c08943179a2ad447d826b0b5e29e4335405796a2016c03f8057016919ae2638a50826b01845a88b4d021e092c12482470a0e034c06883d107b60f5c455866909b601d404483b70746)) (q (ReplayFast.packedGroup 6 0x1b6457680cf03b614a401a80c500722d3410f8b4f0496092431d824709de04f427e84f715862b1c3e087b900520bdc15c88ab00020e0419882bb18760b5c347825f11ae1e3a198c59116950ae617b866f01ce04045a5853514ce04c40fc827b058e0b04548833113c210d43a0869b009230341b0417796a2009c0b586d915da076c06780d3169a087c5a7824b049218ec123838b059a0e3c1ec83d3079a2b7c277813d0cde21cc3e084f715862b1c0808b4b0a6a00a453381f904f62a4419a833105821d042a6843482d7076c5a8816b07160e3c151416b8fb2076c01a8b5100722d340138c3d05722bb43a5885107760fac47781ed02ee03c40b541778c76031407c81a5019e13a43ec85e70cc617e43a58c2707762bb4428821f169e009c125824905ee2ddc4d6848b11f603d41a78177082222ac1a8867e8573009c36c8b5085471da45a941db96a2009c58f86d8806b2d4401380350db105de0dc8125034222540ed817705dd00d607580cf01f218ec01a87c10f921ee455d80f6806b033c58f852915da00e410f8b4f16a2031476580e119b20a4c2f58511017636e4407800b0bde370407c8f57049609241238adf011217542ac82a7006a2c7c5a88aed043e2d3c0018247087e118404182a3154610fc230808315da2c7c10f8b4f16a2000c12383f1057223c447780e100721f640b542b9987230fc2338c588547212c42884f7187210d41f88468806b3ed409e8c1b157213f41f58f0909ee2b1c0038dab090217342e988d5006a135428e860f1d1a11541bf8e991dbe1f0c5828eeb0c6e0a8c49b821b08d500d600380eb09763da473c8e8113923a6c582860d08aa311c7698a2d053e1fcc01a82b888d701940fb446985823162233c2c1086910fe070803916a22c7c2348aa311e223bc23387d902d501ae74688d51d3218343e18455160a3bac31b88fd0c8a3c0449388991ee23e042a1846b04de10fc2708f7f1eda3d744718efd00d63b9a233caed15be031410f8b4f0c76091c61f846688d32bb456f80c5043e2d3c31d82471096214427b846788ce1f745a5446788021a4400184670b2e2d2a233c6631876020c61c83b1014210d2230c0eb01f218ec06280cf02261ecc348891d1575043e069810f1155100e47488ed0db50fee591841d14b61e721dbc8dd169d087e10f8b50839f073c5a642b38fba0aca1a0ca5516950b4e58f8b52859f1fdc3018c00856f180c4d0817a843f087c0ba8b4a85671bfc57042419342051a10fc0270db108564d689a116ed07e6073857a82cf1b540b0ca1b1415049e5a68051024d03e607c8b4f042a059c01380f9169e180c3fb8b5111b205843aa863482cf1b540fc80f9169e180c3fb8af90daa16cc0b380d902c21ee43a9866a842b1b445a741f9969e286c3a98af904820682093cb4d024e073e25f822c83672d2c2ce857e829b23ac5e4414b843e2d441688c3f086904f658f87c90e061c1424b413596a6148c227410f859a22a207cc5cf05ee03e401c8a1b037a03bc07182470f3a2d2c20186c9179e31245488b5110020b1c1f884f704f60cd207cc0270db22d42059c2b7059d029e369858280ef1cbc5a540718d362832031c8fb025a225201fc605125e282c096814d006226cc53840359de63bd44a68c35083630aa014caed1352210c1fd86dd184208545058a7f025a1e3c21786e0804f033c01f8b53163e043c6d585ed018a336414985eb017636dc2f780390c76091c6768511168e01c4013802916961f7453386ff02ea1af456a8b4f1b8225f45a88ecb026a120446085590a522a0c53d82a713de3a342e68edf0ba6235474c860d0f8611545828eeb0c6e00d403185dd05322d4c47980071f6a225c5e7837f054615c456d858d069d00d6038802900722d2c01f8b530d7a2c7c56a897d150603140ba810f0492009c20081350dfe052c7848f57049618ec123803480c726ec09c8083047900a631d82490496043c5a6803f0052018c09a8b51060601c4013840101a62d4c58f80c5048e222c05381b90e061d6c45582cd053201d427b83b703ee2d2c533817508f213045a7812d0dc6086c03b40a791162d441818b53163e119c234846115da119405387c10eaa1d745a7820d0992084c26e8605043a022c4d684fe814f30fc352883f118a07dc07f837f135a07f45a784c900ee1b8a044cced13dd01de00284a70111018e0148f8900e2009c784810f1b56031466c82930bd602ec6db8ced0a222d1c01f8b531f6a17b42f780390c76091c765813500ee39e4059860b00c61d543ae8b4f1b82137424088c11d1a15642ae8611103a115474c8eaf160a157c7698a2d1d02174c4f785cc80c7091c31d80c5007e009c0148b53163e04d403b80b316a22bb41818071021e092c1248299187e1a9441f89bb118a07dc38280ff06fe020c4d681fd169e086c2218075058222ac26580630f3a15ac52b407796a62c7c2948a6500ee261c431886707020a643528ac313761c0c041856102722d7c3ea823c805300e401f807112fa04d451d8a45149e121c2428303004e1004062810f1eae092c124863b048e222c059802916a62c7c438886b15fe1a92014cb53163e2d445a28f09014e26b41f38029071e20c450f85dc814f029c01a40b3807e2d4c58f8b5115da1d6c61f84c4814f1fdc5c3403596a62c7c765855d1b56) (ReplayFast.packedGroup 6 0x203c25345599d622c122a8ceb116e115367588614841b2354106453b91aa3a6a29cc81d041914de40e8e9a8a6b378437a40bb817636da294c0bb1b71002e05d800a8a3b1fa42e545158fd21732288c7e91b690a4e14985c889ff0a4c2f541d583aa17220b5c16b03410dde1bb8b5287bb26b41ee448d85f21232152c869107909d6152827482a72eac49a411982a604621c9c393169913b65418a26862325045a94291803e0a4217dc311169d06360c68b52806723a4019402d85f600b2272c4210f6113863ab896688f711ec5a944d793ea2d4a0a6c9a10299135658d85288207054408144d391660902266cd851202361a262c9a1116625ca260c86111ce30ca15cc5ef0571129e5a4822e85730ae4117448990e2122224fc8130d5d125e58f840c891316bc219414b969e3704240814a890f2c8c350447b963e20c223cc8430ded11ae54187a8889f14fc227446986122a1a233c0130b0911864358852889f2ec440f444b94c2158208cc101023210f42c444438c062684498443f9d96193c3864369959e0da40d28bfd106910664798b5284c3004c00682cd04c11056283843109e9100e5a18b0711a2175a1ffca93003a26dc56c43fb87fe04da0f7cb4d00a212fc0f743f386aa041c34443ef942a16921eec60312650f265a8807b093d0ece567870a872b0be40ab848c872701441cd437795e20dec2b143558f2619821a0cafb15da113a198c40b019e0e2c1f4425f8faa14ec12f42218f3e08845a7431b969a014444a431786121392186cb4b14ce089a185ce8d0aba1842168c7150e0e294a04cc3170612102c028809908950ae65a38b488533218c619429590262742148c019004210d2087cd5d021d097e3ea87e116bd09765a58341079215b2125c8410b4d06b60d681ca84932d2c2c885aa848f0c2c77942299086221a10fcb51072619e2106c60d0c1e234474c41f78526171a0f8c12b039d07be5a6812b1099076e4108a1902e5075e5a9838b09e10726210877482ef13a420c416b906620542d3414b9b9a378a0a2c33b034904f64da8b4a826307b45348abe825326dc401410f9b5612042a74025927a009418d408595aa1ff404240f98f1e20aa044c41516be2b0c560406b94ce0dda030c0e713c1012e26384b907e500fe34d81a5104228e201cc139105500d650c8a1b0f1900a62cb89da804f100c5a84007843e2d3c013824b04922d34003802916a60a4429188110b76075c0948395115500a601a8029163e0bdc0038b4d097e087c5a7812b049609241238031007e26b401c89ad097e008c01087bc807300e4025874b09962bb403088f306fe2d42030c4ef09ee2d442358434807f0924125821f169e2d34003812b039e12fc0188b1f05ee033c07c80270c76091c03087c100962bb401f8b5111e60b4409e88aa80c323ec5e38abb0c0a0014538404b897e2d3c095803100720fac14c84f714e2132c02385df03ed00e65a7812b006220445e0804b120500d60678007043e03e412582490c7626a401a87c1053e001445d4035963e087c5a78007004e018401a80d101a600e458f821f169e2d34003812b004e092c124824711e223bc60a81ed00d600c4259840d169501ae5a58a67099a103462781b90d860c3435688ab044e070c0a5406195da00fe2b187cd158100d60678b1f043e2d3c5a68007025603e4013824b04920a7c27487c50fe61fe401f89a9163e04ac302868311f610bc2d680350636295c0d288a114c6297419d8338807f0b7401f88f316a2087409e88ab05fa0b4437184c709661a1201fcb4f02562f041068afb0ac500d609588fb085e0c6c5284029819e2c7c10f8b4f169a001c09580f90496092431d88e9134210744b98035007e1f043e4875d0eb60a7c3588029034100fe23d820d04261814025803f134223a400286b10dc6131c259822916d61f141f78144807f0a7c27487c50d0608a45664035819e268410f8b4f169a001c09580f90496092431d80350f821f241fd842f1576001445d4035843e2d3c003824b004e2d440878129169a12fc1eb83dd11d22c7c095824908f60834109803100ca012c3de40298b5e2ad2003cb51007212ec7b48b4d043e37045a780f9004e3d5c12582490c76091c06280cf19b233b414988050bd602ec00585111b7217bc40780350ae2076c0b58dab11821b642ac8aed054e05dc01488e911e223bc0038ecb03da04f445582fd007e33641498511118212046d586d9156602242e685d31dbe141c2b880610fba2d2a030c6d911de23c40f682f70fa623a447788f103da3b2c0038aed09763da45a5806101ce1b0c0f781f703e20d3c10d808305760ecc22140619e120aec19185951cf20dfc1aa806a807f3ed401f89a91072099c030848b09d21f043d988fb07e20aec61f8bd5075a1d0412f403f9d1a04c453286d911d22bb41f8867f05760dfc4948845135a0d4425183390bf2069434d803f04b904c67848dc1052617ac2888db31b9202ec6dc880f001617bc73c855d1aba3b7c14a402996a2009c0b586d9169a087c5a7824b0492091c0148507057219bc092887301ce04045a585350362299c37f822705ee07242338130857303e401a8b51004e05dc45586d905fa2bb415d82d708fa128c1f8892884bf020c2a8413d91de23c40dc866f10e60d3c073866a805305dc5a8802702d6))))) (q (q (q (ReplayFast.packedGroup 6 0xee2369cafb0ed917be4378f890bdd19064d086408b770c0c2dd434d8ff626941a646d19aba0a4a2a1cf890a8512be2578bc48d9727a43dd46bb91ce206a351c15702b2294a326c503085a2f9a323c7f50ff62d7a304ca1d035a1822299ce7904e114ae0e381a2816f3bcc05b8ef4825f12b45eb4117822e04ba1dfc9430c0d0bce17983b987720efc5ae409f8a56027c299460f8c1e17ca31dc66d0e35174e42185d28c5313c413f462583aa357230cc95709e917be28e8f810bde09ba2fdc9a90e520e9a2f7c54309e117b6228826e8bb73d742ed42af855a3bfc15742a99dfa0aa22f4c9110c8d17964888f728bbf226432345db91323dca2d5ceed1e05166e77586248b2717b42fd400b801617ba2c0c5ed0bdd15b67da864c8aa33ed42f444519f6a114228ecfb70c9914467db85e889e33edc228420581060812155c6210555092e12581a088d32fbc2a8428f8b262d4a02bc5ab16a50156023805500ad060e0c18b5083b30a3c0ec41f183e22d3220fc5df16a10fe62cd8b4a85e316045a5426d8c521792122c38904d907b60c6851c805b0034016418d8526144207ec4f50c7902e620f84b301f901e622a8618807b02e45a58a670dfe18c401e81ed164626bc17b8643144e112c43a807314620fe44908b4b14ce1bfc2b687d712de2c8c3e9816f07d62a044b289690d0a1b3408a8b51071601e40c684f715ae2b742788b5f15f60a1417889430bb628840d28a010e3d07b61f58c3116a106365a88b4b14ce1b340f689dc81eb15c4395824481731dfc3518b4f16a20c2405c87f701ea063435d863a81730c241fa846901723132351c6cb16a118ee1fa838b0d460f9c31d820a8d972c8c1f582ff018a1a8a363c33b05d91aee4d081fc857f0afc4f141fd8c7207f2097c12f0afd1a9617b85408bab2d4c1c585d48d33045445245e58dfa227a07ec491117d010621e80fc804b010401245b5912e1b7a0b5c5e502d616d227ac735136e13d2319c4f70769183e2ae8b308443375c1108dd48c032d542aa855887d72d4c3a583ea831b2d4c577818c8bcb357414944f593661d9a1f7ca7b14ba0fba223c8a7115e2962210c16b1b9101e65a88ab70a062d8c2238078861f146c27a422995f2180411442f1861e18cc0d2808305e22f3a208c4210821134e2018ed287d72c7c1f540f581ea2d42200cdc10c1e2d3a0b1c843150628440b1826682d714446ae40f58c3e05143ec80f516a61d2c58f87d301f6154207ac0f502d507b616385de82d70bdc07bc0070a8103d607a88ad028a03d42f2873f175203ec0f6884109a503d607a86ff169503d607b87d901ea209207bcb4f16461a140a2862d05ee1f643e987470e921a641408b530d4a26844598943179a05ac5a8840106621b745a584b911f6299c07b8c0703491a964a18c2516951a660ab8b4b12862b5212cc281000e0962342c74b1642309a0a7c14f034919fe27889e28cdb167c39a89368bcb1d1c3818ba88b6b372430641458f8205122a8c7030d4910461c58410898b3b2c5aa44118a061dd200bc017002a202c2f242fd9686154215fc17309ee0bc2155c97f10ca13120a2c1450d090a5e41d893284ef1bfc5df4145828a2d4c58f83ea84db0bf433f41d380fe074a0a2c14516a1091634c8570828b051417b80070a8105163fb814483070b142818058828b2d4413b8b4f164618b40a282170fb223ec5a586ff14ce1b3456a840d00d603dc412890f000e089c1818875098e060c548826d124205bc2da866d0cf629b414b82ab128606e44868c270bb6104416489fd140227b439d8245150a071435d82c5088a28d411185af057d1aee0b9817d105109de1c58b230a0e309c13b46b195ea185233ccef3078a3bd22acce810ab1137654184dc89f700bc0d14107821a041c27d41458f8e055c5a886b113ee23ec25c8bd5042e0e6c48687f90fe619ec53689430c5a1f6447d8b4b01ee243c33c8a6708ba13140b5845b0d8e29ec4c081448d630bfc00385408c1f2cfc30746ad967e2df2350c3c10ecd1a6639682468d171c7c5c4467991ce23ac5a581430d9a12e453384110fe222ca085c10b0cf11a165a586cd0645156629d85588d071dec3bc8a088cf3041c331466b96a20b1428183b48cc32d4416285030759196e07180ef01e60da2328c0071bd5192e1c583f1173118de5a78dc109022d8230ac55d16a9183e6e4860d8902281221fc43f11c517ae28f851916b9177e04086ee8127024c5a743db87b63c222ebc70314a514de74085368bab140c13b448d884e12322b9ca8115e615ca2e9c9a9028d152e741854a8b9f085c3fb824c869b2c64540834c876713dc1d945cd969e2cbc538455996aa15644688e9486bf0d8c5de835e8b9729c4302877686671f7c19945c9861212e45eb44dd89ba00ea149c293160635cc0fb45c7819e0a2412644f189ee2b3c27845bb931a144a2dbcafb0a4628422d7c51b0a421f7a2d5c8f30bb9166e2cd832c8b4b208454541f983f203f22afc77d033914d65be8a050a6a12042af4595969a0144144806683d733b40f54593869e17720f5c80503d516266ae85148b0b013c585431b969a0a2418d458393422f1a2c0c6c902d216022b6c6ed169515ae294880e8ac3148c20a422991d608a22afcdbf167907560ea8b031ae62e2a15cc5ed0571129e00585290bde) (q (ReplayFast.packedGroup 6 0x1e86537873d05fa09d476545438e4e3dfc2a14275966e1afc2d582748baf148c45e85410fa2248a2a1c6490a861ee22aac5770aaa100a288c2fd166e1afc2d585108b3714ec30086bf11fa191428e826f09e21f8443789270b562cdc2aa84d28acb3b2c59b443985fa15dc2d5892710de1f842a688fd0c8a166c13785651efe1ea439344378a4622f421c8437169622ac5d18a670a820c0c3d0457995ba15e2155ca6505550ab615682af0bad077647287231de61ebc5ad81fb03b9108631284208fc7166c7bf856504fd1ee62b2859b04fd195632a85430b3609bc2b284bb1efd05fe3ef87b88217042c344416d8d0e05fc5528ab313c605b4607417f8df222dc2748aa302fd1c162cd856504dd072627f86250a5236ac5a38deb16921ac438d89271ae62d3411f8b3b166e3b9c4728b690fc2166c13785651efe1c9c32a8f570ca607242f98dbf0bb114367bf850c8d7f3b7c2a6460b89fe1894294818d1692156438d85ab1de63bd43d78b3712ae13d411f854a84eb23f413a45ef8c8a17ba13ac64504e903f627f86250a52002c0c6860b169214e45fb84551de63bd43d7855912ae03f2042c7f70109144647e89270a21175e35f862885571c1443285d7055518a65b486490a3a09fc27884bb0fc1144643785df0a221f8431442e39292238213ac51d124e09bc43782518fc213c20cdc275089e3a0c12841938326066c171472f8e5e2d3a0e4c1c909e5150e7c185428a1b3e0c28645519f021542288cf810a211f867c085428cab3d7c7b645e39eba195229dce830a7515967c485648a3b3e2428e456d9f1215b22cdcf890bc5155e5d9859a8a9b15342cd445588aa166a0c6c18d0aad19d659f85568807100c76a457796863b52282c57716990d6e1ad85048ce719cc33a4135826a2d4a394c72916a515e658885788ea72c7c3c140578ea62d4a00bc38b00ad0046008801683db35740f647d788162dda3eacac315ca2b02385c5070e15049e5a682890d56204c126812711fd15e64c08a630af11eee5ad8722896f2d4c5618ae509dd0abe76f82ae826312dc3dd813085ab2d3425f8371009200c416a8812865b2d2c2cb832c8fa726dc39a848a8aef2d3c140812b000a29c4576860502f50b8e171897512e50ede5a98af10f8a0d3c2bb401980320eda179c2c105e50f8e17b83ed07c5108e211821905291f4606882608f9f336467681408aef2d4c3a285768bd717ac5a5428391c2252c5f541f1850207c2049cb4f05062d340f7877d097e0144095815105aa024c0ce47c596961f9c3e247b38f662d3237aca670de90c1e15d83068f9b01244ce475b96a2108c091875a8f9723cc47482ca8abf2d345a883c902462d34140855e8c7b35cc31e47c98b2e05da3e2c701121d0dd63f3859d12fe0dd2386c70d16a51e1e36a8af914362a0c3c3460f9dbe183a3e1c29909851f0642283648a2b336467688050a291ef640284b08ac72d4c58e85628f772d2c36183228f7310141b247b7940624c2397c2650e5d0c1e1c483068a1f167428742bd93260af210cc12304311ece40981ee8f63186411f46d38da606823d6c18d1b910a6647782988f5705643c9463d9bd618f46ae47a99d961c8a27ccacf169613e43f388590bc2186c5d044f9969622d440c84c282f305f40bc847c847b179c11e446b90ba11aa187c4f9061d1e7e311861f0e2d130e5a582250f250dd62f08374853706e426188ab058e0a6a3c9c7eb169504d633481348e0b1c144338a528e47193c39145ab971a16aa370c8fb0dc1183e30786be8f1b268436e478989722d323bdc63516a11de62b888c7048d143e39b850e8da70dec1a7846287ff36ac6ae8dbf0a2a2d3c5a583ff047d138636184e08a0b0ce4369847c8963336467685888393141425881c88eef037c26e476d91560a523b4c28102bd1d9616683f107d11d760ef825489c31bec270475b879206722afc4230abd0f265a882c507911d4e3ae88f10ac51cbe4ca8bfb123d143e348850e8b8b1a445ac450f8b5a143a2e0c01900360f4216fc0d311560b7c2e242f584b61cba16ac2d505ea0d8a034c069034508ee4748af115c502d603f823b078602d213bca7b04ed05066d58d5d052636cc5a581ed053a050229ac4c7132d088e132822289d723c42e04141940a15246d58535140a050427a44b189d604244c8839711561e8a234c9a110ca11a447389f088d3268443289f111d61eda21ac70508d10086010801f0032145c258843501ce232a0eacdab03aa36cc14e81ed0a6a281446f82348e87109c1ca47418176002a1e4c3f107911cfe067840b08ad032620580c908ad19d633a82ef0a110f8e20283e28e771fbc52f472f84ca1f7a395c91f18ad192e067864a84e333646768270876f2d3c141801f00420edc5cf85cc83d733640f5415f82be034c126472986f61e52258c21d09611a9631186a484e3201413845e59ebe1792390cf5709220b143a145eb8ae203d4364830c882b17ac20a47158976177a11ec68f04791c4606880d316c51c3e17f854087932d441c683c88e1b2c7c27e470394ce304a30bcf811eba3db42ef86168dfb204c3c146f5844a14ba093c289024d1bbe15482af003a072a01ec03d018a201a376ca690f6d1b9616382c50d9a2b3c29342a396a623a458e82a28dbf114413f43b99b0a361c46f8767038a) (ReplayFast.packedGroup 6 0x13c2094c623029e2d2c01489a114ce01cc01d8c250df61c044598129058e092c0b985ff0d9504a60148b51169a0a8c5a58b4f14ce01cc14086a304aa0e2c1f8812903ca0eb20a7c0291632302c5a58a670fce0a8c5a883f107160bdc4b186b7029e0b1c5e7817314321f2434d414f96961f9c35b80290af2299c08d84f715ae0eb404188db06921e3c54885bf066a1c241b983ee82371b343f389e302361a6c2cb835482532d4401485070545029e0148b4b16a2029c58e8b4f169a04a45a88029169a2d2c47489a10776029c5768117054504a622f898f08962c741f882a302a205541648661010604a458e862111d20fc415185030dca1f9c43b8875101e25844c486cf11b6212c54086950d262b2c24a412994ce1a8a08bcb1d07e22d3c140838b00e619ac0c1803b098e299c52986a3044a0004177847f174618141e081250dc6242a053cb4b005223a45768b1d0fce2d3c5a6828114ce1b342bc8c27159e312455e8c4f0e9a1d3c50b8a15077e250c4d180011082309435184c7150227b44c78621079e064c4d08ba3024a06bc21784a9014e122a02ec86f0a8500a65a8802916960fc45bd8b4f029e35cc7b48deb19b213fc4028ced0c4a15ac5a48e791b8235743d6860d0a6e129c29c8edf0aba3c2408b8b51025200a45a98b4b071e053c57681630f0226a423c818100b9045e746873d05fa155c08b8b371d95045e66c85ab1dce249c31f85ed11ca045c3d4414f85ee2d443e88b4d169e108c0a7412980522d4c5a883f107762d2c3f382f7029e2d3c5a6828106fe06ac0948347120e0a6c354815915221e740a48978825337ac5a88cd907e22dec4028ced0c4a13fc2b58b491dbe129c73c8539169e2d34014814f1aba29cc6e08f090aba1eb430681ab1ae63b2c20085591ed20bdc14389131d1a1cf459b85ab1dce249c31f85ed11ca1ea433c81288537241c1ac835718a106ae5a88b4f169a053c17b87d10845053e0148b53169635cc5678a67157a21640d58f5716a20fc47848e79169e37046f58cd909fe15745bd8edf19da1894765856b094e2d2429c816b03d6156420088fd1aba0174746873d166e16ac77389270fd61c8c472811796b63bcc77a87af0c32151a02ec84315061b345338b510dca1f9c1f883bb13521bd408b81a50bf20ba419c8957125100a65a78b51071601745a583f10dd60dfc4d682f712e200a41628503082212d440687d10602199433383bb05ee1f140a7884105ae2eb40d0414f955e2c3458a87e70e3e053c25e869b0b2e30ea0a7caaf0e3e1b345338a9f0fce11bc2db89e7147e1e6c1868115029d04a614d8b5a805337ac66c84ff16a2192c4028ced0c4a129c73c856b169214e417b87d107160fc402e897106fe26b42ae8b4b0fce0c045a78f091b823d5c25d8a670d9a00a409a8f691aba1eb430687a11d1a2a0c4218071143628642748117034a179c3538d7306d63b2c09485470d41045e2d68117022a292445840718b6e19fa014cb4b0d9a299c25d8f571bd6336427f8b510c9620146768625094e39e42b58b490a720e2c1f8805d06fe26b476f855d0fce3c245a68dc1169e2bb458a8b0d153e2abc3728c49157a285c50a8d5d14e61eb476589290c1a10042ac88fd00e22bb4421847909a2253401440719d1a1cf459b85ab1dce249c2ef80711ed221bc3f087051efe1c9c47282470ae21cc4053c5970afd01c63dc89f9112101765a88edf1bd6336427f864b100a33b4312856b169239e46e08b4b07e22d3c5a6805d1aba1eb4306853707160dfc17b8411101a0c043e8866700e23a3439e84a70a72157417e854d0cca146c1dd8f690fce10242028f09050212ec53387c51ae60a6c5ad84030b56249c3d4863f0bd22da432a8ecb0cc217cc329810903ca067412a800102b226240d08799014e15c214dccd90a8e36146c388df038a088c5ae407187761f9c1a3890709ba1aa45338a91029101765a58deb19b213fc5a8864b100a33b431284a71cf215ac5a4853907e20e2c375862305ee1f441bf89ad0aba0c045a78f09169a0a046e08f570976299c0b580711bd6336427f8b510c96201467686250ad62d2473c8b4f169637046b9816b0a6e299c7ab84a70a720fc41c586eb1dbe157478483bb00ba31246ae87c51d96156407e88fd0dea3a3439e8b370b563b9c49384471ed221e414d84130075111e6b984bb1eae336421c886f16b6150c2a3866d11c901c609a8f690f423a34541835906ae14bc22386f502b217fc1168689025a1a3c34880708deb1ddc37a471591fa200a278cf570976177c437851d0fc213c413745439eae12ec2a1465b8bca3d5c25d87150fc513e632d84f88c9b0bdc48a439187221932407c30312c20e2c197480d96a60e2c38883e08a23144476546a18a96166a200c45517ee15647798ef50f5e1a8420046df9eae12ec2ef85db0dbd1f8e3f085e30fc519265b486490ada09fc22884bb0fc11ece47287ea86030c0449544d38a96134a1e7cb4d0512031c47f88130f6604941e78a089017211404548078c422ffa128c5db04a1200e38d89270bdd1fae7ab84bb0fd517b65b48649097617b23fecf57097621bc2ef86de861b1b3418646df8ada1f8436f47f19ed219523f5c5df0bb617b62b687e10bd913be5a98b1515d213ba3f4cef511c917be7ab84bb0bdd1ee65a782811781))) (q (q (ReplayFast.packedGroup 6 0x2d2c17b838b07ce26b410e800b1b56370413f86e9169e12043de8b8f19b213fc05d814b0f223a3457a855d15262cec17e8741054e083476f854d0812150431182871aba20146768d730a0e3c245a682810fa20c040cb891b0cce146c084876d005202cc1a883530ece17642bb85ab124e1ea415a81e5057a079c12a8067093214ac48f42bd80160af4612856711162a0416880030b320b7c0d142d18bd6194c2f98eca832f2d3c0058b4d16a210dc7b4828101b60b2405183f116960bdc1c583e7135a08742a086231dbe0af42ce8e8d1b56370413f86e909021ef45c78a931676336427f80bb02961e4457a855d1aba1d04153820d100a33b46b9850714ce3c2425d8f57087217646c28d870b3e13d43b382c301e21a3c16087d3187623ec3f7870705a21c4c12a8567108e22244ee8187032e2a045e28aa305060d6a16fc7ef13610876005829916a20e2c2838b4f16960fc403f821d052207cc3f780e7063e1c0437d8225069e17fc17683c707610b2617b86510a81028e0058dab1b8209fc3748b4f09022d2c3de8b8f19b213fc05d814b0f2239e429b80db0aba3a3439e82fd0e820a9c1068b4d05920a0476f854d0c3e1f7417b8d5d100a33b46b98b510716141c7848a9316b615dc2d589270f520ad416f8b4b0dfe2d440058507169e299c1f88b4d00fe08740f9881101ce3da45b48543058a114c05142df831a30bc0f242c9801636ac6e0827f0dd22d3c24087bd171e336427f80bb02961e4473c853701b61574746873d05fa0bdc6ae8741054e08344028ced1ae62d441c583f11e122d3425d8deb086e1f444898a931ed20a1c76f8b5b087215342bb8f570b56246c11189270f52146c15a81e5099a30ba0c6c2f707e213d43b3868f058206341b540db96961bd424480db01ba17ea15fc2751d950a6e27a85d8841f0dc45a7828d05861734107812d15f6282a13fccd90da109466d58ced0c4a1ba42408b8f1aba1452123c2b5047b18a42f48f690a3a13cc13f8f5704a1079625d85e90cb6179427287f083b716ac49387a90fd501ae07084ce801701ac00581db0d0a2c8c5a586ff15aa18c418181e516a101ae00581db164601ac3a3874912862b545a5406b80d62d440ed82a307160fc40058b23047a2b545a5423d94da29ec4d084d50fb215e45918a43145e250c4b489bf0d8a24343f989fd140227b449d89e113c630d4163863280d7002c0ed8b2300d62d2a0edc00b03b60faa0f2c3f1058a16f42ea40799eae01e438a41db8016001c5a883f107161baa063c0c7049900a6333831d059219da005c00b005222b45a586bb120a1f120d5cecb0b3506365488c3a801700a40058b4b0d820eda005c00b0c962d420c0cb2716b5002e005802916961b041db416b8d2216a44154135924a059a07ec6030d2217143cb811110563a343fa810d16760fbc59b82471dce16ac5d287b280172d441f8802907160c0400582f70fa2199c36d860315f20e2c1bf89ad00a60eec1f8830105ee1f4433386eb058a03f416f81b90f8a068207ec0fd07e20e2c375862306fe26b4348882b0b5224145a540fd806a0b5c45581b903421f1201ac60315f224cc0b384a30cd5002e5a8838b07e2336427f8ced100a1894294800b0052180c7848deb1eae12ec5a587e714ce1b342ae837f0dd63b7c4d68623006a3a340388b4d1ae607ac07e8e7903b61eac11e8ecb17d618f433a8b49054e083457a86b108aa23f46ae870b1ed217bc13a892716761c6c2e88ef31dea36fc4aa894d050204d412a869b03ca0afa09ac6cd0d221e5c1f987fb0fea225c4c986b281fb2d44014838b07e20dfc4d686eb0c462d2c0388d73006a3a3476f855d09763d5c66c84ff19da2014312852900163c246f583830c2235740c68b491d9629bc5aa80fd11fa1c2c7b485ef0f42249c31d863c80e31b3453387e70c062be41dd8c49189e053c0298a1b09d22414112882b01fe163201acb5107e20e2c375862306fe26b45a58a670fce00a40538787006a076c03840359bd600a42ad8cd9100a2d2c6768d7316a20e2c1f8830114ce1b3417b87d106fe26b437586231506210c3f380a7029e00d46df8421140a3b2c3c385711dbe3d5c27f86250a523c2473c8d5d031a03f45a488fd0ab21c6c49385ef0e163da2038c23d034900d603881350d0600d20a7c745159e1494452411b8d062e9a053c6a50b8900a601480a716960dd426084c2814f029c5a9802907761f0a053cb510052029c1f882f7101a0eec3e140a796a20fc41c58301169e00a45a682811b8237ac66c8a650f56076c22f82550b8e188c06887ef19da201411e8ecb16962fac2ae837f023604d46b9816b014e29943668a8310860d641ab807105d6143c34d40a79ed23a346f58cd909fe1894253856b1692083425d8f571e1237045a78af50d6209d459d80a6823722d42da8368814f35742a34029969e2d440538029169a046c5a5845f02aa05444e6898f058a1f9c412844502530fc4326411b96a2029c388802980520a8c5a8864b169e00a41518b4b14ce1b345a6812908be230c0aa8b5102a20b246f58cd909fe1b442b58b491cf2263c2768e8d14de1f9c2bc8a81022a0c3407a84a70a723d5c053855d1b8233b4402862102d61cf476582fd0d7e2cdc2d582a1029e1a8c3108a670fce258476f86b71dce046c5d283b31ed2) (ReplayFast.packedGroup 6 0x33b440286250dd21e446f58a050b122a4c29d8741054e08342ae802909762d2c6ae8d73188211a47468e7916b62cec2bb8edf05fa16ac773854d056202cc014800b169a2d3c5a58c411bd612046d58cd91b8233b44028589152611a45ad8a671dbe2d4427f80bb029618943748791140a14ec2ae8e8d16760bf42bb85ab1dce0ac43a082a7041a153473c8d73074635741c589a10a0e23a402e8b4f05021ee43be87750c0a19a40298931036e280c47b405d9ed2017401488e9169a2d3c1408b4b14ce11a45a883a305ee0e2c1f889a10c420b1410f86b5019a0b141f8821f16960bdc1c582810a0e01cc4b083e90a8a094c3d1832f0812101412d842d061e1282066cc250d46263c3ae80d3022e199c0a6866f05ae2e8a02ecf5701460172059c2b5047a028a02ec2a100b9028e76f880519da336476585f3055e167c377402996a200a417b873e80af1b7c324855f1ed100a60148b5315da2d2c05980a30dfe2c7c02b81308147002c051855d1d1a36ac6e08ced0c4a1ba45a784811bd628146ae851515262cec0668b371d9503365a68b4f16a2002c05182f70fa2036c2118f691d1a120466c84ff1b5602ec0a58dc119da201431286e90f2237ac5028af50aba357428a8a9316760bf476f8741054e0c2c2a680291e1216ac7738927056a03342f640db81463a340058b4f090236ac6e08ced0c4a1ba46f58a051aba14545498b3b0aba036c59b8eca81b7028c746800b169e120466c84ff1b5602ec0a58dc119da201431286e90f2237ac5028af50aba357428a8a9316760bf45a88edf0e820a9c185854d1e123d5c47e80290b563b9c49387eb019b23943d48ef31dea1ebc1e087671ae61762059c0a316a23b7c2ae8cd909fe002c6d580bb02961d045a784811b8233b440286250dd21e44153830b1d1a00a47848e7914de3b2c6b987bd16aa11545c7873d166e16ac7738927056a02cc2408dab11ca1ea47798ef50f5e2d6c1e087671aba153a059c7eb0bda157c7b440a380522d4c5a5848901462a0c05940a3801600a45a98b4b092e15746f58b4f090237046d58d5d0a2a2a4c67686250dd2281473c854b01462cdc76540a3801600a45a98b4b092e2d345a78b5105ee1f4405184231ed2120466c84ff1b5602ec0a58dc119da189437487911bd628146ae8515152614ec2ae8e790a960bf476f8741054e08342a68f090b563b9c49382b50bda239406687a88147002c5a7848119b213fc6d580bb0296370467686250dd21e440148b531696125c6f58a051aba1454549853b0aba39e42a582fd1dbe1d04153820d0a9a3c247ab88fd0146033438d89270fd623947738b371d9503366ae8b5100162d3c2408dc11b563bcc77a87af07821d9c6b9827081670a6428086fb0bf5028e2aa81da80532d443eb8b5100162d3c2408cd909fe36ac05d814b1b821d0467686250dd21e4415380290c6a3da40518e8d0616157417b82510592002c5a7848119b213fc6d580bb0296370467686250dd21e4457a8b5107e23c2425d880d1aba3d5c28a8a9316760bf415f40a396a22ddc1ab835900162d3c2408cd909fe36ac05d814b1b8233b431286e90f221d041538b4d04a20834164838b00520e94469812d150618d47b48b4b07e23c2425d82810146357428a8a93016639e428081e7045902ce7ab86a11d95028e40687110b7500a666c84ff001636ac05d814b0e822d3c2408dc119da18943748791054e028c5a8838b07e22d3425d8b1f15522abc6f58281060228146ae820d0a2a2a4c29d80db1d1a0bdc5bb828712262cec3e885d7135a065c10e81ab058a246c33382230a3604243b6802901660b5c1a8835312621c7c30282fb0346000c34d8a0b025a09f406681a883572d340058b4f01462c7c5a880db16ee26b41f8838b0976120466c84ff1b5602ec0a58dc119da201431286e90f221d041538deb140a08346ae8515152614ec7468b3b032e087414c82f70bae3da476f89710aba2a7c5868aaf15622c542838b4b1e123d5c21c81e5100a33b40058b4f090237046d58cd914f635cc2ec87bf035613d20f2c1e5044a35cc231829a83cb002c2d2859d14ce144c5878889111613a4293865d11b6039c39d41ab8bf21b1a0cbc2f70bae3da41f8838b1dbe1f44489828716ee157418085071e122d6c21c8f57058a246c33382230a360424014833d066e1274229872a81b72d3c5a680a305022c345578b1515522d441c583f11506210c4d482f716ee25c43e885d712621c7c1ac83570f02241c3458605184204b4285800317aa29c427380b31025028e5a8864b19b213fc0058dab0176052c3a08b4f0902370413f86e90f220a9c5a58b510716141c5338b4d09761ef45c7820d0146065c2ce846b1d1a157417b82c915ea2a4c59d80db0dfe1f7456a88891106222c12e8379143220ec2d1808312a20eba06dc3f11e1210dc4068f6901b5065e76f80a300162d3c2408cd909fe36ac05d814b1b8209fc37487910e820a9c3de8b8f041a3c245a884bb1cf214dc0cb80a300162d3c2408cd909fe36ac05d814b1b8209fc37487910e820a9c5a587bd171e08345a883f11e122d3425d840d18a637ac21b8303101a2a4c7b48f570a9606aa0cbce8d0aba0b2439e8a9305fa15345ad85770b56249c3d4824681b73d5c28840a396a20bdc2a0800716a2036c16480a307e2)) (q (ReplayFast.packedGroup 6 0x19841d782c70582024e1e38bcf10a9023666c84ff001636ac05d8ced100a18945a38deb16921d041178b4b09763c240498f0919b213fc0058dab017633b44028625168e37ac5a48741045e2d2c53380190c062be425d84e11aba0504106808d162a2ac45868aaf153e2d441f8838b12e20f9c4d68ecb1dbe0e1c0bd82ed00a63a342ae86b108aa028c1c583f10a0e299c231820518b219841d782c705820cac1e3885a81470684112859102d61d7c2f5871b124e0ad432280a30fea024436a8a1b0e6a1b2417889f30392161c49481851869028e1a186d505e21e2a049cb510a8218d431187111ae61f3c7ab820d1dbe3b2c6ae80a319b213fc0058dab017633b44028625168e2d243a0822f041a0064541878710862e9c341893707fe024c03c40a39d1a157457a86b100f209d47798ef50f5e1ec459d40938a761802048c01902d60694245833b01fe16fa046c00b100a33b46f58cd9028235745a58a670032180c57c8b5107e20e2c2a087d107ce188c4d68913050e014c0498b4b07ce1504311808d1dbe336427f800b1b5602ec67688050c4a2d1c6f58b490e8208bc10689ad1d963a34358845500322be4301805315ea0a1c489855d0a0e35cc5a684e11e12299c25d8aa311e20d3c044860702d603fc73c882b0e7a182c3478b37124e1a6c15a89f30c8a016427a82c3047e0cdc0cb8b5b1b7e10e43918f5716d21954111849d0121024e0bd82ed00721d64552837b0c0e08942c8816b01fe112c52b85b109162a04365816513e61fb461a8928812308d41044039935a006457c860300a60e2c2838b4d09c21f541768ac1158e024410b87f50ff6024c10286070342089407f844b0071024e56383f10d3e04dc37883c5102607341704091935a00643018af9181a15cc3cb8687068622dc3c7869b0daa10dc1a2408d935a0064270860309120e9a044c2990dd902165a980190c061fdc30f84d508f62ed458f8755088223c44778ac3086a097c0464073935a25945bb4057924e239415a85ec80532c8c0424019803200a45a5808916a6310c57688e9169e2d3402b828d05f6132430280731ed22fd40f78ac9118626b43db407380522d2c0448b5318863a340058b4f0902336427f8dab0176052c6e08d730da21ba43c881091bd6281457a855d163a3b2c5aa81171cf21cf459b85ab0e820a9c18586bf169a3b7c6ae81f70b3e18dc5ad80b3056a17cc773811f003623a42ee84f714ce015c14687fd0c9226c44eb82a90fde06b42cb81150afe079c39b81b080330bdc08b8057169a00a45a5808916a6310c03984bf00320b0c098809280e73da476f8029169602245a98c431d1a002c5a7848119b213fc6d580bb0296370436886e90f2204246f58a0515ea15747658b550e820a9c18584551cf21cf40668b371dce01cc2638057169a00a45a5808916a6310c0288b1d11d217742058be106c230141b882c3039600645d2820f056a028a039c0290112306c5a58a6716a62c744d181330c4e2d3c6218057118607bc01d8b4d00a22bb4146840b12c201cc46d825702261a5c34780ed0d3602444058a10826311c44c5411780522d2c044810916a62c745338057169a21943518782814727143fe408980ae192c5a8405d85ea09ea02bc057001636ac6e08cd919da201431286e9169e1204014805d16a62c742c48b8f09fe02ec0a58791094a39e47658559169631040848e8d1bd6157439e8a9316b6036a02bc00b169e120466c84ff1b5602ec0a58dc119da201431286e90f221d04153802900ba2d4c58e8589171e08345a58c411d1a157457a8057094a39e4765873d0ab22cdc0444057805201745a58109169e01740148b53163a002c5a58c4100ae12942ae8d731b5633646e08ced100a16242408deb1aba028a084ca6716a62c744d7844908ee21d41df40898d7e16ac15a405d96a2002c5a7848119b213fc6d580bb0296370467688050c4a1ba43c8802900ba2c8c1558e790b122e3c29b855d169623e4746873d05fa299c4d783031ae61f7404485070c422d341f8838b00e63b7c6ae810901662d6c2a78d851b0e237c0c681d7038a0a4428d852107d2099420b41098aba002c6d58dc119b233b440286250dd22d3c240802900ba2c8c2c48b8f055639e45a588f91d1a1cf427f80bb02961e4429b82fd019a1d0415385390d7e0ad40448b51021200a402e8b23055602245a58b510a0e188453387dd135e0fc416285d5088a203a084c4f10c6a3da2051cedf19da18943748b8f1cf23a3439e8a9316b615dc77380a281b73b7c059408980ba13540148b2313422d44283862109b223a457683f11696299c4d786ff0fba190c43a844b133e0e0409c82b30fe602244ba865f081e0e2c0418597050a198462c86f1058e0bb45e7867b091501760058b4f0902336427f8dab0176052c6e08ced0c4a1ba43c88deb140a01746ae8515152614ec0148b4b1ae62d4476f8b1d0e820a9c106855d0a0e0fc41c58963074618d47b480db14ce210c24484ed1072058c0a686fb100e0a94041884e81b73a3459d82fd0a9a036c0148b51169e2d3458e83910e221e8c1e440db9eae036c28a8a9319b233b440286250dd2281459d8edf0166176400e859f03961c6c76581e881b717bc15080cd8b561592059c5770b563b9c158405d80162d3c2408cd909fe36ac05d814b1b82) (ReplayFast.packedGroup 6 0x13841f88049071e0f8410c8af90c0600fc4d680530a120d3c0b587d1010e12fc533806916a2299c00c8af903761a6c40089f30d9224a40d283c7052d01a6161806910762a2c0be833880d33da421280ef0dba122c10b88fb06c601a42b482d480932d2c02b8b53010a00fc4d6801915f2180c02984e10a122d345a880211ed2012410c855f0eb606d40aa83050fb501260108f69003200fc4d68b4b00ae2d4c3b589f9108a180c57c817b05da13840298509010e2d3425f8b5114ce02245638ac300922d2c02b8085007e26b40108f6900322d4c3b589f9011213dc30182ed16a21f442708af900a614245a683f114ce06ec03f83c701260eac1c483d3058e204c1268bcf042e0d0a024c2c306be23ec0248bc71056068c3fd86910d2a1a3c274878f078225645e7872d07de256c447853d0d39022600c860315f205ec1768b5309c2014c2848a67062213bc4f18729161a1b2438080910fea0d0a01fc0570032180c5a58b5309c2021c5a68b511d9600847b483d103761ebc2a48edf19b213fc0058dab017633b44028625168e02146f58b490e8208bc00c860316a61384043830b17ee0fc41f3838f1d1a2d342ae8f0915f2115c10c8f5711fa35cc3e786b10e36249c3f588e51dce2cdc39e8b3b1cf22a4c6ae853f0e6a26dc5f5803f02f606fc5638ac313562382043c9a909120e9a02bc0211ed21dec5a580a31696015c00c80211ed205d431a8b5080af00847b480570c6a2d4202bcb4b14ce00643018af900423da45a8838b07e215042eb87d107ce0c043118669135a22f45a6847308da11c412288131156048c2e180e702da085c116875d11f6316434482c70ce100865a5808d00322d4c2708b510c062be408b81330042188c30e8509069e0bbc4d68456804300645a5808d16a6045c0998f0916a20fc476f8b4d00ae0e3c1f38913135a336427f800b1b5602ec67688050c4a2d1c0428deb16921d041178b53003213841a7848906163b2c74687cf0d6211540b58d7311de08945a8838f07e2157453384bb1aba04c40448b15161a17ac38d8927056a17b432288e50ada3b9c1378b3708a22cec3f0823f07fe21bc7ab82c5044600841dc892880af00645a5808d16a6045c0998b4b011a021400c85d3169a045c76f800b16a613842ae8ecb1bd620147848d730f9e044c5638ac31aba04c414c808914d2068411280570a2610cc0dd84c711f60b0c4cb8bc5010d015e2ae8edf0032174c7468d73100a002c0428deb0f9e336427f8dab017633b43128b4716921d04117830b0d6211546ae811f16a6180c57c8b1500ae2fac470899b02f504ce2708b1d0d760efa098ccd909fe002c6d580bb19da20143128b47010a37ac5a48741045e0c2c74686b108aa39e439e860b166e249c77382b50bda07743f44113969602340428edf19b213fc0058dab017633b44028625168e37ac5a48741045e00642e9830b1d963a345a88b5309c2045c5a687cf0d6211546b983f10aba1e5408980ef037624dc161871b124e0ad42f688e51dce2cdc39e8b3b1cf20ffc14c8a690ee206841128513181a14d42fb41139d960064005855d1dbe174c7468d73100a02146f587cf19b213fc6d580bb19da18945a38b490e8208bc18586b108aa357408f84ef06222d445338af90d3627cc02b84f517d601fc41d8179152a11f428b89510755015e6ae8b53161a336427f800b1b5602ec67688050c4a2d1c0428deb16921f3c3588d730aba08fc0898b3b02b22cdc06685eb00ad047e66c84ff001636ac05d8ced100a18945a380851bd62d2435880e3136e24dc11f871b16762cdc02b411796a20fc45a5808d010a3b7c00c800b16a613847658cd909fe36ac05d8ced100a18945a38deb16921d04117860315f206dc06180dd0c361d6427588f106ee17ec39486d31836081458a8b0d1d1a0c2c27b8ac31e122d343e786b108aa024c1c4881302261cd44db88e113360e72089cd5d19b213fc0058dab017633b44028625168e02146f58b490f9e1ac46b98b53161a2c542ae801915f208fc59d8b37019a3b9c49382b50bda239439181cb126e000c02482210daa17ac2ec8a3f1b7e07c4451409396a2299c1f386b5075a0ebc4d682c705820bb40bd809280af3b9c02b408d96960064046802916a2001c2a040ed85862f12059caf91dea04d449b408d969602345a680a316a20fc41c586d901660b141e4871116c6060c3308445122a05541618083067e0cda059c08d00162d2c5a680a316a218d428381d701663b7c66c84ff1b5602ec67688050c4a2d1c6f58b490e8208bc3e7820d1d963a3435884550aba35cc00c8af91eae044c1eb80bd080a151412d826501da2cec59b80cd1dce0a842f78ba50f5e19e40e589370586247c02486d5095e0582089cf5716960234051800b16a218d476f8cd909fe36ac05d8ced100a18945a38deb16921d0411787cf041a3b2c0598e8d0d6211542ae8b4d00322be4089808d00162d2c5a680a316a218d428381d701663a344028deb0f9e35cc676801919b21cf459d8e7907fe11a40ec851b12d601743e0824082272cdc0668ee7054217bc5d287af126e022c36a884502c103b66ae823f07fe237c35c40b380321aec57c8a831086122411486128147188453380190c062be42708b1d11d22d4428383f107161aec11d82b7077e1d64194820518b2)))) (q (q (ReplayFast.packedGroup 6 0x2d44283807116a2002c5a684b9021603840ab8b4b14ce1b343f382f900760c6c14485950f0a014409680c70726032c093803509b60d040138909007206ec16189a1178a1c7a01dcb5100162d3425c810b01c2055c3a18b4b14ce1b343f389a1007606ec2f3878d0d1e1adc03582170d4e26044ba88fb049a019c161889d058e0aec0b98187142a191c5a7856f115500ee4d0810b16a2141c0058b4b14ce1b343f387c501e2038c07581150076165c0108177149e1bec12580830cb20e2c42740f18216002c5a687430f8a2d445a58a670d9a1a6c4f1876114da03c40058b4d02161d0c5a58a670d9a229436c800b169a042c07087ff03c601040ab843b174503c65a786bb120901c6086870f16ee1f441c583f10632034c4d68405081224e426d84f90dca01c445e868d0a362d3a070cb510216002c07082f901ed03865a68b51023e0384325810a81c303c407080ef0c5a1e340a289a10915047e5a88b4b023e2d340858b4b00161b3419186ff0fb20be4003874302ae0964533825b03c609943188685022a0104548869b124205cc33e862f058e148428d84850665047e2438b4e822f03ac3e4411380ce2f0a085cb5315da2b3c089800b146e29345a883f102162d4c5a586cd159e277416387e700160be43c981150d32089c2bd814f03762a445a7836b066a31740e182c2822717742ba88ef13121f12088c1891045043600589771699042e0858b5315da002c24882a3169a17242158429169622ac5a887e70dca04a43e582d909ae1da451b8a4d169e15ec3b1871882172d445a9874b00161c3400387ca80d703bc0354103967603f2080c6b111a22d5207ec55d05f903e6228826e81872cec2ae8b36807b00f45a640a78c720b3a051c15d13b1024e4cc828481231574066408d814a2d72044c1ad11c9021625183dc80f30b8c14140698382068a012cb4f001604ac232802480771a442f085ff021500e645181a5148e301a01acb4b0b2e1b9a014c8e500472da47ab84bb0c2d00862cb80688033002c17f848f025d002e17b8019004200a45a98aef00162c7460d88e912321d643ab871d096e2b1c5a68b4b14ce00ec53d8a810072188430181391342064c32386868017002c39f8b5080173b2c0148b530032002c04280211696138430180871d1a3b7c2ae8a671bd62014784801b037a35cc3e7805716762cdc77380350e4623945ad8ef31dea06b42ce829912aa25342848049018613ac47880230e520ddc56389d513ae2c5425581b3186e1f9432b8a490ef2226a011c019001600a45a9808500422d2c270860316a2021c6f58d7300ae3c24765855d1d1a20143e78b3b166e00d43918b5b0532142400d8edf1dce23940d68cd909fe36ac05d8ced0c4a2d1c5a486b1019a249c15c830b08aa0ad44ae859f0046030c27588f10e520ddc04184f7158e2c5407e8d5d135a176422b837f1b7e034c26582cd020207ca024c1a1044a29a42c740359e122d4400c800b00522d4c0428021169a2d2c270855d0c06021c7468ecb19b213fc6d580bb100a33b43128b471bd62d243e786b11dbe35cc02b8b3b019a249c15c830b08aa0ad457781bd0bda1fac7b4875b043204840da804f02aa115c1a781cf135a085c0298509068500a601a8049003200a45a5404996a2192c02440698d22198a01cc9a3128600e2024cb51006a008400c8b4b15f201240de8019001625ac4b18ae3056e201c041813f187206943f787c880930124010803516a22d34765800b169611a46208deb1ae6015c5ad88050f9e39e42698cd909fe36ac05d8ced0c4a2d1c5a4853b1d1a18542d5864f0c1e0ae41068b3b0d7e0ad46ae855d12ba167c3bd86d91ed20ab42788dbf07921c44216829480930064010803516a2180c4d08af9169618841a68507037a23a41f8838b06862b8c15b81330fea13a43ac8329040a20ac5f281a507620434563811107de30d201cc6a3098e165201acb5101ee2d441c583f10592002c283855d1e12008400d80190976336427f8dab01760cc43e883e706023b7c67689ad100a18945a382b916922d340248f6900d2002c0108b510fa20e2c1f88301169a01247b48b4b0592336427f8dab01760cc467688050c4a2d1c5a482b90032180c2a0862315f20f9c4d682871dbe244c2ae8f09003612ec2708053010e3a341858d730f9e3b2c358845500722d441f8833107160f9c4d685410c4600845a68b4b00322be4301805309c21f441808049058a1ad40818667010622ac27582d7034205ac01a40399eae015c59d8b371dce23f40668645124e21bc3f087051efe1824393869102d604443cb88e510560d3c1bd8ef31dea043401c8955129a0fbc586864680d3245c6b987cf1eae015c106853b1d962d5403c8275035a2cec0538e8c80af2014676859f19b208fc6ae40498d5619a40ce88130239008600c802100ae2d2c5338b4d05120124010864b16a101265a98aef18862c7427083270e3a158c02889190eb200ec20586a30c0e131c1158049045a211409685f51382282a02bcb510e7e0082024cb4d00a2260c23a81ce807f00443e886fc804300645a5805716a6008460d87590265008600c8b4b00ae2d4c2708af90c0600fc4d680530a12299c02488f1069e08940108a9b158e2b0c3038a57089603fc54080f88043015c5a88b4b16a62d340108f690032) (q (ReplayFast.packedGroup 6 0x75c03d84670eca212410f80cb058200bc140828b048607d402a8095015e027a017c04d00a20bac62e88fb03fa2d3a002c00b0002034417f826116a1000600080030016055c17f800516a20e2c28383f106320e8c039844d0c6a1b640eb8939087610f40da80d316960c041f4834b00420b1c017895f11661b0c4498a6715222f3c4f08aab02ed00be5a882c1058e0f94180800b02ae00bc02080bd036a055c05680cb017e12b45338bcf0fbe013c5e2893b029a169c01d84a280830ec4041807f034606f416381b5001612e4449804f14ce2a4418a86a7178a13a40a685a70292242201dc93f17c500865a885070006075c00582ff07160fc41f480bd0632055c1da8c59014a02b40658083017e123c48a833f0d190006001800b02ae0bfc00280df01ba0364000884116a20e2c28383f107461b6421e88ab0e1e0f94459824b028e24ec16382ef169e087c1da80590c0a0a040ce81fb05f613ea001c00500060084477885316a20b1c1f8821e8043000c06881b715da002c0ab82ff000a03840108b4f05021e7c38b86af16961fbc0a1803b01ae09b42c8858d049218ac47d8773073612e4031890900ee2d440d287d10f960854035403b800606dc006800b01a200845a7871700262d2c0ab86af0f3e0e5c17f81a114461b0c01d87c70fe61fe45a883c90a0e0fc423387d10f96087c4248605133e116c3ea82c7129a2b1c359403b836e002c38b8b1f09c5008600180d1036e2bb400581570c06173c01d8021169500ee1bd81a10dae154c38b813c8043038400180d1072e002c0ab85cf0c3a008407d800b02ae000c068834b0b22299c070861d0b9e180c576816516a21f2c10a834280430df410589a105c9000e5a8807300060084421805d11d2174a010c2150006023c420884500160c641f8838b0042000c0ab803b01c2180c005843b087a136c45581b50f96173c3ed403b917a00642e4824509362d2c0ba8b17008223a455180ff16ee27ac01d89f312510106005815701c205d458b831907e2141c1c58aed05fe029c45581190082002c17f83d706ca021c0454041850e244c5ae80ab05e6010416d40a7818e1c3a047c05d11d2051a039c00b0c461884387405d842a002c0ab848d06320fc4283838b00062bb417f802716ee0c0407b828712261dac26d8b17154622f400c85c917a200ec5ae8b4b02ce24a41d880af09c20b1c041834f1516029c2c884e916ca25ea020c7cd03450086001800b02ae03843cf8b510716158401088431506046a010c073169626844748147108a017421d843d02ea2e8a001cb51169e0a04001800b02ae0bfc1c5850707e201cc4748021108a017421d843d09ce136c45584c9005e013c0e9899c80432d3c1c5800b06320fc428380c115da055c23e8021169e0e2c1f8800b01820a04576815705fe0014069802f02be0c0435783e507d22c8412d8931080a27c43028bf109be172404784cb0421008626d8019061e00840038b170ffe2d741de83b11092077c020405d87e2141c1c5800b01820bfc0138019061e091401088ab07ae046402e836480e7002c18c83f1071603040ab82ff060203dc14384db162e00641878b5c8043002c0ab82ff0d5e0fa4202891e80072a0c01080f1001626a44218b4f0f3e0a045768b4b16a2162c283856101fe09a4345812d00061a442cb85cb058230ea010c0f100162d3c3cf828102ae009c25c8b4b0b16299c5a8850707e203fc03980030d2200842cb8083187604dc16084cb03e6039c01a81af0b0a1262039cb4b000a1af40058b510ac20c6406084b915da055c17f8b170ffe1da426d88bd00320c3c2e48bd30b5e01cc20289a106ce211434540ff800a2abc47888ef0e0503c61c58b5081c3192c5a8407384b6247c1fb8278800b2d44005800502ae2d32002cb4d0016001421d843d1156192c387896912ca25bc4b08431074612e403940c78972180c2e784430ba6160c1a18845178a06f44ce808786260162039c00b0606293c51d8a4510da01ac039800b14521fbc5a580c701c101ce5a785cf170d01ae00581bb0f1a01ac38f821711f6044a002c0730016192c51d88bd0db20e2c18c83a3060603c4005864b0db225bc20e8005144a1e3404380e301d62aec5a680ff10ea288a078c70f011a0a1c3118b4d162e00642e484151696293c5228bd3169e13843018b8700a6085c12a87ef01e2021c03580ff0da503c634881071055021e0058a3b117a1b641d18303169a2d2c5278a4501c2148c5a784e102ea180c58b800b1696006445e86d906320e2c28c851f08e21054043817e81c31a6c5088b0f0e4900165a6896d16a222f4181841d07160fc41f4831917ca13dc4b4896114762bb41ca801916960d2c06380cb076a0b1c5e780e1056e251400240e1834a201c2fc839c819702f405280ad046e2c92002c005056e2aac484817b10762d3c096860514220a041358a70818f038c08b40a996a62bc405440a781ce299c4ee4071807a009a036cb1f00e201b4005875515e22b7c046c007059501c6036800b097206f4578815711d21654053406d8eaa00f4040807116422bc461f826300d901c658f82f70eaa2bc456f87a480d32d441fa841e80a3071c034403b815a02f404640398016109c2dc40278016042c01386230c421c3c5a840279696042c00580e1169a1d0c0ab8b1705f2) (ReplayFast.packedGroup 6 0x174c74684b91eae15743018003001e3b7c03b8d5d089e040c59d8557019a23f449385df00f2174c74688051aba12e476f8ecb1b56000c6b9844f01863b9c39188e51de63bd43d783a1073e0f044a882390bb236fc09282810dc600c40f98065039501e62ed855104de01e428687270bc63da449e85f10f4e04742e083d10396152403f86531d9617cc5ad85d9064a0c846df81530ffe0f1c0f083aa810301e4137407d8732106203dc0271b56336427f80ba80f30004228400d801a2d4a03bcaf116a501d63e58b5280e713845a940718ea62d4a037c4d916a500ce0198b5280db1e045a9406b8fb62d4a034c13916a501762528b5280b72f645a9405794562d4a029c05316a5015648c8b5280a31be45a9404f8ed62d4a026c27316a5012e1d38b5280930dec5a9404191e22d4a01fcaa116a500f654e8b5280771d645a9402b958e2d4a014cb0d16a5008658a8b52803f2fe45a9401d858e2eba00dc4b917c100560ab8159184a2d2a006cb51001a305c00a80c5106d0056746855d00162d44479800d182e02346f580711b56336427f80bb05fe00fc67688050c4a0ae43088b47169212e41f8830102ae1f444ec8f570596004c7b48edf09763c245578ecb000635cc3e781eb0d62115447e8645003600340058b51182e0bfc1f888f3011a00fc4b882cb00262904525837f135a2a9c5a58b87042e12e40ab84e1069e05ac21988fb00c6019c45180151411006e5a78dc10c6e120459d80c31aba03342ec89270e4621bc39385510a1a03e2006c8f316a223a400e800b05960fc418080131ed23a342ae808d1bd601c46d58cd909fe02ec18b8ced100a189415c8611168e2d2425c815705fe1f444ec8f571dbe006c00680011e123b2c00180b317ee35cc3e788fd0d621c6c493802311ca3b9c061844f1ab900765a888e9018a20da00dc8e916a2006c0628836803701c46d58b4f090237042c98281001a23a40008f0911e223bc7468ecb16a223cc0018cd9001613fc3e5808d05fe157418c83f102ae12e418b80bb01a60344328801304aa0a1c0588edf13b233b45a58d5d02962d247b487ef1eae201414e82a70616075431b86b11676030c22a80cd1dce089447e8927004623943918181126d003647480011e123a340388dab1d962d444798003003e257476f801d16a223a476f80011e1223c44778e8d00e236ac76588f300da37ac0068cd9001613fc3e582ff0aba2d2c1f8815709720c5c05d80d301aa03444ec8ced1eae20143128b4705722d243088d730f9e015c3588b3b01861154009809111fa3da40108f691d1a15746d58cd909fe02ec67688050c4a0ae43088b4716923d5c00d8d730f9e015c3588b3b018611540488ee709c223f449380490112008a010c9270f76008a00ecb4f1b820a0410d82fb099235744bd820104c602ec66c800b02960a4c3e582ff07e2055c25c83170dd2034c0688651002603a405889d9012e1e4450282b91ed218dc7ab809d06161ac459d80c30a6211540488ee70a5a23f449386790051004e2f88407115500360628836800700045a9800d163e000c45c8b4c800700ec00582f9169a0034001896b11e62d4418c83f10041000e01d800d161a2d2c0018beb107600ec576847d129e25246c28d870e661ce44db800d003a00ac5af8147031e1414345400396a2167c0dd82c30bf200ec576800b05f22d3425c800d06320fc401e81bb0ece0fc4160859f05861a3c01d8aed00160be45a58b4d0972055c0068d8512ae04fc4a9892911e6004c04c80030e3e21145e2808b11f6067c1e9813b049900f60a9896b11e60082001c02b0006062c088403b80022d4a01ccb1d16a500360068b4c806f2b0c5a9400d80722d3c038800d0016000413180c5003a00dc18884f716a20fd403e838d0712127a01cc00d0002002c01b8809117100de006800b00022d4c06280328057361c0158d84805f23a45a9402b933626ac254400d801a00045a988f311d22d4417f831907e200865a88d871b0a071446f8913050e2d7416d87670772308a006c001001900560dd80ec801b005418484b916a6055c5a5859f0bba13f457684b709ee2b1c5a883f1004206ec3b382c30bf2054c03c800d13562a0457b871f144a21141e9836680432d4c57685dd158e12dc5a589b7003a2fac34d883b00422d2c23e89ab00f1008637b80790ae606440a38505142100565a98b4b003a361c6c285d30bba2bb425b8ac700262fac04988390952269c282401395da210c4d4871e801b2d4416081fb076900160ab82590ffd000e17b81048003000401e826316a20e2c28383f50102233403483b100b602840d18003006e0392001c001007a098c5a888cd0a0e0e2c1fa80810762016c03480a10346031407086970ea2001403a800d002623d45a78b4d00060a0435781d71696204c533804b00de07fc015401380021ed45a6400d80022d440628b96800b00045a880c5172e2d4400088bd0716141c040869707f62d34001c001007a098c3a880c501c21ed447a8b4f0d5e080c0d3881280032d340058157000a1884070800101a200bc12682170f1a2d2c5338013001a005459c8b4f0c822be4001839700720bfc5a880210a0e0fc43b282c710922f3c0d2883b010900be07080051342002c0ab84b900020e5c0688013001a000c17f802716a2141c1f883190c6a))) (q (q (ReplayFast.packedGroup 6 0x143be800f000e000413083e3070a24f400c872e801f00245a7800b169a0a045a58157000a0be45a88717004a1e9c2478009169a002c0ab8b4f050200943be82f9025612cc0688385060e1cbc4558b6f06da10140dc81d105ba01dc302836713521224015400d969a00245a7800b0066003401087ff0e2e055c14087ef169600e45268a3705fe1da4068800f0256009405c8019070a1cbc1f6836d080a0f9c5a88307059a2dbc0fc80e71522167400e400f806600340058b4d00122d3c38b80d10ed20bfc0ab803714d61ffc3f78f69097227647ab84bb00723c240138dab00f61604004814b00362d3c2408791054e2814106800319b235cc6ae81f70c6e14ec07e806111fa1914009800b146e29345a681570082003c76f8083009e249c0214037806629ac0138dab001200340018cd91ae6002c5a68b4f1aba055c2408dc1100a014a019c04b004e36ac03d85810012052c00d8b4f09021e441538cd91ae61b445a6800b000a35740fb8033041a3b2c0018deb0c6e14ec08080610e2e055c5a58a6709720be412d87ef05022d446e088050976003c01b8041149a004c78487d119da3b7c3b489d903363d5c04182a1124e177c02785db008a143439385e31ed20e1401283a9060e2dbc05b80e70ca60c7c02840538336171c67640518a6617ca027c55d1d9635740018805004e36ac0048dc119b22d3c2408d7319da066c59b8ee703ee18dc5a58b51001623940278ef31dea1ebc2f58e7907820fe462e404f804e00245a78481003628147658d731b8236ac2a584d3010209c47738d87136e03d4472401180122d3c0058bb700220322000c00100dd013600082e6809700041694039800200e2024c00100d9008e000802280830004038403f80020a3a01ec00108f500ee000805c806f000460d40318002016a017c001107d00b60008418805700040254029800200ba010c0010079007e000802a80270004014400f80020082006c001003d00265a58001169a00ec01b800f14ce180c1738041135a0f2c00480f301d620ec50c817b00ae0214006817d005a24a2004c001006e00c4004800b001e0f7c5a684b902ae00ec06a8603007e085c3fa87fb04aa004c274882b11f622540338049001a2d4402f81e103be0fc409b88aa80930004004803b01aa002c01b800f07be13a441588fb09720bfc0278845178a29e44ce836f06da10241e58482808f2cec78484bb1d96030c76f80831dce249c472804390de1c9c286804480830024007837f16a1004e000800b02ae299c17f80d301a212e44ec82e701c603bc50d86d5179e10945a882c709ee00ac1f88929075a1d74006801305da124c507403f8002002c0048b4d02ae00dc53382ff0076034c06884b913b2035400783df0c060b9c3cb8043178e1a6c0d28425037a1b545e78b5109ee0b1c1f88059133a21140278a0b007e1dcc028403b8012002c00782cb16a1003e5a5800f07e22d42007c00100761874004800f008201f400582ff0c060b9c18b810506fa014c33980490dae01343cf8b4c8077003c020803b07e22d4201dc001001201f4005803105fe003c082804f108a180c1738053006e026c18b83e30d0e1a041a1869711f606f436a87890d920d8c1b782c30076002c0ab8b4c80770934533824f123e00ec07d806b040e02d45a84041801600c410b86f3049900ee00082e7044e2d340b489d10b6500c6000803b00fa00c201dc00916a2023400540378002174c020860305ce26a40298b4b00e62ca2004c00b05f2000401785d30002188401782e700121fd43fd85630e3a00e402a803b0ede00dc01580650836191c5a58a7b142621043814009969a2684310860300121a1c000800b189a25da004c001169a18843018583010e002c25c8157134200bc1738047000201d401580370d2a2d3431086030b06021c1b9800b02ae0024145806907362d2c25483ee808f022403a8b51004e01fc27b8697169a18843018583010e0db40058047000201d45a8807f09ee2d3431086030b06021c1b6836f001612e4017891f07860ebc120884507aa0d72023c04703ea02d4119823109be0ff42d04089858606f42ca8342810f00040058b4d097226840178bc5009d01d6000802f05ce1c7200dcb51010e009c6d58cd91aba0a4c3748dc100061ab40fb8d71000233b400582ff07e2033c00d810500ea013a043c0271b56336440281ec806736ac5a78dc1090200ca041c55d0199020620187a880f33b7c03c406f8c7201ba03cc557098901867658edf08a900ce3748078805b11640304015801603145a6800b005a00045a8803302a2005401c8b84802b2d340198001002a002c131808112de01bc2a24081969a002c0168b51006605445c24033969a002c00080330016098c3578b4f0062151203ccb8f00062cf2037c02f1646112423b894300ca31345a784b70bba01bc5a586ff0fba299c084845d04ee2d3425c8a8105022d7c03c816f0e6605c40ab82eb07261b8203cc57d0492274c1254077969e04ac238821280cb06540cc8192808b02040008550804b00945a6403185a602a200ec01d0669003e007838916a1003e5a688ab001e0314005804502b6009c6d58b51071601ec25d8cd907b60f341ec83d300fa1b445a380cf000e33b46f588050ba6050415c8b491d1a0c2c57a84b9014636ac6b98deb100a) (ReplayFast.packedGroup 4 0x2f541ac83e7005a005c01789b9138211840184003800e3da425d800d16a2009c00980010aba36ac03d85810012052c00d8b4f09021e4415388051ae6370400582f9002212c45c7820d15ea01e400c8f09124e0ad43228ecb0d6233b45a683f109aa33640018005011a2d2c6ae87ef002e299c37f854f003e00745a58a6700122d3c0058ef31dea1ebc2f583c1065a317200ec721008d0066013807b0012052c00d8b4f09021e444028d731b5637045a8800b05f2004c000801109622e3c76586b11dbe33b466c85ab0e36030c7798ef50f5e0f043b3810e802715740038f69001a3b2c6b98b4d004e36ac03d85810012052c00d8b4f09021e44153800b19b237ac3ff8003140a1fbc3cf8d5d041a07dc31b853b16aa01840098e8d1676030c2d58019001600245a78b4d0e2e17f41ca8429115500667ab82a1003a00340048b4f1bd6000c0058b4d1aba001c3ff87ef0f3e004c74681570aba00642e38cec803b008c49380db1e1200ec5ad40199d96009c0048b4f0902006c5028dab19b235cc0fb86370186370440285d90c9e10fc1578f09007639e2009cb4b14ce00245a78b4d0502002c0ab804d135212241338163009220e44bb812d00c606c42458597006a05244e1803e801f2d340ab800a800f002c17c8b4d00122d3c0958b510502)) (q (ReplayFast.packedGroup 1 0xf40ab898480072d4400a8001018a00b401482ca800300345a88b4d009a002c00382f90972004c000801107e2000c746826702c6012441c800f053e) (ReplayFast.packedGroup 0 0x5a6800100061dfc00a4003802a2d340008b4f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40090000000004000a0000000040000000840a0000824100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40090000000004000a0000000040000000840a0000824100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40090000000004000a0000000040000000840a0000824100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 59, 77, 79, 86, 91, 122, 157, 159, 174, 212, 215, 226, 229, 231, 235] 0x8a40090000000004000a0000000040000000840a0000824100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
