import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21642b819) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c31847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x10a177) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2d81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2644a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1161f7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb255d2b8)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0xb614c2581b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16224447889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b635469893)) (.fork (leaf 0xf61dc39853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xea1541a815)) (.fork (leaf 0x1422744c821) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1dc39857) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622a453889) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de37c678c7)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c638a7)) (.fork (leaf 0x19226444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xba56d236)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc54839)) (.fork (leaf 0x1b61742d84b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1101e9)) (.fork (leaf 0x19e27c4788b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c234466891)) (.fork (leaf 0xee1d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x19222424809)) (.fork (leaf 0x14227c4c821) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee19c31827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b45288d) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d42a835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x10f1a5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x14227c4d897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb6565234)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc21742d81d) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12e25449883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x15629c51883) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021f43d86d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631461883)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee1cc33863)) (.fork (leaf 0x1d22e454889) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x6704e)) (.fork (leaf 0x1be27c4781f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623c45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbf57723a)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf21642a819) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2744680d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x1021c436831) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x103145) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b45588d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xbe16c2b81f) (leaf 0x123896))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x20220430841) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xb4561234)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a224446889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822c456831) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023045e8b9)) (.fork (leaf 0xe619c31843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722a452889) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x87)) (.fork (leaf 0x1be2fc4f897) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbd5732e4)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2581b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x10d18f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233448851)) (.fork (leaf 0x1e61d439863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f821) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842e859) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2844f88f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c638a7)) (.fork (leaf 0x13224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb8569236)) (leaf 0x17a2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742a81d) (leaf 0x122894))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16626c49883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1b435863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x105163) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45588b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc3582f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21642a819) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c436869) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e891) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x108139) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746689d)) (.fork (leaf 0x1021e434859) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b4558a5) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f861) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14224446889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1151c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744d895) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619c31843) (leaf 0x12581a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c4748b1)) (.fork (leaf 0x13225c4a889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc3582f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x85)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de39c53867)) (.fork (leaf 0x3103205409812022443084) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 100] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b61742d81b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e234466891)) (.fork (leaf 0xf61d439863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da394568a5)) (.fork (leaf 0x1da2c45688d) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d42a835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a473867)) (.fork (leaf 0x18628c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x11b806)) (leaf 0x3642e85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a625449883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1662ac51883) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a433849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023846e8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d89d)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x79072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822e45b839)) (.fork (leaf 0xbe1742d81b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239454869)) (.fork (leaf 0x13e2444788b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c434831) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x109145) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f899) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca35462845)) (.fork (leaf 0xde19c31847) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c4e89b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c63857)) (.fork (leaf 0xea1cc2a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2b452825) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb5563234)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a228448889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec39863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x116a2b)) (.fork (leaf 0x10617b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc214427849) (leaf 0x20238440861)) (.fork (leaf 0x1722c454889) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc35867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15623445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11d80a)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61d439833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xba1540e815)) (.fork (leaf 0x1822844e899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842e821) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2844f81f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19224444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xb956b236)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3946686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x131832))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da374688cd)) (.fork (leaf 0xde1b43584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1111f7)) (.fork (leaf 0x17a2744681d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x10a163) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62b45588b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x640a813024043084)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2744688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11e88c)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21642a849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2744888d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a233c66891)) (.fork (leaf 0x108a0f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c31827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x104139) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b616c2984b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a224447889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b635469853)) (.fork (leaf 0xf61dc39833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844e891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x398370680ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1422744d895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe61ac33863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a453889) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x10a16d) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5)) (.fork (leaf 0x1be27c4d897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c63867)) (.fork (leaf 0x1922a444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13e23c4580f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c234466851)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b627c4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d42a835) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1131a5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4b88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x18624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xb6d66234)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d855) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16625449883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1422741081d)) (.fork (leaf 0x16629c51883) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021f43a86d) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a631c61883)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc35863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x73066)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15626c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbfd782ee)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822e45b899)) (.fork (leaf 0xf617c2e85b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44680d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c434851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x107145) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca33462845)) (.fork (leaf 0xee1bc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2744c895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc35863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb4d62234)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b616c2581b) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16228448889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e821) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x104a07) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1da394668c5)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x202304588a1)) (.fork (leaf 0xe619c31823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ee1dc39857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22a452889) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5602c)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13623445883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbdd742e6)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1822e45a899)) (.fork (leaf 0x1b617c2d84b) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x11018f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844f821) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842e851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1161ef)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc33857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc778df)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x15224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xb8d6a236)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1a626c49883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x107163) (leaf 0x12681c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e634c59873)) (.fork (leaf 0x13e2744d893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde19c2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a839)) (.fork (leaf 0xf21642a849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c436851) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x102145) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f89d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1a433827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2c4568ab) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfe17c2d857) (leaf 0x123816))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21d439835) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x20220438861) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b616c2981b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16224446889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xee15c1b817)) (.fork (leaf 0x14227448821) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x19231c62889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1a2334648c5)) (.fork (leaf 0x1622b454831) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31823) (leaf 0x12589a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644b889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1622a452889) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x10e189) (leaf 0x126645274))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbcd722e2)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 3 1 0 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f22e45b839)) (.fork (leaf 0xf617c2d853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e234466851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c48821) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1121ef)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e2844f88f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a473867)) (.fork (leaf 0x10ea1b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xb7d68236)) (leaf 0x1141b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0x122814))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a625c49883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7a0d416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433829) (leaf 0x129822))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2844e81d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3d877) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be36c6b8d3)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a324628c3)) (.fork (leaf 0x103163) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x134838))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b4558a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a2444688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc0d7a2f2)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19e27c4888f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233464851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62744d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ea1d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xea1cc1a833)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de344678c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb5d64234)) (leaf 0x1e62dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc21742d855) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a22c448889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15629451883) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021f43d875) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1de39c678c7)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc33857) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22c454889) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5b036)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0x128649276))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11d88a)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14224447889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61dc39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844e899) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce33c63847)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842c851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfe1dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xee19c2b847)) (.fork (leaf 0x15229c52889) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc60881)) (.fork (leaf 0x1be2844f81f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15226444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb9d6c236)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2d857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x112a23)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x138840))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a31461845)) (.fork (leaf 0xee1a433863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x108177) (leaf 0x110619430))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2744688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x227c579436d90820db21c8caeb0f2e23140b48330871f2e543a081c110fa230a1c6c9350f9a1a1c31e437b89462d7c2524379926607021b8c2d905590dbe57588410ef60da21b6c97d0d1a1b121b4caeb0c0e28c43cc436795da056c278827486cb056c24e4363952a29fa1b0caef029e09821afc75b03810d6e104873f0eee1cda1acc1ed05590d3e1568b55054d0d361f983ef03850cee0e48aec86732a3451f8ad4866f20641984335908e213c580433391ea2ebc47c4331920623f40e8432f873a0e6c0df432d9f323ea2140c2811bb10cae1408dd686530a046ea43258502374a191c2811ba108fe11f8cee863b08fc676430f847e33aa185c23f19d10c2611f8ce682bf057c670430782be337a182c15f19b90bf60af8cda85f7057c66c424b8496330a17cc24b19810bde1258cbe85eb092c65e42f3849632ea178c00b19650bbe1378c6085d709bc62f42e984de3172173c26f18b50b961248c3e849f093c61742dd849e30b2128c251184109c61288c1e848b3044138824518050b2e1388bfe85832ba445142bf95ca1d3a15dcae306090516571814481432b9c050428b8d3220ca143c397037d0a16389871516010a0e6f58ded113d0a066e680011b9d09d60e28aec84a72bac3cf8b7d0f39093661b80911871027e331809f15dd092e65b82091971057e66a8cd702bb2bb40ae815f15de1d745794247998a2ce4663424399e233cc120c19515d908fe671821119c9041e6528ca3166631ea078c107191d002e0058c9f191e08f4005825504de327c0788c5118c231cc005826f0492327c0788ca1190e322463d8c6f18be09d4627423d98ca2cbc63340f1991e311c5928c4880170a04078826f18c6095462a8253188a093c61a8241047e090c123824b047a002c7d38fa51789002e0058bd2847b08f45f0424b84962faa123c24717f1090e1218c08847f08fc60c4241849a309a078c26f04aa0924127825118ee31e46338c6118a2314c6248c41185e30841418245048230046018bfd17e203c45f7428398221b84606428184de09541248c8b191a31ec1398c7318c2314c13acc3f186e2c7c61c427398f631945958c6684e309c45f6820117dd09c61208bf084df315c1058c5884ab09241298c42849309541378249048a09046098c15181a30046018bfd17e203b45f7426f84a2308a12ac24f1861094e1298251049a3092129c24f1865094660d80031839093e61482071855093611f8249182d08fe121823f180d090e123824317ed091e125824717d1092e125824d1f4a3e8c5e1424d80162f42125c23d17bd092611f8245180908fe121823f17e9090e123824317cd091e12382491f463e845e0424980162f3a123c23d17b9091611f824117e508fe121823f17c9090e12182451f423e7c5df424580162f32121c23d17b5090611f8be30482090c7ce8f9b1775090e0058bc8848308f45eb423f847e09047cf8f9d177909060058bca847f2f6411ecae717a9002e5718bc6801300245bd800a847300245bc800a844700245bb800a844300245ba800a842b00245b6800a800f00245ac800a800b00145888006842300145878006841700145868006800700145858006800300045848002841300045838002840f0004582800284030004581800283a32ba45728afc83872b9c5718afa83832b945748af8837f2b8c5738af68373002c56f8008836f2b6c00541a795b2002a0d2cac30015067e52f800a833b2974005419b9366002a0ccc9b10015063645a8006830b22c40034177915a001a0bac8ab000d05ce439800282e321c4001416f90de000a0b6c771000d05ae3b7800682d31db400341678ed6001a0b2c769000d058e3b3800682c31d9400341538ec2001a0a5c75f000d051e39a8002827b1cc400141378e5e000a09ac677000d04ce3398006826319b4003412f8cd2001a092c667000d048e31d8002824318e400141198c6e000a08bc62f000d04563168006822718ac003410f8c52001a086c627000d042e31280068207188c00341018c42001a07fc61f000d03f630e800681f717cc00140f98be2000a07bc5ef000503d62f6800281e317ac00140ed8bd2000a075c0070bc60012074c0070bc20012073c0070bbe001206dc0070bba001206bc0070bb60012061c0070bb2001205fc0030baa000205ec0030ba6000205dc0030ba2000205cc0030b9e000205bc0030b9a000205ac0030b960002059c0090b92002a058c0090b8e002a057c5bd001102b62dc8008815716c400440a78b0e0022052c5050011028e22d800881270cec0024081866e001203ec335000901ee199800480f30cbc0024077865a001203ac329000901ce17e800080df0bcc000406d85de0002035c2eb001101a6174800880cf05dc002406582ea0012031c173000901860b8800480bf05bc002405d82da001202dc16b0009013e0b480048097059c002404182ca001201fc133000100f60988000807302fc00240378176001201ac0b9000900ce05b8004806302d4002402f81660012016c0b1000900ae0578004805302b4002402780de0012012c06b0009008e03080048043017c002401f80ba001200ec0330001006e0028029000d00660028027000d005e0028025000d00560028023000d004e0028021000d0046002801f000d003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x2e1c36645d992ce2e4c4b741af854a2d0c15441ad95d606b459b81ae8183082c060449d893a2bca2ebc7fb15dd17563fb8aee8ba71fe457745d18fea2bba003c00710d9173e00088748b9b088453345cb93e62bca2e4c9ed15e5171e4f48af28b8b27c457945b5847216d22e0c20b0cf1028604f80a085ff000417f4215842a26e209cc2090271118610a84608b7f08443b9403b840200ea0e5c1cb15d90cf6002833c893f127c57944a7894e2bca252c4a515e5128e2518af282f308440bc41c7838e2bb20d9c1b315d516f60d68aea80e3000c03841a983522baa2ddc1af15d506c60d88aea8b73082439b425b84b62bba12cc25915dd0bb600382ec84bf097c57745b78f3a2baa2d9c79715d516c63cf8aea8b5f1e64575459584722b5217bc00915b90ba6103863c84a300242e14047808e182c57540cb85ee032c6568ca30e16329211ecc650d3a319a065c59505d2323c11e82e9191e16540658251190231a4173852f049a0b74138854f05962fec58a8bfc847b31ec63f823d04a1032e63280cb18cd06ae0d58aea868f0d041a381be848f2bcc2ba8af302b6091a2d6c83d0c9e1b221f5c60707d516ae4cf88f88b5300242ce85c28a9f153c60742e985d2325a29ec53d1ed9165e29e8f6a8b2b0ba464c424d849a30ea297c52f18951626577809d05be095a1c5c0e303ee0e2a2c3ca2514520f022c2cf4714963d221c5c2070716021a2c1cd77100e35e22c0c97d12cd15fe6d982d71b6115f66c28d871aee35e46b58b571ac515ee71e89051c7d15c63f98aee8adb0c84253456b82b612922b1caef0aea025c12b456188ce15665168a188aab03842d282ae839b07345764507951a2a2458044a18aea095a178c18b056e0aaa175c4f70302136a172c7770efa070216bc2d710ce2bba139c2bd054909be0c582a484ab2bac0a182c50355092e3bf8781038109262508af2848f13ec283423f840217d20a1c1430e9a2baa0afca2b119503c61f883ed15fd002e1238555047e057c1278cd304960bac172800b049209541378cb3194632d4632827301e2319c65286a3187103c661f8c5301e2319c65286d1189103c66308c4f18be31d464380f119350b961728c6f05e2041c64142eb85e2041c1758c87193a002c65a4555848633f2123cd111a1e155467f82471a0115561278ccf060e0c7417cc24319f5093e17c855505d2327412782eb1911155665882e9192e323c6578ca5166a328a174c24f190a320c1398251848a31aa127c24505ca31c2122c2e90aaa156412782510a9e09122acc24d187915562978c4c8a9f302c30a8c0c8a9736fc0038dc08a8f37e40028dfa8a833b1c4d58ec88a7f3cfc51e8f3c8a7b3da45498f668a773e2411c8f8a85df3e440048f9285d70b9463a82ef0a5e095462842e585d614ec12682e48a7714bc62742839bda0a0c57983271bd5095e12b8aee8a730de44b2453782a2074c0e6453595da075c026833a8a630ef41bc8a7c8a5f311c04f8c48810f021c03f452992fa17fc46141c995022a0c49983bc838b2bb40e2804b0391149e303897d118514964be86071185148e54887b51501148618c834105fd147e40188010661146648385188a37192c3f145199212074228bc67d0bfa17d228ac9ad1149144633d867d0381143e57786550dee04cc3fc450d8a16206c1cd450b903a207c198425d95de0974284c09703850a1e1c9828684c30984577450786421272282c79b15d513e637c812509d71c140e841f183de07c40df44e9964208d2273caeb03021366575814103a606c226bc267028208da26ac55104d608ca267c15904ad13360f8807e8997033406881be899311bc23681be898b137426f8afe824b1be409286f484bb095c12e804f098309a40e144b18e461c9458044ab93fa27e44fb89fb03a21c7438f8b0089373c6c4ff8f1c893328ac50c449785b212560be834e8927129c59e84a0891f26444ce8b00879f15a41e7448d8e521cac580448b8f521eb45804379926a0de2244c93312cd121e7b785791ee11216340897089071a1c49a896688b713bc22d447d919e05bc46344799676072a23bc81316010f1e52483c688eb0cc446344739a5a350a22fcd7704da35e222ec99f12e1116e190836a88b319543fc445397061bfa1e0caa307810e3631f838c880325f4200444395da073c59e833a887b27b45d789f0886f1d0439b44239ea208847a9442192fa0e8a20dcb5105490eb616983ac882f3a341fa8e8e881b398473a440b9daa085476b43ff9ee60ffa204c7fd15dd0e4646288fd02ca0e42202c3d702960fe2200c68d12d1054e0a98f7c87ff054c7bd43fd93f227dc58043fb954a2a8458043f993de2bca1fbc2a7169a0a8a1f5c8410cfe1b1a1eec8db11890f6e552886115b9058e575879b02c61e621ebc3d715d50f664f78af28297052c57543d782d6059c3cb43d391160aea1e8caed06760f442808a3114410f4657684f706750f3e0f9854282a73ddc1118f788297052c0a98796879b25f434089a312d10f2e4be83a28793169c4be83a2878f28c451043c58fa61f440e043c3920228d446243c1954e2c021dec7cd0f9607021d7c6870d890eb610282a2839f073c57643a595de1ff45d287f487471a041cfc99f12d10e760fc82a482cb04cc0b281d0873723fc4808b0087331b145c686c2872b)) (q (ReplayFast.packedGroup 6 0x286238fcefd1e263c9a38ecf4709fa3d2208ac103022a1bda24bc2bd092d1c6e40181d08e330b6c57f47179aaa35aa38ac8030ba51c4e19881d1110a057a302c9c302ce272a282c605118a045c282471182da05842eb46f191121bbe461810f11951b2e30187050d951bae51586e08dd3181c51d88c282cb1c140b246e7856a0b3c1a7458995de15d40ad85888dcb1c0c32586c88dc319e434f46a386661a8a342c68515dd033e06780d3037d1b7e41d86a710651b764ba898107f91b6e5218a2514411b664e486790216044c2d946d58e9228344e046d38aca15dc53e46d18eb2175a0f1c20503c51b0e52186b5944e2882084c09f02121bd2310c331101e1882359c5ff047d1ac61cb81f1037e00f411746af95de099c0a782608d5b1124064842c887b10f457946a985a60aba353c7790eea0702300c601047d12c609f815702710e5e1cb80cf09611a9609f817b02711a8e579815b0aea091c47c88f5064e13f424e425b95de09a404b825a8d430744198889311f51a7e4e589c9110a1d240e84185939206144e1469190fa173a347c77b10651a1632a88030cb310245cc85d283c7035432c41dd83ba078c1a6467993f627f40e8467788c619d65488a7e84c32bbc12f8b2704c111e65768479067519ce2a68a9314fd19c63bd8a2d14450b4616882e115fd19be02180d302fe00ea336c31f05fd19ae42e8aee8cd3074c0eb834c8ccf055409c466588d611a40df41a983522cfc0d546638366197e0e981d70385197607084490859196616982bd02fa0aba249c49315e512c604d8083096115663bd85588caf2a3c53f465386920d2c0df4621873620241984617882e3a6a19cc97b0472213c19c46139dea3c42305cef51e150c967738ebd064917ee7348e828bef39a473e45f59c8639622f9ce171c59152e70b8e328a8f152c2a345f19afa36422f7cd7d1b2d17b61848d668bd735446b345e99aa235b217dc2fb1a85080e1018d1e8aff341468f453f84063462191cd051a310bf617e86171d510bf617e86131d290bf617e860b1cfd0bf617e85fb1cd50bf616e85f71cb50b7614185f51c890a0e141857f1c5d0a0e14182dd05fa0c8c6f142838506386216ec53f05ba17cc6d4453f8a7a17c46c9453d8a7617bc6bf453b861217b46b44309861217ac6a9430985f617a46a242fb84860c24697424384060bec68d420385e6090c683407f840e0334042820300fd0e3610386530719140e52c875288af2b3c508430d88ae0c3223dc50308f50916122862084e3091464982710a7e32aa179c24505e614ec64a4423884614f230ec4230c39186630c861c8c9f3c64796464d9e2e3cb2324cf191e55191e78b8f2a8c873bbc781463f9dde3c0231eceb3065518ee7448ea08c733a2474f46379cc239da31ace391c9d18ce71d8e4e8c6338ec728462f861e388a140cd9d050118b66cf82808c5735d46c446299ae63622313cd751b1518966a58d5c8017002c69d4623801634e2310cc9305e50916310824518d918866348c8085df3e04177431d9efe0bba183cf811f090be67bf8f848197032c69142cb81963482005c0cb00163492127c2cb1a11032e31082f9063a0c1c065824f19a118861658d0c8c3f0b2c68542ef9f060bba0a9cf7502a514f67b2853c8c3b3d8c29e45979ec2165a30dcf5f0b2d108e79d84228c333ce4211454f9e6e153a2a0cf350a9d14be798852e86573b1419543299d860ca2205cec108161504767440b88163b7230bce910c2739ec305ce670bf7395c2fbce410beb38ac2bfc2831c290c3e6f4830e8617379c18543059bca0c122a3cde105f90a0e191857f0a8e377c1418dee8a8f151c6fe457f9c0e3822140cdaf05010bd66d682f485cf36ac173454b9b4e0b72191c5f30646152c6d2857f1b69152e2a58dc28be7363c2f8cd7b0bdf35942f6cd4f0bd735042f4cd2b0613345c17dc2431a050bce6548270848714fc121830905f6332465382f28487090c67a453f992214ee6348c7c849b2ff4126432d97f60932177c32d05de14ec7c742ef85de3e5a196c32d0a7e14ec7c6453f85de3e52211c4231e9e14fc7a2442388463d622a7c54f1e9a14fc7a1454f88463d5a297c52f1e9614fc7a0452f88463d52195c32b0a823b4a195c40b1dc10ca619485411da10ca62058ede864b0c942a08ecc864b102c76d430f861e0c941418df6864b151c702430f9c0e3842185c30b061e0a0c6fa430f8a8e380a185ce071c1d0c16182830b050637ca185c5471c010c167038e0c85fb0bf418282831be10c162a38dfe85fb381c705428185020bf42bf8dbc85fb152c6e542f586560bd42bf8dba85eb152c6e442e786520b9c2bf8db885cf152c6e342dd864a0b742bf8db685bb152c6e242cb85960c3c0658ccd06090b2e1218cf884e309c418582fd05ea332a138c24319ed0936173852f049a0b7413882cb0a9d179e3a187bf0b710e4609983908bcb000444c88748bc7062c13945e184722b522b6c207010601fa290caf30aca15b228bc0010a4113a6133814109d2135a266c2010a2d10de10484368963081c26644ab93ee27e425884aa8bbf081c042838300fd00260048adc87b700241ed45c385720d62279c185031a231a04cc3e516be0f9a043c0d9040e02641c181f7010d112e27980090896166c2e145dd87d22c8c1f145db8d8e) (q (ReplayFast.packedGroup 6 0xaee44582ba92d72924338495b9d2e25664488eab0815122e693848b1a5107ae69381eb1a5100d601a8039046500c601880370465255e0b581d092ab0b5c37c4953933e25924a8ce3d16ca38fa4a7caed0326243a4a6c99f0de9252e4cf897912e1020604081c292932bbc6b085831ad63602431caeb0c0e218a4a3caf309e2128c5af890a928b038c329471f911e1c7a29bc53715d9250602281d7036924fe4b78b8f12c9130613384c0927b0e2449dc54d0a8524c624e8079094924b606a8872925324a449681c0925f2a44435457d9b0e15f46b08d6a92470aac59482a2924324ac4cd8964923b213448b448181ba00ea23fc47f09020f7a48dc4650cd924660df84cb0075245e4be86070d8d133e5778575099d245657582bd0b79244e4478efc92230c842ee490f89ee09d241fc83f146e1652486caf309e21272485caf309e21292484c4b513fe2bca483caad150923d61f28b5b07c523be1dd8b1d076923b64bf896691d7210409f8aea91cf1fe400181c291b327145ca89ca91a71f1c5558a8491832bb40e58b17039922e609f82c5045d22de346897d12cd22d65188a22831b28ac0c647df8fbe0702459c2d70bad0db6303836c91632aa454248af829a061c09c48ad955629f23c7c5a701aa1e3a455c37d01aa11143f044eb8e0613aa454c6f917121bf2453c97d12d12296117805f0465228e04981c28ef32bac3a58a2d0b5d06ae01b8031045906260c481aa8d2b1a543bc88a18c2218021d8c3b116ce0eca44fc54d076522764cf869912c9226e4bf89ab081e25ba40ecaed02a2074c0e5463d9116173a127c5851a2a2bb45758d010eda093c68e8d308a5f207431e43259dc62074192432d865a14ba205c81d0815187e2c2861e8a8f1cec2a343058e760c1229ec585049a14f46cb430b8e760c2a317c73b0c5d0b2e2c282ca912f16141274203849a161410140cb8b0a032a141c5850e76093414145ed8b0a09342f6453b8b0a093429d42dd849a161439d82dd1cb114fe12685850a7d225612685850a7a364217dc585049a0bea121c585049a090a179c585049a0bca083c585049a041a184c585049a0c246b646258016189230cc32d0c31108e19684228c3b0cb430e454f865a153a2a0c32d0a81190e77186428c7f3b8c31f4329903a0ca2195c81d1d6a0caa448cee31dd5223e7718eec911b26342ca415982b204e216ac2d50b85221e349893512c9220e0ad825e91030aac59882ac87f3117c6c2439595e6074433c889307f10c9e193839490ff249449381c090f7071c5a281ce90f335dc13e8d7890ef1b4c2ba88758f8e2bba439c2b9035d21c6652870b1945147e73284170a3d21be577857502b60962436c679087921ae33c89c890d3064c433c2d30555218e42685ae90bf3c6c3fc8f1c909f0b5406382a88c1b09342c28d1505f517e64cc8970847f18342fc823e909302241348236908f2bb4169882f82b60732414c2d3055920967188e131c3520660a9861b07fe20623e2c5d1173e15c2122c85d0f8a0912411c8030caa1752410c0d5057216940d7481793fe12dc579450189ee1404311ca2b1441002e2c286231042344c38e881700152086165800a8e3b1db467f4585998a050c663432d8b0a2bcc38e8aec849b0934304832c903b3ae44c78eb690333e1c1774817849e032a409c6930cb60ba2407c0c705b21d32404caab1501136e27784da900f2bcc190880589de12723ffca770b8d1ff60c481128ff7048c08c86f48ff3283450581d08fef10e421d8afe8feb064c0ca8a188a1f10fc216435f95de195428785710c220d7a3f9c97f086a176224bc0c7092d198604f866107c51fb65558a848fd726ac4cd83e889fb13f42788a208fd30c5c1f785dc8fc310d421647df90fa270a3eec321088a0fa23edc6930d2e07021adc1c10eb60d6a089c0430075040608081130ded1f6637d80ff0de906360e8869f110a063446547cf955a15dc1f447c98e0a180c3658b850d8d1c5657786550e291ef6383870916011ee638186550dfd1ece5798a491556224c2e5818d11f51e8e0e8860f09f11e7e38186550df51e7627884da8f0b2bbc5798aab14921d643c285c48f3723244658609147a06aa3ccc84d0c0e0e623cbcaa700111e560c9879385b20fda2f0ca2f0bc105de462817711851e4618d82fe8e1f0c0c51589c28e1b1c3c3868b008f1f0af40c582a68e470cc439181d08f171274252831700ca070a3c4c33103a22214465478795562bca39ac73511951c9616987248f0b05b42eb41e99a4e07a469447839aee20446bc451f9cda11667408e9684e32bbc198851f08b1091632d8570820f09140838270824f049c176477580060d323b9cd270f4e34a23b8c65b03811dbe78d8a0d1e391db669381db1a511dae77c8f0e8ed320540e847679ad61d966a68d548ec70b64153473985ca1ce23b0cd77102a35e2004ca4d00111d7e5188a188ebb010c3a74757863e12723a9c4fd15d90d161a2833f037d1d3e0fa81f7037d1d3615e817d054d1cee6ed888b1bb91ce639c85b88e6f26ac30783328e571ffc395472d8e5a2bca39acb8111911b4657788010da11cce444815e8e6301140e1472f8b720702396c31f09251cae4028b008e533a1474d472785b21c960c982a28217042c07e86f68e472214463410d8b5e04342d8472185ca) (ReplayFast.packedGroup 6 0x8f6509823d15920932306cac9047a18322faca130be914f611e8ac90a7918de5098636881b284c2064203847a080a2f6c23d159217b229dc23d159214ea29fc23d0a7d189611e8ac911290bee11e8ac905f5041e11e810688e72b242394309959208f4184448795921892005cac90016352c6af4153890e054a1ffc48707fd2bee5098e5c95f32b246a44af79592351a57aca131cbd2bc61258a2291ef224c3508b8311ed114e22986fa90031844479450d95da074c0da43378a1a0cdc1cd46cf8cfe13ac367471b90021c6a16ec68d10650a0e5648a13047a0a0c2fa857d05b92066243861d10312ba622f8d6095cf205c10587f895cb2a4c04783b0938b050c4e24ae39b0635342f54ae1811e292a56fc0d508412b76516877b14312b6e51e85bc95b3205c24f4ad7923e195a486c57512192b563a1873a95a7267c4b445ef8bde0b9a4caca9113292b463328542959f0e1448f83b8959b28ac50c4951863e0f8a012c021004a110a227c44f04a105360328061036504ee0a6813b027121d62ba88748afb389c4a84487890e15f45798f6f156a3dc2243c48715dd15f67b785771ee1077e6b8857c83bb07740ef80f095971b245bf86cc84fb09f413c81c28307060c5764ac99a7a07ec69f43f995de358c6b783f88bc7169c2f147d792263c4a281c5030fad245e1a683b490971ef44258916958f13a456345f18be2151a03fc09b070601fa563c4c10386023411b4ac593f62362561c3e7164e0fa2121c23d191e21c412142f3847a0bca473cd571ad6239a55fc8911c690f7e0df809b07bd2af651589ca85e721c41794abb8bfe25f44644ab78b4a26d22dcc77f0b712ace0a189c295630adc0fc826e83132bac0218188955f011c4644a9f87e6025404c4a9b8d3a25f44cf897095330b9c6c08d94952f0dfc0df4a9580c6070a539c1f90b4a20a21f0c3df16ce0f821acc2b706b125665398a7c8a3f147c4ac4a89869a1fa41f280950385286e0f6888085cf286c173424d943609322a3ca1b0a8d0bd650d82f48c5b286c316428194360a02141ca1b05050b7650d82dc94e72e845414a71950e1ef24a5c681129529b6340897d12e129ae3a484ea94cf0dfc18882fe94cb29245104a63809601040d84a6185a60a8a06fc0df00a600ea527c88b13962a4c5274a5f8a9216d252ec5a312ad296e4f7818502da0742017c3e9005e0f7a52cc5650aee2a0252bc2b70d5129563928aee94a70df41c2896686c7247c1b14a518cfe20f441947659b0a15f42c1876488370a9c20d88b2949f07e42a14a4b95262a4411748179212205c0e1495790d22ca439247ab9a4e1eac69448e788be3602421c81711cd16c608689570b6120de41b88431601291600281d091cf2424473480595e62014277805b80b6129a51fc2c905ae0aaa402c80515e52436579815b121909ae135826515fd0eb60ca83ac92ef25dc2ec4a358f7e1f040e04a338eb616e2514c2e504962bac57682b7035d287e57682d303260d9a50ec26104ce097250dcda305923682065c0cb1a2a3472509ce55070a394a3a9c7530d13292457945138d121aca0a3ca93151e0eda090c121028e07020f7ca930a262a020acc1ef08ce0562508c08f058a08bc5a5822c940b2bac02382c50365280e00f81b291db231c5bf88ca8cd710d447642af85ae0abc1fb81ed0cd501de03a8077077127ce049807d07710c4e18982fe93e32bcc2b3836493df27145d589c893db07640ea8afe93d7070c260808d006300c401a8029018127a65108b9d142d278e2d38193055d278606a82bd0837106c15342f795620bda4eecaab0f6a2a4454249db856e1d3c15246a983da1aa24e6c85d0cfe1bea2e9c2d705a6174a347c85d0cfe1a3a4e0c24b10ba26fe33f8832937b216c38386fe9373023c11744cd817213324dbc4eb115126d615c80d505491ba643e86e892df04c44b749b388ca119c42a49b1846a2c8411b4795923e1c820f3c0e10f29077e0ef81e70699133617284cc935f35dc13c8d78911f0ee459083ba90530a9459682aa8e432a3c2c2462b945a1c82313c62b0c4e35dc6bc8d6f1ac62d5c6b0473b9522270a362c38506fa2592321c977123e25c2098c6c702621b1231fc2b903f20aba2c2ca7f174a2a0a205c19310510cae0788aff0aa20ed2192c32b06490c16195863e85cf0b9c18242cb859634d2065c0cb1a6d0c964478642861f223c77f42fd88163a4c756424d864a1cec126858505f90c2e185873b061e38924bac30b1c4122461858e1e8817102c44843299d620ca242ac0e312e90b26164885515d51e2e3c58af28ef3035c3bc49ad83f622b2436c86d15e5261e2d382b901aa064c35448af827622ba411c82315dd0c0e1818a2b11951cde222873683c716940f144b182f612c22b5caf30ace15aa1a0c341130d02de05f80b6818b014c06249a792661a4243dc87b15d91ff606887fc848b0914577457f8c3e15fa1a7c2d710ba0d3a4d2c37d0fb91f163e28aee934728c40bb499d88ca119c0df49958f7629fa4c5c603119126262318af2930f11943c849839d5e0ca24c0ca310c0e230a4bac0e5037d25be0bb81d0920f035408247798cf21d244e245fd95d617f43bc452f857208ca1adc7b5120d02de05d80b70f620d6a06cc0d901ba06fa089c52f0c7d0316062817f022500a6014802d0465)))) (q (q (ReplayFast.packedGroup 6 0x1f1c4564bc18f8e29f25dfc38506fa1762242c97d125612125dec93504952eee1c283ef11dd2ed61a688ee95d30b94511484f83ee21ca305c1fb10e517be0eb805108f117864228a8b0bc117a62c9859f15fd11ce15c81ed109d0b9e179861f1a3a2d5419184730bd2353429d82e715d217ba2a7c54f0c163c924dfca8f14fd1286577815b094109ee16b827a872721743e389be85ff0e4c17f4b91881a18e2171c2e304a11ea60a781c28f4f27b40e64719859e1c622dfc7a70b7d001e42c87a9000d00c6260803103851bf637e8b910ded009e0328026937f21044df42df85be2bba5d9caf302b6242a5d8c18f037e015c1b341e183c2070a03ac07d00e92eb651689c2895f12cc2578afe80eb01d424f406180c208b20c7c197031d09ee0ae827484ef09ec13b81c28b6f0dac48288ca83ff07fc2b6416d8e8e27f44e34089821604042db4031811200c20b0c16102da17425d4c07b09812e9e0948070900f2bcc2b28806850b27dc4fc828497472bbc2b3815b04ad220e5778567110518fe2d180c70c7d063e0c781be97431114216444d80b21134482836a8c7f064c16c863e8e6f240c39b4af194562bc2522cd8105e909f64088a4504f92e7e4d5896896c322445b04b9d8c061c143634b9b8e16041232cc65915dd2e6642e8b06972b00d40e14b9385921b1a5c7c6030d8d2e363a789e29717392c31b4b3198f6323c5988871156d2e263418596956f17c42c18ab68bdb2adc2f685830be12ac606a874c867f222446142ff867e0bfa2face270af617d2287c5a5056e2d4a1d0c33f07410bbe32a840882a7054c177446f907a0b72218c4310a1d06ee57581bb0d4911b6237846d15612e1e32d86f485e30b5c1784ab190aa2ac222ec69908b91a8619886a10c1e0cca194ce97065106ee09f81bb03612e162758aca94370b4c50d4b2996520ca24f0c18b13c12c264ba8e3494bf01140d642cd859a297a197c4c9065d061e0c3896c82b3061c0ac43cf8a9a0e041e74b0383821d0c4e1431d95e62aac584885d16062c1a17cc2f906392c265798b0916d525264a48b329707041c1914b619c6a2be67258a6690cf05f443347c38a9a023c11945b98f861cf43aa85b88aab1ebc528442382fa2de21ffc17d0aa90cb677d8f0f1e521504211815305de0ffc1968f250c173bc43054af79c262b8a2f4cd4d1aaa17a45b04af5864e124a571c54b169e15ea55bcd4d0a7617c457485468f233c6c4218f1c8d672ab454243a187421e42347c8410d1d19f633e86b28c5b07e455b430b8c5a0c2a140c281061518be316862e860f0a04317415382a60c1a17cc15305f118de57a8636956b2bd47394a6795ea39c2165c2cb15f1032e0658af885eb366c17a4a579a662bda2bcc57715e62ad42bc8aee943b2874577494b923e252a285ca490a1524364868af2899b02d4266477981ce1de24c3c1ed130d1f560fd87d4915f0c04533437b86f62bca3d8c467115d05160a18144857f050c15f46258f622b8a090c0fb024105fe0be8a5682f705fc0bd81be8a8f18942a34b81811a0302517c257005a097a473cd810bdd1ec651788e68a7b050c11742e78a7a0b9a2eacaef0eb61ec42ea4a1b856e286a5bec6870d1607025bdc0f903812de615b81f905552c4e23985e8890b266c242445988b20ca22ddc1b1162616ea127c24f15ed2bee7248afa96e3185422146d58daa0cc2517cb711b010b0619382c085072bb468a876d0505009e01383e890a328bc428888c96ef10fc57f4b758d0a1b440e84b718b06358a5b6c1b30286270a2e5caf313f6224c2e54b6b81d6036c074839496d30c3c7894b67899609ca5b2c0d504e52d8e7188b4e96c32b8c22f8d8096bf1d4c3114b5d86fa03c404c4b5b86fa03c41f44b5383f211ac2348b5296b309e40bc435985a60d625abcd9905e9020678d88171e39009e017802701012d566988af687bf0a1c1ef4b5390aa0a92131c09704c52d3e7238afa850b0a1433c4b419b022d025a2c14103652d0e02388c285ab031c16a4b419c6236541738e1a966f2d2c12c423184622cdc1194b3d88e6355a59cc4730bd52bf61be8509869a14222cbc65515f90ffe2cb83fe966b391c57d8e6c95c7355c6b089491ad62b8a4adce8112b514261f483e5062a1422599cd9505cd228e1f4802f11452cc663d8c8f10e217b217fc31905fd155615b81f90aa91e4e0708792965f180c4624b2d9492188a595cf1b15ce3c72594ce6f1d02105c74b450b8ef622d219bc50b066d0cbe19781be8beb17cc2fa495381aa1a744a94b258d5e09724d6c1f903da26b45774b2385a62bba347c7c70d1d2c8648f894a963f2c0c58f416395d6181c51881628e4f038439342b1859e0ac41554b0997322c2258fcb09160d2c760fd87c7056e0a9258dc24b1619155616c8554962f26ac2248b069033153c40c4b1582ba050c09c4b1181ca1d3a587c1ed10d12c365158a22961718540e74b0981b603a45094b078f3e1e8a582c0db0f452c0e06b80e7142521ae06b80e70e9221aa0acc13f02b12bf607480e709d61bfc5c1879e959335dc13e8d7894272bcc33c85cb087a224c3ac81d092db04fc09c48f78eb210f244ac20b03a1120647b81d080ab015424042b385660b3c15546b38c221aca28bc2b3054f0b3c153432f865e145a30dc61b07fd0936340899b12d9) (ReplayFast.packedGroup 6 0x4e60ab813883771a6c0708a49063906864fd8ba2827307340d08138834710fc56140078ea623cc30a84f115e60f6c577829f05360a4c1448945097a23ec0aa8667120223f447f8261039e050c475826d0346263445e88bb1386271c53883fd000e06ea0d1c1bb1476068c30383eb080a13aa267caef15e615d40c784ce974727f45834a1787362a2c44649cb8c1e2fe2441caef02b62fbc4418ba3005a304202fc05f00c606c24e2c15b0c2a2edc1b38a168bb7222c2ed41a9938a23644e58a3d03512c2e41e8b0a9847308c5764c27910a190248ac91515d5040e08188fa984b03a406d86ea8b931d6457989fd0b91308e27d82748b672bac30385b28d4b05543524c218c2a05744a74c1f8cbe2baa26cca3d145a1362557caaf046e013c0318036976f18543a98274972f272c5cb89c692cf25a45db8966983b1d2c3d04c1b8c2a1be21b0c26706c10b9e3b682e69833196c1254afd888a2bf20f7c57903dd2c6642982609617192c565486394761d2c4314af586f222da33ec7810cf92abe02e8041006d29e657681d70e7d245630385ae912b216414547578386197c02289148e632eac46246d191f20ccc57a464f95d60b1426c873112290cb6327832c8ba3092c50c45218eae2bca184c93512661a9a0c7caed15e6056c2788bcb012e063c18444818fb625a2204c81715790d9655788cb147a06a2138caf309de118c290412f94922bcc576831f06c904b62eb812f0ae1047e2048a790ba101ae08f812d00d62c2c37e42598d0a1b441388480806f2bb40e68b19039d00ae015803704b11dce3b9889503c120860fc8820982f24cc49a82e5143129863bd824114c22bb260ac2410ef62bb416982ac8b972bcc52485ca98270c5c1f783e29823214c0a881c2981f267c5364c0d92f625cc3954917914a245a605c08f04a526fe1c08a7e924b24944df4c0995222ee2062c34b01891cee51d873a91932eac4644c0789ca13d457f4bf992060cca5f0cf0513aa3c1a2f7c1830ea617ba5c0c74b145a06125a3c9c702862b8259bc37d17d9095e59b82568d8b0df43f0465d8d8a1972117c08f045e2b842a68a8288e7025c5c042d588e62d1c16a4bd182ba056c2b84bbb81de03cc1d94bb18af215942e34b7f95d61a9c2d743df8aea0f7a5a4c99f0c8509462cd82509353191456543db93520f6a417caed09e220ba320cb7f11950946223825085d3190432882e8957306043ce484983da0ae44244a0388be1d8457742a5859220f415242cb8596349c06588971a0233fc5a48d288aef2bcc2bb8ab889c328f4270453d94062baa1d4c3a90a792e3606a8b8c93832ec4576480b8f8e27023cdc7350f351ce605d873881bf063c06f42fb923e2eea15dc2fb057514162828aea8d6724ac35945b590822fe2289c0bf0b6902d605a8512837306e440545ef8bde2bb25b9cbd115d917864c685e0859b10ec166446d96e611b22aac85d0aa92ee65408bb914fd02560458094902b24d45f0427d902a09f2428ca8d10a10e8623483a08b9f24cc2e74b7796ee2d6a602c01500220782601c01b002e0782600caed02fa211a35aca410d690d963a98a4915e615d41b24bff94922c325feca931522023c45c4b1594922bc22aec5730aba27b254ac34d158506a60d48aea94732a4437045c593922c542e2459594722a2c2ca4a71951629c2429c1cd17de2a522cac8530b2914f644583a70a7a270a154c2c910820aa240ccf231eb620624f0c5a713c12fee04786cd07652fe61648b0e8b6b2bac1728a310b692dee09e8b7a97ef10cc21789ec97eb222c1d9417984ce074c0bc4bf38f762a4454047558326169c4d9879c8e7f014419d453595da0b6429a45b58e7e218a2c7c58f0b691ce63aa873897e30cc4597871286270c041894b7f96fe231a501c65f0386280c19d45138496144a5c6c2b917192f164468bc48f532bb40c984f705a611e40e680510f512fbe0e6802304e9071e13d8b3f038d1b2641e86c70d92180c325867897db02341f983b697d707ec3e387bb09ae2bba5f4c74b152206125f3c385123e223a5f2c74b152227223afc77b0ebd1b36549854d150113a60f682b709d1176e2ed86cd0d8e02444c783b297c726ac224896880b7016c24e49b9857215340fc89b884a707e42a688a482cf05ac0b3825297c31f344094bdf92fa1f224ccc7b515562a02184c367039a008c3c542bb86122cca0a4c9ab13320f920a2c14505760c340a4431587de0c543f54bdd95da060427887e90a6a2f6252fca5f03852f6e16289b897b32bb432f81c302a2230239dc74b0e752f5e44e877f0f020de22f2c1c106f217925e8c1d317a12f56294873b0e860de25e9c37913b92f460a781cc979f26444b448b1952222c2110c221160122c649588b091132bb40c084f70bdd1e9e44487659456230a300c17d15d9125615e849487f32bb40be87a6876b35541fc8d710ec900ce01c803307690dfe0e087db0c0103061bf831f0bb902561f98095023603025e6c4450c4b0c84017430985e6187c68e8b551aae0c2431282e697972bcc18f846512192f265168a18978f2bac0eb804516d90a1633c82850c1e1be25e2c7bd0d8d262e481898a8a8f358c2a345bb8b762baa06fc1bf0ca6037a405c80b0c4117d670985f49787226434841e986f229fa0f0cd271a522bb40f481e0915b)) (q (ReplayFast.packedGroup 6 0xb2c6a6800b1ab2189a1cec2b70739205619880f5118d204652486228a8f1d6c52a8aec8a7714ec2a3480792fa1a344b341c795da0b5c0ae81c683fb023c2a681fd1171151e55b85468dc71b8c35047358662232430142c3858606ca13cc22d04f2175a1b2c73506c91fee4bd89688f931a645a447ab952228e40e88bab0ef1040e08188f28263181c098403f9e363c745058909007e2bac3d1c76d15d911ce13483f308e51e7e4998bc282b32bcc5e581588f2f2bb44f6818111811e2e34e868d05451e262a687838b46118c2a145f3969e2bec2be85f28b9b27dc2e6472394761c8a2c7c74111b221f40e042c78aa60b1c219858e8ec3118c2d187608ee7060400d8017002613c45ec47719312201a3b0c1f904c11cc62d389b489ab023c26a472d8b4e22aa380ca41144e288a1f4c34d038612841f446d3902209b457742618702098235ecaed00b2253a35bc17d0f25047608e804502091a963a7856c8d370b645c6468982fa0dc20f3c5a703cd0f9e1c283f307cd19b61f385dd013e15e42b84667876a2d5a319ca2b10fa230a03ccaef15e6118c03c46318302243a260c99f110d120e4be848285d324d417441a183422bb21d5c839108a2c0211acaef07de0d3450e84c1008208d41d582368ad7001c4cf407995da2bcc2b589f100f2220a310c1d302822d622e8c6310c6615f471a458795d60b1456480450b0d11de18085d086470bcc19141b9920223fc0dc84770c41198e4be86518f061d84301c331165e1e222f0c6b70d821af41ee87008ba3006c00a8bb48b9322144fd8b968b6f262c48186030e61161e5758d7710f2084c33145059a3a2d52280c0f111dd133e5f7878b0399128618b8688880b0814433439386720e6a124c31f049105660ac81be85ff181c4d1416395d628c40b142a19ade361214fca01140e2c02149ce270af62d8a0b1c97d0c0e058c282896e851300b401c83e482e714d45ec4139951e2b92061c7490729024e5a38abc811b1a9c1c9403f8f561dca01ec37d1529007e0618404800f001c00f8899175e303c49a8af0803f1a6c453869b000e0c9c576801f15e626cc4868aef01c2217407180e509e20a8414f829b05260df401e803f000e0c9c576801f15e626cc01e829f053625140ab896c807f2ae451e803f037e000448d888b0c82233c4688b0d18321bd201fc13915d900f657989b3121a2bbc3478aea803f2bcc01f80e1007a001c00f8173053e0a4c5af808d10ba1f1c576865b0ff6273430a88e50e0e1c2413a8a210b0e2f42046c24b1456286201ec69b053600fc070829f0526128200fc03f01c21a6c14d829f05261284579887716be1a6c579803f01c22174149829f000e0c9c01e8aed09260df43478aeb01c603941448537093a055c0df8001011a075c2218615003e1bd42de865b147a1742046c485083e228a01fc69b114d00f65798007064e0a7c14d82930d360a2445380e501c6038433284a10d1e0df442e8aeb0c462b343bf8781099e0704000817310aa21dc2c2803d007e024c0468a4a81272d7c57681cd05fe127c049865e899f196c37a88e48127024c33044a195e62bb457784a102b6027c17fc623159a2edc41586f4803b267400e8366800f0bfc57980070d36133c4d9897d134e2b345de8970899f1a6c45344bd907a202c322881488332114446440581ae2c12173cd1515da2bac68082e687b713ac58543d98f8e2a021d4caab0a450c76549808f07650bfe52489a715e224d453642879456288a003c00715d909862b2893a8377050c4e34007800e1a6c4534155906a2252003c00702aa2bac51582ff090a001c1be815515d60a7c1498261037613ec3ee8537050d06ee0dd8af285ff2bbc12382ff075221ac24282471456035434d83a90f76309412284eb063a0df4222897d00061f242748508863b2c2c18e42ff853628ac22280e305122a4c54884e90d4a21541a282ff063222bc4be888b13d6014428085b6875312141be844505360a24352885505fe0c641d48ac2863b19e40e8888515790a1e53c834c84c315e4003869b01c221743cf8a2b02aa2bac14d897d17e219f42dc826100020bfc18181c111be2e1a130c8550962172457942458af215a454041a1829e074c01b4155800e1a3c577896b048d001e14d8293063a038c00385590d1e05544b584ce82ab0c74003868f15de156442a896b1795001e34d829b063a038414f829315d6055400387531492290c5268bb715e625b442a812f0a422bbc43a816514b1001e0038af302aa0a7c14988f30c2a09d42788b5e82cb29c4454400782aa2bac14d831d01aa0a7c14981650342188c479861504ea073c003865f12da22bc42a41a184c209a457741658d360c74070885d03421e7c3ac86a082ab057418e80e10d36059452481a115de056c0aa83d916d627f4122882b17fd091642a800101c213ac34d87a30df6194458a416582ba0c740708aeb01ca121414f829315e6056c0a8815710aa0a1c577885d0f2e1a6c3cf8af3063e00043e3840515de21743cf8a2b0cfa0f6c5158aef10ba035c07585b90382091408c8a69074a27340b28a5a87b70cc41ed4405945619f42f086d30e5a1014577885d0c420cc41d285b90ee1101647c86410c2a222c221866d03ae106445141a1955621740d089f487fb282c58343db984e2c1a18ec69b114d) (q (ReplayFast.packedGroup 6 0x26ac00283171826127c04f84b50dfa29ac4e4402b8e1622a401544f382ba19b225dc385137d02d6577803b0f7602d442e8a510efe268a07bcadb16d900ee3dd803b14a220f43bf80f7134511261be8449151105563dd81548973264c44a44ab8af62be2237c7bb181110ce4bd87ca882317c42fa42ef90060bba1f2ca41144a17321b2ca2d06c903e607c8a1887b723c451043bb94922bc21cac1d109e61a7a07bc0f901ee20ca1b2c83b0ef6307219bc7f90d3d0c4638686fa85d7052c0e8425995de2aac12c42c38c0e1c8a13dc61502ba18c2114c5f31cd9089e68e88c0844b03a41ed41c78e36071a10ec7bb1161074e3db877f08dd073e1a182ea838f146c0e841ad907a2a3444641a78d1a17e2099c97d113103fe54886b281fb2c24412409b9c36026a076cb3d1625030e575874b06dd026e463896c807700ec5758add0076026c30a819315d61dec41e85fd132a19c41bc875304f6179a04dc03b013620f401d8aeb0d1a1dec30a874b10c2216442e8aef143e2bcc5168a91170227242d886dd0d521b9204dcadd15d500f6575874b122900ee01d868d12f21b5c42e86ed0b5a2bbc1b189790d1a078c4b4403b80760e041c28994807703f44c7803b0d1a24ac3768970807703f407f8435131e10cc20a842f0822103c0618669167e074c0eb868d107a185436b885d0dda29b44c586c715de24cc0768609007a15740e0803b07ca082404b809b0cbe0c440df40ff8d1a1bb445340c385ae1854061817d06761d4c31140c381fa04cc41e868d131e10d407f82d70c2a060419d875310f6057422186d715962a44061413381fa1a344c7839e81ff03fc5c740fd8d9e03b40e380fd0e6a2b3207ec61502fa0b5c0e786150d9e03b430480fd0c0e071c0d681330cd22a4c4be868d14fe0de449989351502069c3e58743111e27bc44584ab0d922c0c45f822704560d920e7caf306ce21745774133952605f44be82d7107a0cec22181cf0ea62bcc0ae8a7f06f22a040d387cb0e86030c09941ad838e06b433483bb111628ac5ea8994835b0b5c30a817d039e05742218af306761d4c0e386cf0c0e25f407e860901da20f43e58a91132a2fcc1bc81a70e86030c099c1ad0fc628f419b8a5b139227dc09941c78a9a20f434681c70cd20edc04886d7011e2b2a0e3c54d038e1d4c10e862281872bcc3258679018627ba10ec2d70c2a05f40e7815d0886071c3a986cf0c0e03f430484f504521f94548883d043a02443f18143044a06ca10ecaf3107a0ec41db888b07e20fb410e81ad0fc613140a182c284532bbc0be81ad097212ec1e7421d8c961de41ca41c782fa0b5c30a833b043a15340e3421d8a9a28ac33483bb1116190431188da838f1a3416b861502fa0cec33481c712fa0edc1dd888b044a0874114879b11b6234446b8bb112e21e243ff47e58fca2bca39ac77f0e691f963f2871b1126171a39ac37913291b3e16b86150d9e2bcc4da888f12fa222c3b246cf92fa271441e873501d2192c36749c581ae039c07587aa936b2bb40be8669088526a64be8a2b17e1268e4be837908b917e649585f891f7130c51e8a1891bf247c542476795de35843da8766904b209446f445f88be2a622afcd4d11f5155e2af855715fd227e047889e93371dfc50c498b907a26a2038c1d700a201c24c4c5a5121d1e760c9879c8bf325f42fc49759c3a152a151c2d710ba0a8a4b7c0bf01720de45e1432d861e3c4c196438387062a5a030c06700c1071627d81c485ef291c17b4763818e1d8a27cc67f09f118962b2862492db2be446f89678afa38c24a2c2d3019a170a126c97d0499008e5768193108e008c50f491595d628ec48a4145838601140a2493b93ae2b62494c88116220fda2c4c8dd11950276577809d0b122d2c43742f385e6295c68a8322921f038416c82a29213197c5d381c29207041433f870b08a524064428ac491f72c4c54c88a311df117c3d141c595da016416c81c491d7225c422861f19fe323c63d82c50d1114fe64788710a7d23065aa871d020d141e4c9897312e10fee28383fb150117ae59c871d0bd5207e0be8a1a90372bb40ee88c08d7b2bb416c86bc83e7159c0f987888f47358459c46678c0e25f44624107820e295c68a8b828aff15fc59e87a319fd0a062438666826b18343ab862710720a02099c81b026604d440f8b01091e0852101c8450405237e7268a6691b3393455a46379c9a18da464ce4b156917464ba85d0918f25d471b48919122174245cc8911c6d0bd66c182f49147360c59942cb85963562005c2cb0015032e0658d588eaf032c6ad460d8196002a2f5c60d0bd515fe3068d5685e70bcc2bf461f85e6187a083c1070afd1cb64e28aec8a7b14f4576466d958619b20c7c17d0ead01ae04d818e80d301a4035458f8b1e27ba1d4c4c907510f9e49583e68d270d0c39646318c622bb2174c69305d10d861b08aee863b2a3c18e483f8d1a229a3e5ca9d107d1ce605f87388ee71f2c51946ff8ee62bb2088c2d7013e044437f40b5817202d2289c0bb0a2522664cd892912e122564b98968910f001c4cf488386f2303a43ac97d06f21762333c6270ccd0a065ab82808ccf199c140486b94622862422c1070c3d1aa60c982b90b461aa44cf8006899b1844266483995de35842c182a08237046c0458104875326741d48af2906b) (ReplayFast.packedGroup 6 0x28ac17b8a911556267c5248a650ff60a142e282e28203030c05b8aeb02fa0e72079c0c3016e2bac15e840501de0cc407980d50d3a1e7c5488aef0f6a2aac4cf89cb149225a437584c117fe074c41184070c222764197833281e7030c05b8aeb057a1014577833102fa06bc1a7899f03f6272c524825881df0e0405b8aeb02fa159422784fb0642040406a869d01de16642c682910a6e14643f588a681df030c1988565089e13ec19080b702022a4434e80d5040a28ac612810b0aca0e0457582bd02fa054425489ff029a293c25680f301de2eec1dc85490a3a0acc078410b818602dc57582bd080a2bbc3da8331155605f408a8003021629e208ac381069a1fac453410b85ae2dd2080c44f064213ec061856506620e0405b8aeb02fa125c373849505ae0b4c16d8aef0202168c2c68a910c46277c4f287c50caa19844cf86eb08121dd2080c0c3016e2bac24a82d315de113c19882bd02fa06bc0fd820d041e0d1417b8a91020208e41128aab0c46277435a89d513ca24cc4f7841b0e861cac3ed84b88203030c05b8aeb089e0af40d78331092a0b4c0fd82d70d0a2a44375800305b605f4373832109f615941c081010fd60d340788151095a12a2080c0c3016e2bac22782bd035e0cc424a82d303f60b5c3428a910dd6000c0be8a2b15de0bdc1c0856505b61b9c19084fb092e10241a686610ad60404085811507ca303446244098006005c0a884a913fe102425689ef10fa03c43a186610fb61f62227c331089e168c5248622889f0cc4061899f139602dc57582bd080a2bbc5488a2b0dc22aac3da879f1046074c4f389e510010cc619885a5133e1452198caf3018602dc575817d066214cc235846916cd0cc657981f904c108fe4cf8681160d074e5778aab0caa074c40185d50381081627f844e816f030c05b820514ba188c1988a2d018602dc1028a5d0e962a445d68be5139e2a44516886b10fa1df451a8c17150902de1988aef016e2aac3da874b145a2f945e986970efa08fc5118573125d0bde43289a105ed15ae577856b0cb115ce4e98822850b27e44fb8311050915ae15c834e866307e457980c3066211ac23484cb0a5a21ca28cc1dd0e7e0d32227c2db089d0cd607887f707710cc65798761145a2a443a58a190efa1ddc19885a509821f7a198caf303f2098208bc0c706e1043e485815d04ae0cc40e8860f0da1040e516874b020623e452681170a32043c19a87a0890f121c17943118caa0c421a2c3451155157679785408aab28d445845158d02229a0e3c85b10ca2c020b3c69711410436575884d02ce04340e3450b942a171a203c8f316f6171a201c403080e2bfa276c5f705f90dce0e1805106e512f627d881c88930b0422444878e3a14120aac1070e3a05521ddc64d07750be614a82f886cb3be41b2446f9c4e15ec31a444982a63c9c1ca44338c8e1f5c1ddc2c11e4e0be41cac54105290bf674b82fc861f0c3c3244393861e3c521b6c9130c910d964898f1486133a1c74e42ef9d0a18ea174c60d0c510b362438628858f1834313400b8016189a160cf5b0c310a7e7ad861c852b3d6c30d41338d0204ca149c579127500ae23c802a831f063c575406b964e01aa128c57304a10a2e27685a881ff1ed407f425785de2bba0e2c1c515d908962c582cc843b095c577420389be0b1a0e9c7c105d105561018b548187001c23781550186074c0f18aee83a71a34003885d0aaa074c3c0813282ab0554575877b179106b6709829282ab0554003821c82ab030c0aa800708de2bcc1c481f282ab2bbc00387af01fd030e403800680ff25f4301402b83960cec0ae82d70f89001e0158007018605540d684630e7621f44428a910e9627bc3dd846508ce2a0414589d7034a0b5c42e886110b215dc5778ac100fe287c28a89c10c2a0b041c985aa835b055451d81ad0e7621f4548874b13de181c112867f123a2f7c14a83950e121c1c430829e851720ec3dd828b061219da14ac7bb06da191436f41db808605320aac02b15d6001c0aa80070056030c3dd8677126612f20aacaef110e13440bf40c381862bcc4b540c395e6030c4ca8933126a0eea061c56b0056168c57580c302fe2bba061c83d15222bcc46989351266202a003c0c302aa001c303802b09e2001c1b281db18021a3c577415595e6142c003c15515d60a544cf800702fd0a564be883d15de117449a8933101505560158a910b4e0a540c9815515e610cc1238699133e15741cf44338056169c34c897d091212f4577415580561a642d385a3132a24cc49a8bf3154a10cc125815487f714d4224415582aa0fea2d4c56f0b510b86346877b02c5094617082508abb15d45d9815b09e20d9c26786a3041622f445d86d48a371e043bf81e887f71eec12584b90e020fea284c97f086a0e7a22ace131c4e15ec5b04095812a070a149ce1b05250d9e30a8366865f22ec45e8b9685c72e5c445832e85bf115417142cd89be0b3204ec2df013912ae1be84451112068428442258cfe039c11241cd9cf207321b9c3731211073630b81cd1d0911ce73c84170c710736464896711b101360268442816b389c58484aa8077025c1f988f480572cb42ac80b515e615d40ad803b15d619fc1e5817d05a60df45488a2b16be188c0e68bef0a6e19a4224851b012e02644d5802b08e5146e57983e90cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x3462c28aee81173c9c04540cd9e0e19347878f29053e054c2a78294807f353401f885f1672280c2f840c3861e112205bc36d0c9a126c783402f856e09ba00ec421018600bc00e817d143502165168ae880fb3c9c77c8f0f011501c60df838312a100be05b8aef005e2a444cc406b9e1e054c7948394805f2bcc03580b715de03fc3da8675070a2a4452c802f179a1082017c0b715de1ed433a893315e600bc03580ff070a2a4452c852309f600740be807100fa0054022805114f20dcc16784210642035421a8445134a2e841b583f106ee17a203ec01d00d602dc57780ff0a462bcc3da8a9114b219d41c28933145601c40178321154613ec1a681c30fba1f3c48888f513560d741a9809f0ffa01f406881e90fb6021430884b90ff603344a683a90d86071a042c0b70a462a8c3da867512662a4400e80c303d21f6c30884b90ff6253416b81c70e9a134436d407d92662a44579849d092622bc0ab84b500fa06fc4f780850e862b3c4bf848081a32a4456a8743111627bc40b833c80e32bcc1908a9109f605f4009815100b612f40e28537093e0a4c30a835d05ae11fc4f7809f0e861f6c4a6402f816e2bbc07f801d0a4601ac19087b50cea0e141aa87cf0cd20fbc5488a5907c2027c017835106ae24cc27d817d145612f40b9844303960d3416b815d0006011403883a504ae04ac52d80ef08a501ae577806b016e2aac291408b86da2062035c0b715de1e5421080b715de03fc20b87b50cea0e1473c8af3152229647788e650b0635840358d01112e0ba47838e270186007415e817d0eda363406a843512be258c4b08e130af628ac183863509fa10340448d15049e18e46478b830eae2cf441c894916ae2c240d68e1b1cda0734740830506521f5c326808f01162bbc7938f1b1e3a1dbc50585b7160e13ac59582d71152075c5b8408b853e054c14a85411e5e178c10f8239076e222c3348b4301ed01360eb804c811305f416c853707f501ae05b8aef00d602dc579808915de1ed4061801d057a05f454886750e9604345d68385126a24cc44582e51236022c26884c30ac2132c5b3874d13b6086c02181070ff9022e00e80b715de02243da810d0e962a445d6888b0cea2bcc1c2891b01160344265874f0961022e044801d016e2bbc3da808b021a1d2c5488bad111628b42918675126624d41728b811392023c57984fd02160e1452c80c3026a25fc21d8439029a16744cf816709021cbc39c815d0fde043c0a484b3020505360be8ab90e9a145c26e82db065504d61c280c3003a0af40be823917ce0ecc139834d0456131c4a04107837a06d2081c2cf07f1022e05b8aef00d62a443a58bad111602dc57787b5086a030c06a801d021a08e42f1404d85b20132044c0b715de02245558522811310842148089133e1452044c0b715de02243da8ad681130224061801d01aa05f41a5834913b5022657780c3003a2ac40448e79082e36344078c8f108a022c68081070eae20e45ab8e6508aa1ca409a846f081a18e416b8f070eda02dc7978ef1060a34545c18b3d129206b47368e8106521f5c1dd8f1b1e3a1dbc505823e811702dc57787b506c6030c00e843502fa2d943a58a91175a222c11c4089816e06ba035c91f0e41008e04583f30771007600e802315d602dc061814d011213444ab81fb00d5022605b8aeb003a02244998102829b007405b8aef1556148a035c74b152228b44e4806b17590226106810c803b030c04482d315e6008c5758a2d0fea0074268846708ca132c1fb401d82e22bac51680230fea02241698af3016e1ed40a6810d019a00720b8caeb145a1fd4579808902b60b4c05b8a910e962eb44e48a19021a1df40fd8a350ac605c427e895917de2c6418b8292829b2bac516802301860b4c0a68a19032613441fb414d8482170a044c0b715d6008c5798aef018628c43fa87b506721cec5f28be90e962a442918675021a05c40d28aa7126a1344269846708ca0b9426588b505720fdc521876305ae267c0b381e90e5e1ce43f8808903a20c44386895d0dee18541ee8047109e2462086cbc90efa2a445e4877703d1008e5758023016e28b4548874b1492288c3be877703d21f043ef4103816e2a44516874b13922eb403587c10f7e25644e78a230efa1f7a035ca7f150205c449a89cf05ca288a011ca9115d61d2c5d68a2d139205345798225070a05c449a82e5021a2bbc169815b0aea091c50c84fd14461cb4267890d1766008c035819d04160fcc1938a09141a040c5734149933e1ed4579897f087610e424084af0e72043a086caeb0e962a4451689c9030a2eb41128171126a0b943da810c82070524081425985ca286211cc08f043e0ec2112caf3016e2a445758a2d029a256433a85850af207ec57782d302b6097c51784fd1262214a107c2e5116908363e0862a83d71c6422541e58bea13b20d7caad035d07860ae882283a70ad415341af925625620a6c19503262b3208ac329060a10ca085caf302a212dc1bd4101852a054a079cd271a5207ac0f081e5080503be3a187da816f030c05b891f104225da05bc331018602dc575817d01de14b4299827301a203342648623149103be19880ef0b46188c52440ef81de0e040fc854d0a8503be19880c3016e2bac15e840515de05f4295892305ae03cc080849701aa1a7406680d101de) (ReplayFast.packedGroup 6 0x18e43b68323167a252404d8729060a386c57787b51ac205541998b310d022f7c5718e6d00f21f5c05b82c102a60a542a08f271656217c1708a7902ba0b5c12b40f7835a16dc73680791d021f5c05b82c102a60a542a08f271e522cac787804d1df22cc40f240ef81ce2bbc576842100562a443da8a59040a161449a80e302aa0acc25d87dd06860fc41f684c50eaa00ba073caed00562bbc5488585126a038c3b684171cf236347098c7b0c3e34542438757058e0c1c41c8b5711221e54732840d0c721ed44048f0702aa25f47788f2f021a34041918b3d1292386c463816b1b1a2bb40158aef1522161449a80e30eda31ec30f8d15090e1ed40868d0106462cf44a4875710722d5c7098e1b118e3cbc20b8e79058e0c1c44887951cca103431c88091e0e12ec52c8d6102aa25f4778832106662cc43408bdf15c603dc3b7885f01de039c152841f079905ae0d685b701ee3c6c78e876f1656282c026868101de28fc11f4155832a05f4197413b95e60c8427d849e825b2a4457580e3109a2e04322867b170903be3728b9d0319039e3da864b0e06195440186e50b820b241fa82ab0f9e174a072caeb13de28ec1eb40e395d61cec43e81ea8123181c42682ff066100ae210802b01222bb40d3800680570244073802b01c627140778af2805702440158aed0b4a039407388690e4a1a0c0778af3059228ac52485c909d62b2c325899f0d4103be1c481f281cb039c071caed0b4a20445668af3075a039407180ee81cf2bb404880e701220e245158aed0b4a04ec393819300562bbc0968761027504b6579896f15561724275854d02aa29245778aab0f6a2134303873b025a176a0aacaeb04de25f42db413b95da024409d80e781ce035c2d289c5152228ac3a48af30d3e1fd41308b5302d6143c16485b28277204457985a504c22bb451587f513122bcc57785a508d611a442a82a3135203a411f404d82fa013203cce79082e116201ec1550e4e2bb2015c02b027600f404885a315da01e4341868d0e4901e657684f71522168c4be848900f209ec576407990d20b4c0c982c904e224ac0f081350aaa01e2138c3810ad200ec5ef86e504e21eac0028901183e1ea2138caf302b61dc20f0ca9112560d6a0b1caeb05ca058a09dc091152228ac048802b02762bb40c9803d15de1ed42d1897d0d022f7c2ec8a7703c228e42e4832d16e907863b881e104e10cb651f86e484f7201c003413b812200f45768807000d00f6576813b005602442428569007a0b4c0c984aa82770244015868117be25f457683150b42121400387270d022bbc0c987b505662a44515827b0aca04ec1f689a484f72bcc4e28aab0b921fb451c84eb0e36258432a88230ba609ec4544271866e09c218acaeb065a0cba0f5caeb05ca0cba09dc19306860e242d0846309b6137426f85570f0615140f58afe807b16945758a310c0e2134289803d0e962a44530877d0d062f943ef8be907ae19145c2402b80562bac3038091109a25f4028813395d6181c426803d0c660b92028c645075d00ae515802b15e62992015caed02fa12141c080910aca0c8427d8a91005612140998aed0aca05f42d289a5073a169457684fb0aca05f41c080e301ca19942a183a70742215409d815705c20d32015c3cd12fa14543408bdf0c4a0f842ec83150cbe027c53d8a77180200ac02881c3042214dc16b871503190cce576805905b226d4488433183a2192c1cc432f90c62baa196c6070f3218cc32282e482670244099800715d904ce24c877f0f0204ca048c09112fa0e8a048c5a501210cae3c08a1882f305040bc432984620edc5d483b2812328ac048829f0652118c130432981222bcc4b7826316290c461c689a8861f060426181b086131b4c3b442eb95e627f447b42e185c22bb2083ce6d1d020c2419483250bee0bf408342e183ae01440e5426f95e629241378a12839f13140e74091884228ac17080910ec2098450c81830a1d0246170842114562bcc048846d14c902465158af314ca0b8415b842114562bcc300854d073a109c2a185790d0625f4048830f01ce0bac436430f85c2108415b860114e60e74213854d079e2bbc2a18b790af20b5c17ac5cb047d05564388c8f18f635540aa8aec8123000c36586f10dde0244445891685d71d645768b0f15dd0ba65758a3b11860e3c43e8b7e85c72bcc5758a3b0c0e04c45ce88c30cf22214175843c84b7004412d42e195d60a4c575897d0dd21d845798a4904c60212154caed15d60b6407082a914620b843fa890e85bf181c4be886b0c66120c17242bd85922104414425b95de006412d8b3b16490ad663d8c8f021617aa153c8b912d9094627a8250853f19f44cd89a2852725f44cf8681037a25c2139c4f10b3615bc16f426f82fa108c1ce82d7171109a633f885d0b2d098e49a8c0e825b2bbc34185110546151c39c812d0dc615c208ac4410229097e577857504b508e64458640845728c43334225856e05f40d9421f8aea07b4169815b04d2098a106caeb10820b820e6c68110962c020deca31182d05c63fa8792829b0adc344414981960b1a09ac68b0b0104ae30383eb17260aaa08ac42f0859043e11e8ef90c260e4c04540f79cf239b40e680f6821731ec29f4107847a0cb2081ca4511de0bd207fc1ad1cd903de740811481df15342b3838915a1)) (q (ReplayFast.packedGroup 6 0x10342398e1b01c217c45718e6d00f20c947408b4d03f2267c3408871191e07ec0878d01050617dc17e807d10120bdc5558a4915162a1c0988597050a26a43ac85d713ea06e40b488e907ca059203fcaf302122aac16b885b10ca2a041758a8b150e01fc1cd87030c8222a44dd8c21087904c61be82d710b624a41cd83031235043678d8f1d0ede2cac505823f05ae29e2085c02b03da2bbc0878aea81c334545768871056901d601581fb03f207b45778aad125629f2015c02b00ea28ac14f406b93060c94778806a81bf2bb40be82d900b211141908a19184626d441584f2818739bc73c809b0e52030a03ac07500561e7c1318b1481872ca42fb85fb064a043203acaed005601d4242800680eb1084576810b00ea038401582690255028e4d58a9f13221f1c05b8b1b049614d452183e914b22a1c24783ab10ae0b7201ec20315da13c41908343089a0df4139897d14561e540af88c5007a222c30480c30146055c06f412b92fa28ac33e8bf10b72268a085c20d005501d65768af309e2042c0c0802b034e1a345a4897d08ba24cc1c2826308422bcc5768aef02b6097c2ba824b050e0b4c15b86af17de097411a83e900ea103c447410b841a00aa070c0e105b20adc4f140c395da060419084ef10361e5c2ad85dc816f2a2c51b841880d73be41c980c3016e126c1608f0700d500be0a78178804f111457684f706862bcc1238bcb0642056c2ba846707be127c0cb805708f2009c22d402b805600bc575860712fa038c08580990256042c2d384208257188c16f83c7159a08ac3d387650ea6067c57684250826167c2c98af304821df43bb81bd1116223c5be897103ba06640db884715de14c455181cc821700bc575810b02560aa416f412b821600bc57580e315da079c0c98681057a04c2085c02f15d60a4c0178aeb15da042c0a5802f15d628ec333897d15e6064c34082d30b6a04ac171870715422a9450b414b821e2bba086c2fd021904c62418162821700bc575810b15de043e4be8607147605dc4cf868101c613341318883077a083c39c83dd136d042e57684f1032600bc340897d15d628ec30382d30b6a211c0958131173a01fc1c8874707ae052c2df40e3947621f429240a3870e0d0204cc98d0b2900be017842081232bcc2858bfe80ab0e1402a890508b500f6051816a805f121473c80e312fa02642db82b70122062c44082d70b4e20a4017868315da207c577859710be353401e8d611ad6384c6c68c7b0c3e032c0ef8b571c4e2afc0a48307112215ec5c5802b0eda21c46478a2b1296098c54d86631a2a39944998a99056a105c22a81ad08e617c43948e6d0bea3a0403c85f7064a0bf403e8a49010a3404778810e82132bcc5558a49163d01f67838b691de201f204ccaed056e02440c585a7105200ac2428a2b005e10ac213841f082a220416b881f15de1e5404c8203056e062c44082db059e00bc34182d702aa02c41f6816b16ba116c2308615133e042204ccaf315560bac17a4091884236347098c7b0c3e038c6a68149060e032c0158aed1a2a121c1da8b57112235543b68acd030628ac79782b7103e22045778d6105b21e54647810b1cca21c424285eb0abe103404d8e7908e6105c04c80911021026671381ad0af6198c40882930be23c1c68085f5020d024601580e315da207c5778795056e2b340c1888105b2121420b8d8d0eda353463d861f1a2a121c6aa810b0abe384c06583b516ae399404d8e790e5205241838891081a11cc70d8ef1060a3c1c5798aed05b212143ca868110e2399464782d71a2a188c63d88f10f72303c04c809082d70fb41ba8239111d026616b8f1b1e3a1dbc3c8885f141612dc00887050c1e2c5c1a6811106fa02620aac5a70686062c01789b309b6137426f82b711020c8422282b105b6073c2ad8b5a821b2da4061402f8b4e00ba048c6471e5e06f41608d0102a614ec14a8af71cda150403c871e80a32bac340891d0e121c1c4be8607109a014419c8a310122058c3a289330b6625643d283c081231a045ef897d012101564be88c50c8218242ff888b06f20d0410481bf068e0152071c48501c62bcc08683c910210436576802b01c62bcc548899915de0b4c0aa878b05560b2415b897d15d61d2c51d891d02621b62071c97d01c605ac0c683c915da056c16981550c461d4c4238bef16e607540ec810c831b2bac426860700a204ca0b5caed01c60b4c0aa82ab12fa0adc18a410d8aea25f42108bbf083a164c2cf8b5d012e0fa2077ca8109761f3a073ca911331038e0158aef15223bc42c2893501c6039c07b83c881cf108401584171cf236347098c7b0c3e2bb468a84870eae0b1c183883916ae224457787951cca103431c8ef101de1154394830501ce2a442c2893501c61db42918aa715461ed44048f0714b228ac27e8d6112fa258c0448c8f021621c42bf8949035a39b403c8e810fae04340158aef1522161449a80e31e363c743b78a0b05e208fa086c08b1e1e3be417e85f70bea17b4680884d0c0e0f0c5e240f795da1db420b8e791b1a384c63d861f1a2a121c3ab82c7060e20e45ab889115de1e54732840d0c722a443da88091e0e12ec52c8a2b09fa35844be8f2f021a34041918b3d1292026c394830501ee105c73c8d8d1c2631ec30f8aed1a2a121c3ab82c7060e20e45ab8891081a) (q (ReplayFast.packedGroup 6 0x3b422f87a311450366577814f06c208740fd8244819b1ca40898983016d01fe778849b06da0d9403f40c392ea08a2051cef10936028a05bc7d706da01fe03a807f0201028e1b6836500ea01fc17c4099832a2f24575409781da040a048cb351b1a2d02045caed108a089a044cf290ab901fe793855c80fb387446340759e5e0b02035cb8b05dd01660448aec80ab001c35585e080a30894575404d8c1e217a01ec04d15d900ee51682588057119c0ab81f5030d009e38489970429001e003802b034d001e0158027000e2bb2015c02b03f200ac0f6803b007a00ec02a403d95d6016201dc3c91296108401581ed004e2bbc0d7803b007a2bac35b8aec807725f401581ed007a2bac02a803b004e21445488e791cca31ec438803d1a02323c5758aed0eda363468a82bb035a39b4740841715de358459885f50bee0bf430f82f30eae090c2bf81df16ae1154394857b1c4e384c16383070c6a103431c8079064a05f401581fb0d02267c0738a8115e62a8c553821703ea07dc03e86531e363c743b7813107f900f601581ed007a009c0288aee807b2bb457786b7021d00ee01d802715da001c242403b805607e40138a9100762bac303884d0e960394096403b804e2a4401e8a2b005607ec4be8c090c46286454081830af212ec02a85ef16a200ec0d0868107d22bf45cf4055805607ec0138a91150230247788aef01ee1e1a01ec02b03f200f421040539cf2105c394403d804e00ac0fd803d15e6039c5778b5115222a04554857901ce2bbc4be8a7f126a04cc0c584aa807b00f4013802b12fa2a440fd8a7f126a04cc0c5837d14b226941f78bcd09de2bb4044865f108e2bbc4cc818b09de211c5778aed152207ec52c8321042e086c1018053021e0c3a029c5a715da08140c583f107da20140e782cf0a3100f6013802b03f63022013c027005607e40f6879515dd009e013803d14560a7a01ec03d004e2bb4515806b00aa01fc013802b00ea2bb401e820d0d1a25f45f18a53153e1bfc278806b03260a6c0fa829d03ee0a3c145817317ba21dc2ad8933126a2c6c52680a30802080c329865d022a2fdc1fc84430922014c189874e80ff2bcc5558b1505d60c4202ac68d12fa24cc4d3887d00aa25c2035c09d15e61e7c1318b14807b01d45768027005610844be82630212080c22e8933133e064c05b8b1b162a0a3c3a98a43149a2bcc29b803d04d204aa01ecaef1696056c1288367105e15d44378bef03b2075404f80970dfa070c3de84a104462dda013c075082e3994013897d0b6e15ec5768e271cf231ec30f8d4d0292032c0158e131b1a07e40f6830715de358431a840d0c7200f47978811145634545798f070cc6121c1508d5516ae35ac54c81ad00d601645758d010eda01341918b2b16721044061406b804e363401581ed15de00f451586631ac235345768c7b0c3e01d468a84871aaa35ac54c81ad1cca032c1508b5708aa20447838f2f082e39e42bd8e270292384c1838635081a18e4647810f10e22bac68082830eda041a02cc62312fa038c31581bd04561a1c46a897080ab2334320403d95da00f40f38420807b353468a802b03da35840708075082e39e473280271b1a31ec30f8d4d01962bb424383b516ae1154394857b1c4e052470983070c6a103431c802b03da35846aa8d6b114606b47368079064a3a044388c8f15de07e451586630be217d42fb82fd021e2bac680876d047a3bc477d86130726033424d808a804f009c01581fb03f22b5a013c06b004e01d401581fb013200ac0f68aef00d607dc14c81f5004e0d1c515805500d600ac0fb81f5068e01fc013807503da2bbc0fc803c80ab1af40ae8aed00b2114441f88b711c601543c3809081332b34515820d06561dfc1bc8af5135a0df406f8af2807b0264576805908a200f422d409995e622b449a8933162901fe106806b95da009c02c8075082e39947098c7b0c3e35340a480cb1a2a121c1da862f1aaa39e40158d8d03f207b416c8b5715de3584448840d0c7201fc3118a2b0ea61fd419d809915d634043b686690646157c59c8e1b01361ca406c806b12fa0df4209888f11161622035cea3145625f470986630be22b8c797862300d62374399851e81b301d45768027005607d403f809915d60b6402c8a2b0fea188c3a9833b0cd209d40ae845112fa07ec1fb81710d06037406c896907060c64379866c8133188c11588dc80ff2bb401381e70841009e21080270132188c515802b00fe0a5c14684130ea629e44be8a65181e1624579888b0a6e0d345f34099804e0f2203fc3c9005607b457781f90c461a040fd8aeb01c618ac1158099037a23c432d819f14fa141c4de83c0804f21c46478075082e39947098c7b0c3e35340a480cb15da345424383b50c5e25f473c802b0b6e1084085897d00fe098c210845d1266009c134812a804f01d41be8aef162a009a085cf2f1022188c5158f070ea62864149829f15d634041738d8d103e1db40c1853b1c3607e45ab8aef1ac22b8c2a588c7054e2244328810d050618dc17780c282132bac30388410d2a0ba203fc99f0d0200ac0fd81f903da2bbc515807f12fa16dc57684f7032600ac0f68aef02160434210834300ea105c73c8c7b0c3e35340658d15090e0ed46c68b571c2639946aa8d611ad628ac3288a9901361ca40a4862f1122) (ReplayFast.packedGroup 6 0xea01ecb690c9a01d40448152805f013402c8579155a2aac5798aed005e28b401e801f000e012c0478109009a16145d286730056222c55389e90db629c4340899f12e222a435d88e51026173c3154059933e24fa026c02f003e28b460b404b89fa016201ec1090f2900be0038109009a2a4c5348795005e267c3f98b37127d00be55580070af22ab4576802f009601345498a6912a6017c0a08af30386063c01e8a3d0d02018a02fc007003a07d40fb808f05722bcc515805500be13f432f81c300a20544030804302be127a02fc01d011e0ae411683f3035600b403880430fe60412026caab000e00bc576804b155a2e94084801f0af21e542c2804d000e12ec5158f0715e6019400e8d4d0eda34040f68d6102fa161c732824f0e2e3bc4026889701960a841638a45061612ec68a808f082e39e403383f30cd2193c51e88fb09fa146c0b98d8d191e2a645c185d116722e442f8807d01fa014c182805f010202dc709811480cf2b3c445806f0e9e28ac1008a19138604dc0f44065800e023c5798a1909fa017c032820b0046222c30289c3026e0de407a847480cb001c579865f038605040a880510a421d7202fc17d057201545e3821917e9013621a842080972aac003801d011e2ab420b802f03da35840fb81f5174a39e4084801f15da340444b8d4d01960b1c3b68f0715e615e400a801907de012c1f78aab15e60c5c003808f009a29a41be899f127d012e7788795010234541278585097639941da87170fd2304c709862f191e02843118acd170602a43a9851b020611ec6c6889101ba026c0668ea3086a2b3c0aa830108e100be5558aed1a02001c3b68af31de2093c047802f062e0fbc025804d06fa1082025caab000e00746a6889701960ed41638ba5155a04243ca8e130c5e007c5668019002a02041f78af3062e105c7328d1515da39e478385790976146c07787e91b1a323c5ab8b831122037404d804b019900be003802f15bd01365348aab15e6051c44d87ce80973a8c20e892c805f2aac003801d1a9a340444b80cb003e2ab42bc8ba515da39e4084824f076a1e547328d151de20b1c3b682b91e0e2bcc02f8c8f170603b4081830b009a004c00b89af02a2012c01780810276384c22a8d611c4e11bc2bd8abf00d6014c59c830511ce019405b404d9556001c00e8d4d1a02225c065801f155a15e45d28aed1cf2042412783b5058e1db468a8af30f2a017c6478b8301da040c185899f011e105c7328ef102fa0ae47838a2b14321a042848063041621e410f83f31ac22ce447385d1009a146c5eb837d028d01366c68873055a17c403e857b15f201341f9808f06fa107401181470512222c55989b0809b3a8c56980cd009a0402032c0ff00f1018e555800702121e545568e79003e2bb42848af309fa00746a68d01112e032c12783b5058e1db468a8c8f170603b4081830b133e023c20b8e651de205f415c8f070cbe070c60080451ac2041459c870b004a22a416b83db0df6165c23787e70f222e446bc88e7016a014c18280b701fe01e202fca2b05b2021c0a6817d0572286427e899b0a3620c43c081730a6e0de45fe866b00be046a02dc2bf141e115c3a84055808a075c028404b8282019c4d8402b886a0ec200fcaed0326007c575802b000e0ae421080d5003e2bac30385a7133e0abc5168ba5017602fc3a08777086e02142d787f100a900ae441877d02cd007e210837d000e10d4047804b02122e9400f804714560114096834d111e0edc445867312be2d0a00fcaab15e6001c0c5805b0056018c2108ba50266267c515808f057210d4483870b055e0df40848a6d0d0225f45348597003e22a437d87130c2a184404f81e907161cf432989c302922462031c00701aa1a744cf897d12d100ae5558af300562bb202fc04500860d34060405b8b4e1082025caab000e05040c582b915e601940fb804b09862674021850c8097012c0a88aec80972aac003801d0282023c15c857915e601940fb805b045a2a4c515804b02122e9402f84b713921d040318aab15e613c457640638a421d3c10081e880bf251c576405b800e05040c582b915e6013c031806700b606d4021899d00bd01965558af3000e00740a0818b057215e43d889b1009e018c033805b036a010c02f8b6f09a61194268899d093e132c2ef842107aa1b1202fc94715d9016e26184bf06f5012e5558007003a05040c582b90af2017c4d880070282062c15c8af300ca298c02584c3097e06cc02d804302bd019600381f70282062c15c8af300ca062c00382b9098612fc29084a503b61d3a032c189036226743a780650491057e18f874e80bf017c0278067098612fc252415780c608b20aacaf3062e27cc253414b83da102a0a4c88b0692246a04bcb83012d04ce1be84350b4e1ab41a583490d362bb2098c00715d601141628af30a7a009409f80cf020904b65158657126e0cfa095caed15e62f6451584fc822b030c03c410f81860392041c2b9001a1a94041809f120504360c18acc821704745ec410994ee303a083c435113d03f607e857d15f1037e4b98bce819b2e44066401d803a2bb2044c29501be0222080c2d70d721be207bc6bf0745039e34e892081cb39e420b895a81c7023c28085510669030606081be81c3292410740df9de21daa005c2cb001502660be809881bb)))) (q (q (ReplayFast.packedGroup 6 0x1fc003839702b2267c3e4808f040610d40fd81f1000201d4577805916960b1404781810cd20fc41f6834d0282053c1168a9300f6139460382d105da036404f806880f706041698b7280eb0edc3398935162900ae02687c7003e29f40154057858a06042738a5e805725844af808310ba1a6402b87c7003e0df400386cd01aa169c0bf8435011e1f1c00f818117da00ac1db888b00f619a43278a3d0c82230c03a88fd140a2e6438881ba81071f1c00f8a7d126624d40464057923e015a03fc007018a0d2c04186990cde267c30a807f1151020e4c38aee80ff10d403ec0d300860b140478b9a80eb10d416280c9011e04745a188c30236181c32f8b45038500c60088017003200c202bca8f003e015a02fc05f15d501ce5778987084101c60c9819502fa2f24575405580aa2baa02fc9ed00bd01ae01e807f1e0d019e00f83bd150100260048aec80cb051c03d831c80c307e40fd81ed00ca29f201ac5510466029c1db400980122b343b68aeb006a1df43bb8874806b013400380d500b20ae43b68aeb00ce023c21a806b0efa1ddc025837915de007c0e4806114fa2a4c2cf8593084a07ec01a83b680d700243b6886b15d5019e004804d0eda2bac516800701aa0ae450c877d0eee012c43f872115dd019600f8aee806b00d407940638572045a030c01f14fa01043054009800e1db40478009180a300c1a68aeb126a24cc0708af30ec20184210400992a6002402685a7130e2bbc00f8bc10c1629f2004c05d0011018648f838501aa169c4c3843515de0edc0a3801f0d9a00dc30540098bb2254c6938d290eda2bac3d682b912f625cc4cf889d02962bbc00f8585150e122c0e3800880bf13142dd405d809a0f2a02bc7c71509013602e804d00ae2a3c566882d0212237a02ec00710422bb2026c007003a07e415c83890a9a26e421a808f1816041c0a183b7111600d403d81c300be001c0308aed00ae01340038435003a0ae404780d5181607e42a68389076e00d4083807b0d021c2c2d2805d03c605f457782af15ba063c51e899f08a628644548a210cb628a447289330c7901864108aec80bf241c0228aeb06de18b412083690d82260202ec007003a26e40a1836e80af267c02b860f01b6035c02e819315d9017600382b901aa01342d2862d055e13e202bc007009a03542d282b915da064c157898715de208433f805d0b2e017c4458057000e00744c38aef009a208433f80d50b4a0ae40c982af0b2e0d2460581f90f8610d44dc854d071207f432981ff0106027c0148045028a09f4002876103a22bcc3ac811e80af2bac02b8a3b0ec207440b68af280bf001c21a8389113e2c8202ec007009a03542d28aed130e2bbc410867f07121f844d5805d08c62bcc33f8aab05d6172c5cc405d8b4a001c06a83890fc226ac04784350a9a07e449e8643077e0eda02bc0e901d60b0a027c26d06122bba026c007009a2bb441083ff0ebe2baa026c63f15d9010600f8bc0807724d43e98a7c806f007c1ec4013923e25da005c03b003a0ae40478253135e35346c68c03002e004c00f8aed1a2a0b2c040800b114a2a4c7788037018e03546478ea301162a043ca8a8312560a043e68e65126600bc73c862b082e2bac680817d09d22e0c7098aaf1ac20374448809b05222ce45c88053019a17c408989831e0e030c07280a2806f007404782b9001622945498aed04a6007c541803702fa2bac5168c16806f00ec6c6801d1a9a34541658c0300162bb44758505076a2d5c15c808f04a6007c4528a9315060a0401b8ef1002e004c04089af09b20ab41b882d3191e35843b38a990ba21e544958c171cca39e468084171706384c5c88b39013617c402980c3060a01e405b8f0714c9002e00e82b9011e094c00f81fb006e0074576800b0322015c15c808f009a01040e587530c4500de5498a80801700740fd8aed0572023c1298211003e017c02680610082002c0278037135a06f457586210ba619544d4400b95da002c0be819510d62baa005c03b003a1d3c5768af309f6054418d808f05720184251807300de3c1c7788d4d1a2a0b2c4d781ed1ac20a840058d8d16ae0c2c0fd801700260204129801f038a323c540808b0f2a29f418e87171cca24ac21a8a991c26026c73c8ea30ba2017202fc1fb15262a0202ec4170199013e0be8aeb145a305c4d6403b80762bb2020c04f008208b202cc01d000d00ee00387c7003a023c15c801f00761b3402688a500b22bac0a0817d045a013c147803680b31f1c42e82b900b20134452801f053226b41478933126a1a9c02f87730eb6017202fc37f0c2a0f4202ec14304f1016613381ed046500ee01d87c7003e016457983210f8e001c00e82b90076023c0a884fb03de0184251803b0f8e07bc57989351266001c00e808f02a20ae412588a5051e07dc566899d00ae253a02ccaf30aca29f2026c05d02ad00ee5798321000e0074579815109f6127c04787c7003e1b3415c8060805f0b2c04583b516ae363456e8aeb1a021db404b401f8076001c00f802f15d601340848ba513d229fc02c8a930bb225fc047894301ee0ec431e8a3108f9016600f802f15d600ec260862a809b24d4499862a807700bc0038aeb003e28c450c87770efa00ec0478ba506f219cc015888b0a4d012e0f68c14807700bc575801f02122e9432b8925124e) (q (ReplayFast.packedGroup 6 0x2e44576810d14563bc400382c5011e00d400886690b7a02ac0788e13014a026c78d8053060a384c5158ef11cca20443318f070be2045405b4015906200aa008c14700d22aca001caed021a2b345158007058a023c3a781bf0996081c2b6824b013e018c4a282ad15de0b5c00f8011000606144f7807d02c203ec07c84eb0221004600f80070fe629f402b83bd024203e4088400395de007c16d82cf05ae027c00e82c5011e2a4c5438a8b046229bc2e98571101a09fc09e8b7b0fb6044437a80570336268411087f6800304fc0a0814315da1d4c00e82c5011e02fc05e80b9000221f44d389330fbe1d3c0df84cb037605d44e88a93046215b4579809f00521fcc03281050cbe070c0108c01000600940e5804f05ae05741d24005959a28ac00e800d000e0b14008874f15c2005400e8007001a00443a78bdb0aa60b145708aed021a2b343118a2b1116270c09b878d04aa01540d981d909c2138c18683d30032001402d80870a520de200ac015017e02f405c887d00fa1f7c0f486050f1a20b43ea8503057d0046576810d159a28ac00382c5006a000400a888b060201b400d820b00ee2bbc01381b303b207540088a930c0a019c40a401180220074162808f045a2f6c13b8039005a01841db83e712561fdc05783e2802b2b3400e8007058a00d4011801b0076188c566810d002e00d400382c515da008c00d8015003a023c54985510aa600dc57781ed046e09940198579007a15e45768623000e0b140478035125629d40de83e90a3606cc43381d9015a0cd201ec673105a048440f835912ca01fc4d583e880672a4c576810d159a001c16280350d9a2a0c09081bd006606ca01dcbdb05f6018201bca9315da04345668007058a00d40138067036603ec019c6690a12223a011c01d000e023c03b8aef003e00cc54986cd0b0a04842848022806700cc1164027803e18ac0de87cd14f9006e576807515ba18ac3bb877d01062bbc40f84c0802f2bb45668017003601bc03a8aef037a1df400f83bd14f900364be800d0d020e7a007c053082e39e47328b9113060c9470986ef138e2f84066803d007e043a006caed1456003c0068623145621f44998691119e1902007caef103e266c1008882801b007c515800714ca2bcc3118753149a286436d800f001a05ec021808f01a60b1421a8105040200d41de8a7d17f61b3454083b717da01945438a8b0cd20fd4246802711161dfc3bb813d103e01440a08641011206e4459402783820464091810b08a6071c47f8985004d00d64be8bbe80470e14011400b80de002c577402b805602345758093006a037c04c801f0f8e010401b803b12662a1c545824b1636290c5268b0110ae0eac4194099811a2bac0158093006a2bb404e8af317fe1dfc3c08af481272bb45158811012e0274579402b811a2bac003809314562bb450c899b06562f5c1bc802a812f007c50c8041007624cc1254093811a2bac01a83ca811b02342ac80070ce22bb402680930fa20f1429c88e1134d024e003855915da013406f8671149a290c046877b012e25ec0498837160221644194097800e1564576804d073d024e5438a7f150224d40d2858e811b1dec0b340898262070a043c959045d021600f81c88107007c2984065811e019203fc0d501cd01f600f81c880d30e14034400b800e002a03dc01d0a5d01de00e884880df00742744069911624e444740599a2a016441a40499a2a01646a682ca803b0074003402b80ba01a43c082c500ba28ac020802b1022188c579875302b601240fd8699078a209c348816f064e2384472812510ee096c24f8843012501a60208aee80931d4c0c18059058a017432b8a7f1526023c21a8a1100d204fc1be8397166e01940e1865f08f201240df806f025d016e0d48605033a069440b89cf00b501d6575865f00a1018e003809900c5017e4528b94809b01344c38aee809b013402f81930e62007c21a806112be07ec01a8aeb150204e44458a3b0c0e230a02fc01f006a2bac3e38a7d126624d40464035800e017c0c58731006a258c030403580be001c0c5873103ea07dc32989e115de007c2d380d5163a1e3c16b803515e626b41c28933126a10d43f086930d5a26ac5778af30f661e141af873703a100d602f800700ea0e144b0891f03161cc40fa81f70ca6169c06a87e1088e10d43568431011e2784577801f163a1e3c16b86cd15da0edc0e9803507e22674262879c80eb017c003818b009a2784577801f0b4e035458e8a7c80df2a4c18e806f0d6101a6162814117d619cc508405f80562bb202bc70b020900d621a866f00fa306a015c37d000e023c21a87c900561544041402b800e00d402281d7002a0044242837d00562bbc03f839702b21f24162808f0406094403a807b12d6015a01ac7c9090a0df40158aef00b201fc003839702b20b140478203086a01a426b8035069a223c44580850fa21f4c2f2805f000e10d402c808f058a135c1a6888f06522a4c1cb8143027e1c3c0df405f958e017c03b81a280bf09440038059058a060411b82650d2a017a042c7c906fa001c21a805900562bbc0478069065201fc1cb81590ce624cc49a8b1481070fc41db407b83ae0b1426e84c505a209ac0934075886a02c4059843f07da04a419a8ac3020a1184445806d019e24141048abb110501a61be802b15de) (ReplayFast.packedGroup 4 0x4023808f028e223c4458acd0eca2bb400a895f103e0342001c0350006001c0478005086a051c54982c5003a0004022806500be24ac030400592560932001c005000e01fc1628bb903f6000c156892b15da1614591400582fa2bb2001c82d09310006515800d006a001c311810d0ea600140a18141027e0004001800f0432084c23b80090a6a0252004cef1001e018449584171cf2399402481ed1ac200141098d77054201640038acd1c2618bc00a8d8d16ae22445c8801d1a9a06f412787171532026c02983051a022bbc00f81fb1a2a00246478b83167217c4061807900d60394751843501aa050457686230ea604345158007058a023c01a801117f6041402b8669069a222c4be86810042232c19d899f11b62552007cc0f006a003400280071456188c566810d00022bb43a9808f126a092c00783590d3a005c0038508802f00443348c0115e62992007c92b082e39e47328049003a35340de824f076a2b340038035001a28ac311810d000a000449a824b1b1a2d5c14080091a0234545768063191e2e0c06e85d102863bc41628aef1ac22ce4007800701aa0f2a007ca29055a0b3c16d801712fe10d421d8ea31c26026c007888b01c607642de80a51e3603347838a64802f24ac20b8e791cca01246a681bd049e0ed45ab82810ba2))) (q (ReplayFast.packedGroup 3 0x34577801f001204d424483bc800b0014000400f95de003c0028000801f001c0268aec801b1084006891f00010036003804d15d9000e02e800280170174042400980ba29f2002c05d0f29000e34c802a800300045758a2d14320004575877d0eee0174516800315de001c60b807d010627a43f98139111618f446788ec8007001c15c8a190096305c4a9400180ba001c732801d1a9a00040228e13000639e420b8a2b1de200141f983ef069a0204564800b00de389c5778d610af62044166810d1e0e04ac5768d150092323c150808b005e18bc38b889108aa2e440298305016e025c0488078800b00d40038421086a) (q (ReplayFast.packedGroup 2 0x1a7406a800512ca267a002c0070012003434e8003000a0b54284899f070a0ae45768b0f0b22003c00586111152001c006869d01aa267c35c8968801f001c0048aed03260b4c15c801d03da13540478a9300ca051c018807b07da099411d8c0710a5003600480070006001415c814b15d90026007897d0d02) (ReplayFast.packedGroup 1 0x1c0008aed000a01ca000c009000e00040018aed05a607b415c80711102004a002c007001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808240800a40000004000a00000000000001000a010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808240800a40000004000a00000000000001000a010000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808240800a40000004000a00000000000001000a010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 85, 87, 100, 157, 159, 174, 202, 205, 207, 219, 226, 229, 235, 243, 250] 0x40808240800a40000004000a00000000000001000a010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j7.mp hpred)
