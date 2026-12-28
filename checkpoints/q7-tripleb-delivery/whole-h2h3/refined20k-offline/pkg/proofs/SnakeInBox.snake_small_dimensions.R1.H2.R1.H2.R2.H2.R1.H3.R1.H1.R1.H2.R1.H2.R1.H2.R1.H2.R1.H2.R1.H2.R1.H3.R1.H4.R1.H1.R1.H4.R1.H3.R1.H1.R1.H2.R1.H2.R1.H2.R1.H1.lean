import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2f45d89b)) (.fork (leaf 0xba16c2a84d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429843) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a23344684d)) (.fork (leaf 0x1d21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2744a81d) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d452895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be17c2d81f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3a4738a7)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c434851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x5602c)) (.fork (leaf 0x16629c51883) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xca18c22825) (leaf 0x120890))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d439835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c0e81b)) (.fork (leaf 0x17e2c45788f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de33c6588f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4781f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a839) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742a84d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e27c4780f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c234466851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844e899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ce1a433847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235464859)) (.fork (leaf 0x104177) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a453889) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be35c6785f)) (.fork (leaf 0x14622c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842c851) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a228448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x640a813024043084)) (.fork (leaf 0x10e1a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2744d81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x16a2cc4a835) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d432835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1941a825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4781f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19e3346588b)) (.fork (leaf 0xee1a433847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20230440841)) (.fork (leaf 0x1622bc48831) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2744a893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c871) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc53897) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f859) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de39c63867)) (.fork (leaf 0x14224446889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61d439863) (leaf 0x12c828))) (.fork (.fork (leaf 0xda17426845) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba344668cb)) (.fork (leaf 0xe21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744d81d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc32855) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1422741081d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21b43282d) (leaf 0x128820))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0x13623445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10a16f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b875) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1a432863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e2644b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1541a815)) (.fork (leaf 0x1722c454889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x10d1df)) (.fork (leaf 0x18628c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd619c32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13625c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61dc39863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x102a03) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da3ac728e3)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1da39471865)) (.fork (leaf 0x19e27c4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e899) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c457831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19631c61883)) (.fork (leaf 0xd619431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61ec39853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2744681d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be17c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61dc3a873) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744d88d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e434839) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd219c32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca19431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d439855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x10e1f5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1922a444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45b899) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d239452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234466851)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d63346588b)) (.fork (leaf 0xde19c31827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1762744d81b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3746d85b)) (.fork (leaf 0x106a0b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x14624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x10218428821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13625449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a23346288d)) (.fork (leaf 0xe21a432829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xce595242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d432855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x102151) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3582f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1da3a472865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a233464851)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e821) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x123896))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762744d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c634c61883)) (.fork (leaf 0xd619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa25449815) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc31833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1161a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x20220438841) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842e851) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ba3346584d)) (.fork (leaf 0xd219c32849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a26c4681d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1d239434865)) (.fork (leaf 0x1722d459835) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1a432845) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc5782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d6394718c3)) (.fork (leaf 0x19623c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1f22e45b899) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1be17c2d84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d18f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x87)) (.fork (leaf 0x1c22844e821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba16c2a853)) (.fork (leaf 0x1762dc598a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ca354668c5)) (.fork (leaf 0xda19431845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3b47586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846f8d9)) (.fork (leaf 0x15224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba354668c5)) (.fork (leaf 0x1722dc5a899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045e8b9)) (.fork (leaf 0xce19431843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21e434865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f42e83d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122894))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d432835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615429813) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ee3cc738e3)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742d855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e334658c3)) (.fork (leaf 0xee1bc34867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x18e31461883)) (.fork (leaf 0xd619431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2644a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee39c71867)) (.fork (leaf 0x14224447889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5702e)) (.fork (leaf 0x1c62cc51883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e434859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca19431845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d639c728e3)) (.fork (leaf 0x19226444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239462865)) (.fork (leaf 0x19e27c4780f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc2782f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744c821) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544c859)) (.fork (leaf 0x105177) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba15422815) (leaf 0xba16c2684b)) (.fork (leaf 0x1762d4598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31823) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a453889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842c821) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b635c69853)) (.fork (leaf 0xf61dc39863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2a4538a3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2d459835) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21d42a835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1be36c6b8d3)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f89d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e3346584b)) (.fork (leaf 0xee1a433827) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c632c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda1341680d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842f821) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de39c53867)) (.fork (leaf 0x16224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a23346588d)) (.fork (leaf 0xf21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4748b1)) (.fork (leaf 0x13a26c4a88d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xea1cc32835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b42682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722dc54839) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239c718c7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12b826))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7)) (.fork (leaf 0x1822844e821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62d459893) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xd219431845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10e1e9)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b435865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x105147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x116a2b)) (.fork (leaf 0x13224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045f8a1)) (.fork (leaf 0xe619c32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16625c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x134838))) (.fork (.fork (leaf 0x109159) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b234464889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1942a835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744680d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de3ac738e3)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1742d84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea39471865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4e891) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c457891) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c631c61883)) (.fork (leaf 0xe619431843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f871) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722dc598a7) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10aa13) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x6704e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e42c839) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1d439835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be27c4d897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822e45b839) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d81f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea39462865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233448851)) (.fork (leaf 0x10616f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d63346584b)) (.fork (leaf 0xce18c23827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10c177) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x18624c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16625449883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c69893)) (.fork (leaf 0xee1cc31853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21c434865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c698b3)) (.fork (leaf 0x17a2844e88d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2e45a895) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d432835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10c151) (leaf 0xee19c1b827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1d239c728e3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844e899) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646a899)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2744c895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842e821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c32829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x16a2cc52835) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ca1b432845) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc2a835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda19416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d6394718a3)) (.fork (leaf 0x19626c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc4c839) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239c71867)) (.fork (leaf 0x11518f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c436869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x4f01e)) (.fork (leaf 0x14e29451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b633c6588b)) (.fork (leaf 0xee19c23827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43b839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc59893) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca1d432863) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d439865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846f8d1)) (.fork (leaf 0x19224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1da394668c5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x202304588a1)) (.fork (leaf 0xce19431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744a88d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d452835) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d236464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb0d5a2b2)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26fc4e38b34885f25e4217443388120fbc218c385070e0a4a217c97d054510b62c385890fa110ae0918125053510a648d891f0531109e4788b2688270df41bc829288230e0c1c08292881f0d5c1ae829a87cb3f7c7f7431d863a38721f0c31d1c350f7e18e8e1887b70c7470b43d7863a3852167c2cf1a690f561678d3287a70b3c69843cf859e34ba1e0c2cf1a590b6e16d8d26877b0b6c69243bb85b6348a1dcc2db1a410ebe16d8d1e85bf0b7c68543a985be34221d3c2df1a0d0e4e16f8d0487230b7c681438f801633ea1c6c30519490d1e1828ca2868b0c146504343860a327a1a0c2e719050bb61768c72867f0bb463842ef85de3192189c2ef18c50b8e62a831305c6311a19ec31318850b5e58d82d6815f2c6c057409d962e027219dcaf3067321b4517433788020fba19ac119163d0c7e717886f1c610c7670880011c250c6e3ec87db0fba1f7c151890f12262cd2186c1d5164505ee58d874902f50bc658f8b2700960d4402f811885d72a445918057164d0ba6046808285cb2804501829885c331ec63e809b8cae026c59442df99fe0aac68042db9a3634743a442cf9a520abc695410599d633a45b48cbe81ff334c07f8cd48017002c6728cd319aa070c00582f9060a33940828c95194a32dc005830505ce33940828ce71996333465f8cb319460c6c64941c399522d9c655410599aa334c6458b5d1919002e18e8105060a329c17c8c9905e232241768c7903860b6c16f82e105ca0b3c0058fed1fd63022005c00b182d0b3e1678c2485cb0ba461742e185ca30f216fc2e118990b6e16d8c5c83870bac6354105860a0be417382ed05de32ec65e8ca91956329464a8c97191632346428c7318ca041417182df188a311c6208c35038630ca082cc55189e3144082830c863b0c1417c82e7199e334465f8315196e329464b831b990631ec5ab8c7c862b32fc6548b6319550c4e1898c31054a30ca189c2df18690c363728b1e860b326c1568c9c85f30b9c1788c8685cf0be418282e705c60b7c62b8c5918a231146238c41186a06a4619430585de319a17cc2ed18e90bc617882ef05d631a2178c2ed18ed0bbe62f800318c10bb663682a918dd0bae16d82e718b50b6e17082db18950b8617282e118750b9617482e518590ba617482eb1fd63fa460342eb80163052174c2cf18450b9e16d82e318910b6e17082db18710b8617282e118550b9617282e71fd23f9c60242e78016304a172c2cf18410b8e16d82df186d0b6e17082db18510b8617082e31fce3f9460142e380163042170c2cf183d0b7e16d8c2705be0b847f18fe117fd0b860058c0c85bf0b3c60d42db85b60b7c7f28fe318010b7e0058c0e85b73074167cb1b1831002e58b8c0a801300245da800a859700245d9800a859300245d8800a857f00245d7800a856700245d1800a800f00245c4800a800b00145a28006855f00145a18006855b00145a080068007001459f80068003000459e80028557000459d80028553000459c8002854b000459b800285472c7458c8b3085372c6c58b8b2e85332c6458e8b2c85272c5c58d8b2a851b002c58a800885072c440054281960e002a136cb05001509ae4ef800a84d32774005426790fe001a12dc87d000d096643d800684af21e4003425590ee001a129c873000d094643880068487213400142419092000a11fc83d001508f63ae800684771d6c00342398eae001a117c755000d08ae3a9800684531d4400342198e9e001a10bc67f000d085633e8006840b19ec00342018cee001a0fcc675000d07d6338800683e718f400141f18c72000a0f6c6350005074e314800683a3189c00341cf8c46001a0e6c621000d072e2f78002838f17b400141c58bd6000a0e1c5e9000506a62f38002834f001c2f28004834b001c2f180048327001c2f080048323001c2ef8004831f001c2ee8004831b001c2ed80048317000c2ec80008313000c2eb8000830f000c2ea8000830b000c2e980008307000c2e880008303000c2e7800082f300242e6800a82ef00242e5800a82e700242e4800a82db00242e3800a82cf170c00441538b4a00220a7c59f0011052e2ce80088293166c00441478b3200220a2c5210011050e21a8008828310cc004413d885e0022097c42d001104b6214800882430bc4002411385de0012088c2eb0009043e174800482130b9c002410785ca0012081c2e300090406170800481f30b7c00240f5855e0002070c2ab0001036e1548000818f0a9400440c585460022061c193000903060c88004817f063c00240bd831a001205dc18b000902e60c48004816f061c00240b5830a0012055c183000902860c08004813305240004093828e0002044c14500010206063800480ff030c002407d8182001203dc0bf000901e605e800480ef02e40024075816e0012038c0b5000901be040800080db01fc000406b80fa0002034c07b0001019e03c800080cb01dc000406380ea0002030c0710009017e037800480b701b4002405380d20012016c067000900ae032800480530184002402780be0012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x33d43868cd519b2330c1778ca90d2a32aa068c6bb068a335466981c3068a334c35d80d105de331465683430c720b8419f83130cde0cf461f8b491881070e65f8cc303860bba068cca901a232aa36dced50b8e3b5a0dac1b516411b6606c80d705251b5e591816903c6077a04ec09b01391b1e58f8297009e0452222c4450525046e08d8b1e8d8b017c14d46c394e22fac534466f8cde314a1a2c34519b915b62b68fb28d8315b47d846bb868a337a170c2e118fd18e631c8c8e8d632a1453846af9f1e2a547c846a382be030c111435f9d060d7c74241d985520df40ec469b9b761f846de46919daa25fc76b468b9b761f9c6de46838bf62342340c005053519fe6fb829f1be919f66e48dbb1b7a2e1a33dce8312023a1233cc3ed16c20fda309c69d1009016602c8613163d07760ee8b228cef0a7c4148b23163e142c02b830c8ceb05c4591467395962b1459a467187e62e4c1f6461b964e0bd420d861a8be30b142bd847688d325ec4bb8b34883b0b04256847a871f0b142b48476869f0fec20a83f6868f19a423443418a06066c26c429f86820a7c5914341906a2c7a18ac41b083a2c7c182c6690ded0be61d8897f16510b9e1a78b2685bf0a942f842db89561342167c88714fa234a07fc73d0fb61f3a07ece8306de3a12005c6710ce60b3c16d82ed1a320b7c1a3834100160b9c17c830519f633a467e8ca9062a03f46558ceb0d4631f207ecc83192e03fc6558ca919d633a46458c8d01fa1b5c58f40ff994a324c6518cb9199603fc6704341868232cc1c78105198d0d1e1c78105068e332c671800b19f919ce69b8d408ce335146a943a99a6e34fa176c3a90ce20d1467182ed068e3332338ccf9068a33746698cd519ee33ac5b58ce8868b0bb46648cc7062a0bbe1718cae85db0b8c1a08cb485c70d14338867305da0bbc33782e28ce70b8464046718c723242337c6710cde2c7c627861318a119c65938b2318a20174627466f989e0164628466b9c06001c70246639c7a001471f46599c961964725830b1c991966593888b1c99195e32b8b1f1e1e108478846579e1e2754788464d9f0a2a047c3456d9f5e15b47d6463f9f9e0b2c7e8438d9fae00247ec4347868232e41c6863905f232521a0c3470c7e0b841a0463f8c72324a31ec16b03c6077231dcb2303ce012422e427d9b7609f46de4639991619b4646463799d233ac31ac7190e260a8a319ce7d1d223a4c7418e851cee2e6c73640418bf62c5c02041d9811e020a0eac893135217dc46540ab9646075405581d88c630ab414d462f8fba1f6c227462d80020bec316425b84b60a8a316c2bb056118ae5388bed14d518a65288a388c4f1a0c34282988c4b2ca43118bf1129d188e4a38b288c4301c403b821e8c3f020403e821e8c372c9c207829b0096124230cc9ed13de0a622f5cb1f0df617ac30ac707054518461448b2083fb07f4041460f9136228414c460d819e2c7a02cc05916451826271844308ed181e25684af0535180e22b84550525137626e84e5166517fe4ea8b1e8bdf243448b82a28bdb2ca442e89a5124a2b342f445eb963e1bec0fa86f68bd3252459444c792e6131c4b445e784c20a6a2f2c7111669178e7b18a451ec917864c889930545177e4fd8a688bbb29f44478a6a8bb7087c5a982228bb3057426845d7895e057423e45d58e361c7459a45d38c921b2a2e8cb23164e14e428185150692075408080ab053512ce49e84b2806300c459045cf8f3e1e7444682988b9b1a244d145cb8fd21f8c59a45c990521e8440545c7931a261c15145c3911e280453545c18af60e722decb7303b516d63f68b348b63291c5258b348b5327e44fb82988b4f223c465434d869a2c9a2d2cd6f1b0909966dd82651b79168e32e87d08b432eec380411d823a2c7a292c43b0a49167e59181df16ea11722ceca3317ca28da2cdc4d5119916665798459146516567cc82bf1f35131e0fc84c68b2711042ad45919ec63d945288a530545146e4368af30a35047e08f8b1e82332c7c5ad81188b1b0fc45ce83ec8b173a9c75e45899e3a0acc78f45359f7214d22a4c56b0aa914ee22085528a732c9c281834c8a6f24bc49c83ec8a0b14147e145358a0a3f021d1c3a3165114ce51f8a3d166914a65778ae71669149e44888ca897b10ec25e45258ad2156a290c55b1706154228fc8e111b2233212ac20504aa0a8a28ec7370531146e26d89688a3315bc0ff855684ab095412c88c88a2f15bc2ab44bd8b0e12f21d1c3a1171e0e8a12ac20504a91456591850308b9143e7b184b11ec914364658be91191141e4c48b348a0b3ef41648fbe89ff2e841fa44f98f561ea414c44db926e136a279cb1f0d5e1aec37e44eb93ea29ca0f9c1f30531136e49a829883bf077c59144d591f623f459a42d790de0b5a269c9bd13520fc210ac2150545134623d8b8f08f912f60ff84bc84ab095415144cf92e22fd44b544c784ce0a8a262cb2711da2fa447544bd8ad6156225cc7a115ea1f2a259c93b053112564438a6c89232c9c1a88b91069912164488a6c86a30d44593447388362c9a057c66d015d11ae23b847f017a12b414d425392d2094c4b7446995ee1f2a233c74305311186435896888bf25c45f3896e88bb0764591445b91de2f94479445993fa27fc14c444f91fe23e4151444d964e228c54888ea886b) (ReplayFast.packedGroup 6 0x1bbc5b781bc8f4f113c3f487a69083081c10187ac907f17dc16f483d8c22202a41dc43f087a0a4a41cc15502e2053241bc155032e053241ac2a3089e218c37d483193ce27a414c482f8cba1f74416c7d517aa1f42413ca4114860a8a412c19b1641208659081e7007606da2decb230b7a1172222c4430889206603b829a8fff058427782c50be22e9423a47fb806603540cc802e8fef05740dd47f58ade081c2ab47f38ad6080c2a947e7857a0ac23f1c16f02991f26229845105251f0e59084ef02c21f060d98b7903691eee0f181e705351ee604b839c8f6f11243d9c5690ab9172614485c88f632c8401d81e70dd500d601a81a3005d1ebe34b86ba8f5b0c3c18882928f4f13543f1844e8f4b219c391479b9e7e3d623cccf3f1ea50f6e7988f0507b51e2676d8eee8f0f3ac476547579d623b123a7ce891d3d0c7e18f8e728e9b3974739466b9cba39e232cc66b0cb11d2e6e08dd48e8f37046ed47458c7e36aa3a0cd951b551cfe6ca8db08b7716ec6c243918722358239dcd491ac11ce61c88d5a8e6735246ad467f8cc61d3c76e466387ae1d3476343d787ae1d2c75943d787721d1c75043b9867e19fc745433f863e198c73a431f863e0cfc1dc83d71c4d0c7e18f8e5e867f1ccc19f87451bd91cce33787411bad19be326873f1b85193631f873b1b5918fe31f87391b2d18fe2dd87331b0d16ee1e0866f1ae10f061c883c11ab90ba6154801308220ba21c8c3af0722352a2dcc42513ad16565858ae485432c2c52d417f854205fa059c2a1016505f62dd817c86eb16e41ba409f8b72027a171c2e30ead0c4e1718cd90626193467843af85c60ebc31f8cda8adb16542b647538b2a1d4a32bc6570ea51e167b08f748f073d7c7ba47819ec23dca3bfcf5f1ee51df679c8f4c8ef73ce47a547799df60f823bbced31dd11dd67688ee88ee73b4c77347719da23b9a3b7cea71d7d1db67548ebc8ed739fc74a47699d023a523b3ce811d2d1d961e98e68863b378418e47639bc60c723b0cdb91b991d7e6db8dcc8ebb36e46e7475b9b1a3682005c00b1af91d660058d7a8eaf33641d742e38eae0b8c6584757995a33121c6cfc707190f567e2838c877b3f1c7e543a99f8a3f2a068c0d11ac90cf60688d62801703440058d6685db0cf46a640d18eae0ea41ea83bd01a20bb468b4757867a35423aac33d1a9d0e367e4838c8a0b3eec282456d9f5615b23a9cfa90ad91b067d386c08ea33e9436045959f06165232bcf810b2919167be86448c733de431c43e19e1a0f821efcf0b07bd162678485890cae3c5a2c4c5891e491d3e761874d9d5e1d2e74e87479d0e19fe7388663863e396a1e9ce2d07a50f3e71583ce877738a41dd46599c4a0ee218fc3d70cb2198c711831f1c65198e3318e408cb31964727431d9be60c721c9cdf107250d0e6f783428cd737ac19f43d78e8a0f5c3358de90cfe37e2335c66b1c0d1d166e987419b7e1cfe6d4873b9b261ce66c187339ada19be6ac83c18722351a1d7ccef06250e46326866f07820ebc6888ced072119be69b8d388c9b335c31fccad19810b8662082e087cb30fc170438d87ca0e3431f8fd4871b0e347ee43e587ca193431f8fd28c9b0e347ed45958b2a3e5c3268f8c8b2b16547d046458c8a3e543268f8a8c8b16547cf46398c723e4c3268f888c7316547ce43e187c2195c78d43e18b123ca21efc3df0cae3c621efc5891e4d0f6e1ed86571e290f6e2c48f2287a70f4c1ed831f1c750f6e3318e4887a7196472b43cf879e0f4c18f8e3887a7198c72343cf8cb239521ddc3bb079e0c7c71b43cf8cc639121ddc6591ca50ee61dc83bb063e38d21ddc6631c850ee632c8e50863b0c741dc867f1c010ee63358e0e87270f841c9867f1bfd0e4e3358e0c86870f7c1a1867f1bf90d0e3358e0a867f0f6c19f867f1bf50cfe3358e08867b0cf41e980d11a2a0eea19ecd371a790c4e18983cf07720e4c68943139a6e34ea170c3430c720b8419f8313067a19ba212c9d5163e10944e88b2688e7224444b888708e60fb20fec2a9015207f2314c8630c511906000889910d2213a2ffc2a90c8a1902165c2cb1619020e154808b0105108639984210bfd1cce4ca83f28e630aa406580a90105164e2b485928bb312bc2ec472f938a27444e7860d07e900260048b128ba71a342e941b999d61c3467441138212044c23d4195855e12bc0b581e302ba06520dbcb21036e2db40dc47258ab22e842aa411982320472064c2ad0191001e0038840873b0e7459447238002213a390c2c916111c7e00288808e2323ac59345bf859616fa380c94f16511bfe4a58b28815b19b458d80ac8563000415846fd929a2ca2159c2b313c1116e22d8b268df723d459346f991de2c9a0a6c2ab02990e6e1cd8b28873f0e7c59443a187422ca21d2c3a5165110de15984368def0abc3af46f58552020a017c2a5005d076e0ed8b228a470abc0ca42bf857e148a0ebc1d7164506f60de8b208ddf06dc5904073800601ca0d9c1b316411bae0dc8b20837706ec59046e985561c92153c007054d0d2e1a58b268dc70b2c586435386a62c9a1a4c349164d1b7e0048b12822f045c58f4115822a2c7a36ec6fd163d1aee15486408b8b1c0458f43a78dee2c7a1a2c6ff163d0bbe37d8b1e838700242e2403f807e2c82068c3a701a233cc0828ce919d6))) (q (q (ReplayFast.packedGroup 6 0x229439145e784be179a3f8c58703fe1c92345c92d12620a6233bc9310cce1aea33ac6750ced0e066dd8dbd0d161fc459a42f387020ae4179895c8cfb372c33e8da51b5d2a9e2ba890505451fe66dd87f91b79185622c8614954b032c066829294c712fc14d8a5114c52a8e50e8f469543140c18645ed812e17b254fcb8b07412a76350869f05312a6e4e2896895331e8454acaf7157d2a4e088829a951b20a43e545d180ae14e2030cb230ba22c9c591804d0a060d3403085149513012c08c4a83902e19543654a678f2e2b4455f4a658f422bd455f4a6380060a8a530c86b0e45297e0248a0283bb2c8c0ed8b4d03b929760aa8a5b850a08722e8c0570ba129361b58b3294970a7c3d088048207040c14d4a47852e0c32520c9e50c2b2bcc55f434580b600b437541f3812a0e8203ac33500ea04520e5c1cb048207ca0fbcb270cf63a320f7cd691ad607bc0fb829a85df1c1430a4129963e0bbc5e283448177087405d8220824f049c0948b328a77048414d405d8ad214ea02cc05d00b22c9a256c4ad147f0b0423a4a3d80fe01e410d47f5947a115c3fa8602947b15bc2ac855b040610423fac4110fe921862b588609477104c45d4a258ade0e724d8cb2302d6078c0ed49ab936226ec59a494b96522b444bd4883858e220c391489f8d26201a357c6af12950bb649e8d5716462c846a281eb05da357c6b947798d5e227a1f2c9ab0ef10f6e1f289ab07b518e635786388b1326ac2c44755927a1d5232cc8eb0cb10eee47583ba8cdf24f4170866f1bb50f3e47583ce8ecb23ac3b24a23927a0bb21c8c2e1127a0e42068c93d01a10f5e17088eb127a0f5c762433f927a23ac170833e863f0b8449e88eb063d1d1649e82e10e89193649e82e10c99198e17088eb127a198a1dcc2e1127a23ac1dc8e9e8e730b8449e873894430b8449e866f1ba916ee49e82e10b750f0649e82e107810ebe49e82e1075d041649e82e1020918fe49e82e10c7e36c23adc00b0eb5195e35786568adb1abc2b647538d5e1d4a322c6af0c891df61f2877c8ef70f943bd43df93560f7a1f0c9ab1dfa0f8250fc3e51e6928761f28f3694371a34347829890bf26ec37142c790be0b1c5944053836a014c0dd4a118536181c16084788ffb29dc53d8b348ff31ff43fc82a28dff1bfc5ee86fc925724a44958298941f13f40b8830c9407075c5be81de93fb2c8401e82850f8527ce6dd827b1b790bee17d82ff052527c657b89e18cc225b24efcb29080a0e8a1adcceb0e1a33a21acc35906b62cca4eec9c51345276e20782d106a5168e2bd85a293af39bc5938e911d2627561af8e7713a3396473049c187ca26ac79d8e6f164e398c73b8e931d4a3ae47668ee31dee0f7c79b8f4713663d0c79a85891de63b7c7648eb51d4626de7468e8f06be39643a649b38d5e3d744a487850ea619144cec5050ea214d44ce48839106222414c49ad910e29ba4ccc5030a2622443acca7d14e50cf621289c50b19002e49e8759067a3554477899900150cf619e800a91df07ac6a143e59e5627ec79642e185c217ec1f248eb91d623bc59449ab9e0226f477f499d9f9a0e324ccc2ed01a1215e42b8b28932f113c2f78490932b2c8401984e30fef05840da425983c61fda128c25904a225aa4c8c9eb157d263e57b8b030ab52626019802e930f1b740e783a692ff1c243858b3492f72ca442f86550bd125e658f82a30c0a17aa4bbcb1f0e0a197436e40478062011c017497389fa1362491ca7d124525c646888d30bf62a040da496790da28ea4b2ca8111990b2e53f82ca92c70af44aec2d30561256601b802e92af157c2ae48b7889e22dc151495381820a6a4a8c44f0546216446947d78cd21f5a4a7c365053521862c3855c814b0294042400995e200220fcc96910c225cc0fc82a2929b19a44b4494b9eba1e1444f89499ede3dc42878f4f1ead168e04b89068aeb36ec3f58dbc862715d42df42e3889e18bc2d1410585c604141894947855a113a4a0ce611ced07ae6b481eb1ad522a64548b26927f199414c493d9a1e058c68649339e863d5a493cab114d5248e54089031641245e33687ca92270ea41ea490f9b223662483c161043923d650088f4920b36ec3f78dbc8bc33b542f08ed69207058423e42298fa208a43e54009952e002247ac8510e4523ce184830305251be659386f917c6109a478cead1d6923be70f82c71c4123b615e829291d7387c42f8e20913312ac44c48e992e607e44b447d98fb223a2423c7db108d23a63ef8b3491c33b347714085810a1bd246ac41b163d230602a87fa85ab0b541584861964e21844b982590df522fe593844f0546218437d48bb880a0fba45bc859119d22c67a388af9eb63dba456c669163d22ae20d8678915321b454886fa91470be414d489f8cae19142828751075214d41ea489989522cca44bc7dd054522061f98b9507dd21fe6cc8dae90fb23345ee88ce84a7192c35d4215963e19a44b78253042a1b72167c44f05462164167487b8ca6254a43cc7dd0cc21f4243bc6470d7517d62fa82de90eb08f411587d290e717145e382ee90e317e438386d090af10bc15188570e01197e58f87050cbe1b72427c56f0aa52136271834090972ca442e8adf0bd1212615d829281ab034c06a8292908f1cf43e94845952e1b7a421ca870fd329e453946ef9642) (ReplayFast.packedGroup 6 0xcfe5f88bf517860cfc3a78bfd077126765fb8753133930261328da4956f2c840ad8ab7017e088a603c829100930166e38d910e8117f61398b328beb17f42fa47478e8e0d0a601ca7d13d629aa600c9eb0eb12ffe0b08b8e97fb39b45708e6e97ef3ed457f8fb697eb3a645fa8e9912423a6a5facb2906fe3a6a33ecdb50cf917462e88b268da71b3c5db86d291ab1a5434388d50b192fce13d827705351f8e0ab87e297e335fc3d18d80976315a41bd855280bb16dc1bd805c921b3a0c4868e848aa32ec42a8405b80b60a6a5d1c9b517452fb62048bd297d32a8c7ad474b8e9619625f3c2c50ad211fa5f2c863084d2f862b5822297bb11042b5890297330fd45cc83f297af106c06783f097a7106c06783f497a325b45f9896a97970e241f642bf857e2cca495c92b16512f164d489bd07ed0f065e18b1f19a60d6c1e043af875e2f0e654869519552f0650f8e7a977f2ca44da86550c452ef62b4844100ba2e142ad490389c6240a5dcc405019e0fca5dac88f112a0a625d9c09b04392ec65d38556975f1e4c3ca8298974b103c1388358875f0ebc082835b19a92e8e2fb88d0946f28d45f38a36973f06840d18430833f067c0ce843096770ff459d4b9d85360b0c2354b9b8f2e201a5cbc3431b8a37625c9c15708ed01f61ce807d074916265b08589127a23ac170867f1de90d0e5b083428cb32d8432c439396c20e4a3b1cb610ec50c765b0831c867f2d8419f431f96c20c7a1dccb6107712e4634489a913452a564fa8a9114e51abe7a78ae31eb61abc3c28f430ef23cec2f18f6e91270364027802e8acb15942df45cf9126173a458c92f15291db60b58b228c67398473e86330ece3a943b68eb90ee23b341f28ee30efe2c9445887788c6739f4319490f82be12bc23e41499b9219f434d890e828f05240a3847c971f15ec10e4a05950228144fd847697172bf433380c88acf159c2df4b89945e2fdc5184b8796c23d3c39f8dc51bb20d0c7308e771d1a3a8c75a8ec91dbe2c2c5718f5b0f0a1d043a586590e9a1d3c3ab87891e8a3d5c7b886450ada141448985350d8218e45c0cf6b1eda178c79d879896bf3d8c7b28a5316bd2dfe7418e8501fa253a5becacd14812dde0c881a510ad2dd600282a296e7024407d4b718446087c144809b0d952dae05e847e84c7098c12e8b329623005c0088430814f029c58845ff8cb617fa5b4ce830bde3a125b3cb270a16015c1a44b638e861ba2575ca81112229aa38bc513098629c238ac7170bf21b22387c70f0e2a16423efcaeb0fbe1f3a5b0cde705123792068c0d11aae357a5afcf63139a3d92289c51315222c9a5aec68f107d2d6e2db8b5986f622ea062c21d018a087a5abc2c308e92d5604b8285043a2e0410d4b53964200fc14281bc804f009c0de4b4f8cd2261a5a6c411109d1a5e34b869905312d2e593805708360d220f4c1e903ca2cca5a4c6490d7503264b48bef12d501e603c807f161e0322014c02900b6075a5a2cd450e762c846b98d7503d635543994b43883623cc2c64b1985ea2c625a0c8290d0e1b72230c93508c126063488ede8a0f26042834b3f85d60c3259ec09704392cee2038b32963310041fb47058ca21c14368422584462d641124a1d9b7609dc6de4761905220123aec7610eba36ec6de8db3170e3692492c9a5124a268a100c6cd04021b2a3bec695100d1dee74189151d090f861f0877c87770f843bd434386860eea068c0d11af11df650e877c95c728747a443d38b123b6c77a43cf879e23ac1e98e6a94c70f3c7334a1f879e39922c4c589143d0f7e77c83de8a27144c591428985122c8241ac835164d283e00a8b189117061c4454a0183162804441496386060de44b147b9965215ec3dc425984b22c8247ac1a1141d1ebe44788f48c971e5432587ae9073065c41c4035860200d2174c00d05d1280e2be8ae29313013c4c442f388a20bca4e6c4c114c51bfe37f8b288f1f280c5914009939a002239dc7550e75046e58f80a7023519de3c786769673229c4528298966f217453e88ca9663180c2a94b2f80aa0d22596c5f911a12cae10d816116412c9677b83de963727ec4fa855296331f244ae47e78fce0a4a56ec91d15ee25ba3c8c91d0f211cae39586e88dc72b74371479185ca2b443c88a948f6f111c22482928f671ecc3db8447052517ce2f982de8cef192c33b4b1788360fe258acb1f02362d3408e43e587ca1dea4c4c0cd03322622574c36915d22cca589c3c10b7616940f58d54960b2c143488b2880b301645914b11963e046c5a7811e961f01c403b8220961b3b7c585ca1f1de61622584c271166501fe03e8081044101e603c807f04412c1e3cf879d05312c1676a83b71dad2c0e6758ce902620d6c58f4ac580f22b12578c829163d18463088aef90122f6c4034ae99d0624047424ae7950e11a21b4ce851d060da4572c67b164d2b867418b9b1d090db61b4836d16652406480836d164d1e263c483da95af2ccc27b81e908b92b1603f821e957b1a8434f85a89577207c40a880a957327e4534444d964e21b42264ab7964206f45a581ba956b20145e6880c90ef1e3c333887686732a4419c488b8852094a185c30b11162c9a556c21d00f6088a555cda50d3636bc6e248b1943a22c2554cf6f0c8918ce31989d68c7b18f459141bf8072079c0df472385ca)) (q (ReplayFast.packedGroup 6 0x2db2357cee3164a0f843578b0b1dbe33d67608ec88e3f10bc413871f054519be27c89d2866f0dec19b43438cde0d0a679c8d117d62322678cafd0e7a28dc11e87ce8f1b1d0c3c687ce98ff0c7c3a78a1d18fd33be2b58ced8f6e154a4bbcb1f0cd22bf44bb86dd130e209c51b8a390e7a21941774bc79392314a2f5cb1f05de2f1c2f549078ad6241a673cbb5188a0a62371c9b514fe1b8a672c7b71709338e3db8c0a99c325f43804cdf8b4a1cfa40ec0ef02311b8e40e86e2968f0dec58c45cd912227242e649138c8a18e44894601934e1a24300485b8c8a14d238fc86510b61c7a375c1bb168e1baa176c2ed18412d165a28c2099bb20345e78806984b3a3c6124cdb8d0e20a44bc4cd9853e203266bc69f1671334634d8dc4999f10041fa4b6f94fe207442f42fb85f62562313c2ef0c4e1b42360cceb026e33a229ac56d0c72141436083bd0a6a0e32411c47f16de11e22b1c82310150a3e2768563081a0a3c2df4ccd88921edc47987fa99971e2c3b04cc9902e286c40347618d2e1d82663c1e700e53316674813b827204ea661c5a90d85330627b8b32997b0abc5bf46319ec63d942c884c1097e18c265dc637063d1f8e0cb87e299730a5c08a4cb7897e11fa65ac89d17f1184e414861299672b8c7ad4cb18f6e2ec2066c78d01992e9e23d8ba708e918b63db862c8253181409441d383a61b2a657ca53139932465918d5703d61932570cd4516422c8c6ab81eb192107de6128ae103ed32b673b8c9299572fe45368a81192932a665480cf15e132a634a8804994f0584276857708ed329660282651b89328e2a3852d0439328613b852298bf2fe462f4c9f9bba0e4a4bcc78b102e202a2d0c97905de1682319cfa30c6532762d684070acd326e583882915692f860b08be0993318645384c979ae630825fcca6d17f229a264ac43b1815324e7468c2499231ccc2d242a78406081c149429185220a9a647c20711e531664438c58991b31747b24c8b8f422ad237bc73d14861cb43ed86f696db087c5b68220991316946cd4c878f7606da642c6c31907281453647598eb229cc54084768ef716943a0465d9d063a143bd89111669171632e85c499031b0429a4c7f93e62dfa63ece631ced31ee7648c799d1a309475a43659d060d9474249b7936e30922f4cacd0bd131de2948abe98eb30a40028aa6980b366c6024c73800a18da633caa31f46319a638c3431b363764602cda5155636bc6024c6f9d922c32636cacd157d31ae6ec8342810f021c37a4c69997e2c7c669835b0e89319e7ad8f6f0c8a267209dc13b166515264fd89f50a9131964f187588acf0a1c2b34c638ad6058427787b708ed31862778c0a915f1dfc55188af0ef1317e5408c0a98bb12fc260829a98b717e44664c5993c62a443ac40cd8e861caa01ac04f019a00d2624c85d14fa312262bc29506691c9e39387370dd11f8e10487e298ab1cf45298a3098a7269444889a298a310c41f646658532192e332864a863f0c7c19f874f189f0d7c72c4c4d881a16fa533c9f515e6299a625c15d085531263968a18988f1d343a74c4590a22982621c97d0dfd30ee4328c3a98832c7c4e786690db930fe0ac814c987b19b406444c389862c8261dca51146130e642e862293c325f44f04c378f3e2d220e9c1d30d9d2d263338b4886470c8c0db480f8512203a608c6870d26304261ac9bd134e0fc23d2c8550f49212e32a884a986717ec618c9b510ba232a489c56d0d82244a617ca7d110e29d25bec203184d274e48e8b7c936f39bc5938e631cee26da36fc9d30dbd30b6616878e92f325dc4bc4c2d855a1eea615c18f0326218a2f4c85d0bd12eee42a85e8956f0a2455b45c5834a064c17785c5177625da614cdbb17e636f25e3cbc70b89180659c89c9134517ce30085f30531218e4138a390b3a218c39e82a2984f05540a64c1395fa0ce25fbc73d0b39213e1bd884e927b058449e4bf598260a8a5f8c91d10d61eba4abc58112ad0116018804497870c7c3a744c989920a625c3c60b107d2e064368b808abf157c2bf855a9227141429a89129703273c5b0c66915fa0322589cf4f1eae2e023a8c7510a6924f62be8acd08ed23ae14488068c672fd45fb86328d5f2fdc357467f97ee2fd45c3458997e22f0c58943db97ea2fc45e1858885c32fd45e18bf116c20f6c47582e1127a19fc77749b397ee26ca4e0cbf717ea27023bccbf70ef11d3e5fa874e8cdf2f0c5f8866e8edf2fd43b7458b97ea162a1c8cbc307210f5e5fa8bc317e22d841eb431f97862fc418f474597862fc43a2464d97862fc4326466397ea2fc45e18b610cc51ce65e1873894432f0c5f88a208b772f0c5f885ba820b2f0c08245a597e2169231fcbf1178618fa3adcbf10eb5002e5f8800b1b1a368a282cbf70a0914d65fb8534984b2fd47514c2397e2362a610cbf11b11307e5fa8ea4983b09fc0f281ba983726d42fd86ca909726d44254c1982c215ac2404c13964e218c41a8bbb084d2eb658f882905de168436e44c98b521d0c51744c38992130c28981610ad6302c2408bad18262c9c60b84fd1645305e57e89e3182b21b451c4c138992130c26684cb06822c8a022c045005d2e162ad8b850aa5304658f841b07d92d961f78b6507ed225e3ed8896981f055c0a64c0d806e224a605c1610ad611da1dcc6d907d9) (ReplayFast.packedGroup 6 0x4041a4459b910e166a473c86f11ce0d226b9c29f1ae52e9621883b8842b272410a4b4d83fe36921b2c58b0ee10d5e1ab835d06c929361538b4c930f0a740e1487585a20d5c1aa4215930e08523eac5e706ce098a0f0c19b0f76078213ecdbb1b7a09f4614827306ce293211ec23d0faa21d244bc0d507dd0d9613c8ba481fb324c44b836501fa30a43a5485593ce21526c2c2a71a09278657e89e0922f21bc4368b4a81ef2c1c54640f181ee03c203cc5e700f20a6a078c0f1043510de14f8916827f179c09f8262882b105421b4d83809a0d326c0c6d907e931ee5858c7b1dbd35fe05e821a9afb336408a4d7b84f2086a075c0eb017535e62878f6a9aef0a6c207804d06a919de34f86768ccb10a43324d65834635926bac0b7018207726b9c749061909e613c8275053520e610188389ae3207c4064915922a2cd25edc16b03c11f363e687cf17b5020e10380829adf0c1c4554079812201e21d3c05900ae0e9a6b6c4e706810c1641483049ad711645304d6982be176c061847c9acf06841018171187d029e58f8123014d042607c81090695358e12f8d628773106c1dc4d6583420a4a6b1c15f0bb535864f58a989a83221c53e89e314e92f3e4038bcf1019090e40b8693100d0906121824114e5344e6e283928997344c2658d410a2616dc48f8d5d912a330a5bac7eb16ea2fca265c5131a82132c6ae8a8114d935766a084cb0a262c845fc8c0b1aa327ec5344bd5820a336c66a4a3594722f5451a4d139a2635065918d511a8235742858afd123e246c1c4830b0a26225469c84c9002a00443db82d49abb35444438b269a172bf46854d1b943e346a6a8c513098635445408a6c9ab7366c5704d518986144c6a889e30d851f160c7872d0f89356653e888714e535465908d41071235641208c0b088e247c69ccafd112a34e45da8b071aa1356659084c30a26302c4fd8a688d9b17e438386cc9a531a3c6944d53955a0a6a6a8cd0b163d353e34389789a9b207c3e94d4b8cd21f425dfcbef177d3526748876e9a6b34d458f4d47997e2c7c6698c6906b6350e3a5869b180d35062618b768e8b301c3a2869b0e95320e42e8c0a98bf320c53445df967229b42ef8c5e919721744654d3f933e201269ecb271cda19ec6234d3b88122d9269ccbb508e60aac36c4c4d96fe0ab45b44be3936a17dc28649ef964e39bc1af8cac8827104c4f74889860622223fbc2850fed15de0018c28877b15dc626438d877a0e324b7c96f17c625b269bc69d178d34d64e7897698572c9c57e8c2b10c6113c37c81cd11a118ce50f8632998b33146754c4395be194c6214d339dbe0f7a2bac5750c6d34c60678b169a5f298c73d4cbd9dc20f7a5e4ccbd16d11cc6105873090f725f443d47d597921f52670c6d9162d30563288ce0912f39bc5938e63183e39dc72c835f1925215642a8a608f8b1e2c44b87c487ab2bcc60a43a987520f52696c0370c052aae5558c6a9a5739646234d29936a17dc5414d2797c627825d4c84f1752145a692cba90aa5348e4fd8bb09a430bd458b4d1f82862cca3d2c9ed0f49347608287329a3739ec68cce911821345e76087569a2b0dec4f7c40116c9145e1bd85168e6b15bc04b82208e5327bc3ce87290e6a1ba2689c4cb16ed32967a28f571ee219142b683bd071a320431c850f1ed5327672c8c1e986f2bf44368b88984736446cc873f19491ebe43387ae98433b3c771487d8df2073443e4c1f8cd6324c612867b1cde1d3229acf6b0a691fc621d856b0fe1301e6c8864d0e96302432c484595f621122b0c57f0ac21c925d2cba504de0d625c3c68d186d17f66dd8dbd04fa17f24d3cf63148a3d924aec4310ce122261c2895c8be71a3c0c085f28817269c20547638d2a1e8c60345c58b8a2c7a391c18503121c8a393c9f90f261c9a342c8890d0a2e1a1e7c763079d0c7618e83ce8ecb1d8c3b24505863a1d921dec50507790ea628283a88edf307c3b74c1d983e3aea608cc1f1d7103460688c228727377c1c94b499aea30822d0c5a1163d2d0634a8c108bd317a45944b1d923e2d223d2c91b0f49235634988d4941f30745904a0196822c7a445c181111527a60088a0e92c7062450048838312062c44149298872066c27189728fc711243f1428f8b5a0a3a066c9e9019913c62788c9c9097212c594471795021c5a21ec43d12c523d647a8b228f5f24a43d7461780b22c7430b4d118b52339a687c37b1771315e4d289dc824f2c7c0938c57166534365da8a6c95132c7c0928a889a171d0c5464d09840e022c10e4c8586f610144404af1819e2bc44054b778a263214346868f0b521b0a31ac6c916ee18d267cc6d919f22d0a025c04b026e0cd2546c669151928de39b8a3704721ba23ebcafd0e861f5a683c1ff064633ba682c56b0aa5340e75a86ae990b144c5908c85112a1b0c2d48c36990b05842b58c84859b0b341584c0d88560cd217fc2ff181907f604781fc9a031d0c6094cff986a3dba646c0d7010f028c04346af9f461aba510c199032e0a4a32cca210cb12fb617a840917da2f5e5d08bd6981b06646064c35991a3d8a27fc89d14d10c8e1c38cfe86430c84191440b881613fc61a4cff88621edc3f14cfd8cce16a267dcdc50e8d1c3e1bd8cce8bcb3d8c7b28a4f1eca16443878a490bc933e605481d88d5f3b3c3574cf78bce)))) (q (q (q (ReplayFast.packedGroup 6 0x29ba0a2c1451a3d387e36d8003114538760b5829a9c3721e42274e1997260a4a70bc619185d17662ec88b88a030c444c444f589ea14045994e15882e0fec5cc445b91fe116a3e9c74316c61ef43e948cb8222240a1cdc9a511950be616182f9073524562b4843b1229276e4ed829a9c272a441ea4ddd970e2c823bccecf0eee0f943bf8ddd0ef138464fa8a9114d137c64fa8a9114d136fe37687ce9b6f2c2c68bcd171dc1349e2db83071b152b76330897d15ee24746938adc98db2bdc63647a591361e92692cd250aad31b648e89eb18d936c621d88b98536181c45c4da795222c9a6cac5fb065e2342641c2c71905362e1bd8db08243043c09084748ae715cc4694bbd8b6e2ef22d1c2850b4535b602382929ad7066c4b948cf8af6233a2c4c589164124464878b8d1221359e227845a960303446a28a228b1f2c042c74d39911e34e26adc8171b7d009e0138b2099cf2d146ad460192321802668c42919cd329620d842510da1312430c1ff10c101ae0358b1e989300546f84c458306362a55bcd651b4d1e6e40b8ab68b7716ec3cd40fd81fa2c9a3e2c1a70f8906260c48d6a978f24645e34af18d2a2bc23f2cadf189117ce0c285f28c1b2714306428d851a1f92053c0a7163d310e1038d949657205c59549e7860e36da4ddc9e719a10b2e4dd82ca847b08ac11e44df9232137a182c305163d30562298d66970f0bdc6b64b75982a2ca25b7cc431651299e652885a91bf246c6224731923a299a1c1c3830e61032e18588de810b032c04240a381462c82376c29f0dd9239e21288e691830c244604acb8fde2dd2444cacb16dd114622888889277247c5c3464b923e192a391c93b0e4510864de84209147228c76a407f80fe025454f4e0f8b6e0bf468a4d41803a00640f74c778046007c0f747e9950a1fa24c0ca91185d254e5488d408ce711f44a981ba8cb719cc63b406580ca01b45b645f182c217c2321c6430cb517c627785f08f831f04590494d95fa25321efc98107bd2b6615786da95a72b4c56c8b349c1b144c5384e0b8a260d325a8c40f06a72c9c1a88b5106a53826153884e8c1315ec15e860880d7106c0354e078f5a2d6a702c5b71c0711044264e01811e0e7a6ffc40307f607a2306c425139e18345cc48b98586208a100c8bd089e22e41004b5798ba2d5c14d4dfd84be0652451ced7160a228a6fdc19b164136fe55b8dbe92a7014c4a94df7964e0c1c6fb4df9809a11726fbc503169516fe58f841b00ae01d228fc68f107e17dc28f45af8b5e16fa5dbcb29080a02341ce48cf812a087a167c44f110e316c1674573976e233a013c7bb0536009c22e41f3965215cc1d981f296bb22545ae4df5857a11e26f9c2a30bde316a6f8c6d9010d34de48c8d369b03106c6c04bd990122f644024a6d96420a140b087f716f206ca484c90914d935ce6b98def96f2075a6f6cafd0cc203226f5c6950d260fd26f4c40517a5379e3a4830c8e63023439848df90de237c1a44de5881e0d5c6f1c09516d937863ec878b1059377e767877707ca1dfc32b838d0ea219146eecf6f1eb62a8c5928ddb99ea3b926ecc29f0f422ad2050c0a1043602fc05a878e9af3260c4c58b3499a3214c53045758e8a15d43a543d787ae1e2417086911d5911ae14d82c108d51e6e6688c6a86eb320442d879b1af218e216cc37306ea0b626ebcee11615029e14b80a69bab026c1ce40a1814202e43c74dcd857a11da1b0c0951b9a2db2131c36104c52cf61428b3c9ba72c8c3dd829b02d60772320c48f08f912ce350869f08b20a6425986409b7f208414d407b80f637320f0c16903c1028e0cd8dbe810b028c0424acf89c62e4a520cacf125e29026e7c813103e202a485c27f044518260b0860890b73d3c7a28f5716263dc442d452794fa149a242c48512132fec535431b9216242418d4a9f96522a7c1cf4dcd9652020454f8dcc9b6b36646da8148913b2c9c4e2889d10da1c426e6c08100f60e7a6e5c2890f46201a6e2c30b112216326e1c69507d9370659084e302c21eec0cd86ea9b7f138c12c406b963e0a4c36c805100e9019e033806b07d936e654081ba9b6f0c2c60145718ae235ea668c3af0eaa357c64b8d9b0c7e33441a1499d8c8a26726d8c4051a6136b62b5843b0aa536ae1558a1a99732c7c0548cb88dd71bac5904a5b8116296a6d4c41f082e07a26d3c2930f5a224a6d1c2c30f7536864da85d29b2f10e430389028fcb1f943d34d3d9cb234f232dc65b0d7536560068411011e1bd20f7c1ef16411bb633686ed0229364e40b857b012a2cae1448b2a9b1f2c841448161036930265938887152230222e6c9a9125e1732563ccd90f411fde3fb8b20932b2c8414289948597206c56382ca98132c9c43689cf0e210c4e27683129563221c54084e315292abe5578ab10b391d1e58f86071132012414a81330669169618388d486870ebc3aa8d5f192e1ccc2d28c231b2219341a18c090e8d358e00c801b003a186a32fc4250836197a485c7d912160c6a62bc107069524562c385549223057c257847889bf221462b43bd9222245203ccd6300f10a2e26f85af05160ef252dc16114b517f62fe836104f9363604d87009adf16dc6b7494f86de253a688c4291a212dae5b584769b1336241494d8b88b22d8a6c4c2a7154a021a66ccb1f00ae336419a4d87869a) (ReplayFast.packedGroup 6 0x30945fe874c8507102469841c39646015c2858a468007070c49b8d4d19aa04143aa80d10016153c448830b0a8e2c7c20d8dc30f4622ac5a28d9f0eba070c23980d903fe339c33e8dd1193e0f3c6388a630ece221c4eb876f16422c8c0f5805715c2355c6d28d45197e2d944de8e6f17d63bac2a685310c86199c43b898f163a1aec6c88b291d5a026c1538741069e2c642018c111c9e39647a78e6113ea39dc07e8eb51d9e1ddc6ed8b2507c20ad440382890d6a1afc67586590e9a31fc3c38003058e036c464834906a6144c67885ee80070b541cf8ec112da0edc3ab898b13062f247708b0b15c63d6c3c28003151e0a0a001cb230f76396404d8d9103d6355c6d28cf1145e09543a4800318520a6c170815b10b6086c7bb8e2f104a0772141ca851941070e448830b0386151c2a7828304060ee2141cd4d163d070e74a80170a9e0c2c17289f511221b0c28988871cde2ed444a8beb0a8e0d3c0088dd11eee3bac29e854d0a621e8c76081c30a8e1e8c61141c39b2207fc3ad8da5131e070c65488ba838732fc55a8d4d11aa0ebc14f8283103e2c7c4038dcb164231c41768ae119ce2c8c5b2841b00ae104c72786fd1696206c3a08b010806070c1a680cb1cb2036c6ce827d1cc21ac43a18b630eba36d43a58a9b0b3205842828c9f183e08e473f89d7183a1dbc76687731dc62c941f0865d0cfe3ab41cb891d13a6086c4f0882302a632bc25b8b088cbb2da432e86610fda1f3a611c8d5102e201a172ceab16523a540088dd11eee224477585470a9e14f42a685310f460c2c55a8d4d16820a7c58f8cd5100e2c846388b2305da106c02b8105102e206c40a8b011b3e2b846c88c2300161d746cd81ff1b6a0e4c6d283cf14c620ac3b3858b1d82263c636891d0d223cec441877107ca396444388951cde393c4eb82e518222afc3618ecd1586144c771865d0dfa070c1a4834d164a19fc06d8ca704f93a5e2898b4a92972ca448e894a9d2b2c8c2a3854d061621345904d4d8f462ad441445c1802a1702441c207054e170615d8c628b5f19a44b5447f89a2058c374829909b6220c2b4847e89ab2ca404785c0851b0a346a684d48af315e414384030b5d3a3e58386129d1b0bf42db84d88a2b015c28a4c2788ae309a745ca8514f229d24ebce6f13ad3a266f7830c9d0f115c22a86d89d03023c1494e7f9cde2c9c3b3876b189e287a4ebca6313ad39e6160829a93af39ec4eb41018a262a4417585bd06922c8c1a681010f7539d61b182629a9700e407d493d95ee352a37ecb4b02020d32312cb290c4a1bf4163893c9ce727ac3154b73964e106c727412382462dca72ecb271bee0c1c20d8057020214e271ccdb5193d169e53e88530b4d372644789ba986730cc0174bab937a22022abc55717561552550c19b15411f663ec8e5d108936561638d949943205440d8b3495b32b644514a9b9c723b5241cc86d1535114e2298838912f078c0ad8ca08ed3101444b45598ad610ec2ac47678ece1da45fe8e7a969b37245a68db29c7f221c43680c11c7d39c649d8d1098e339c466a8105168a31c45704c518836033c6284e7190521a1c3d188048e670ebc3994e5b86f6396a381c669139e1c0a3d3c7a3101516d62d685b316650a3647e88fb051a16d43d3495d85fe2572628c8f31182314245fcb27110e22fa726caff1c9925462278c5b12a139ae1bd8524948f2c8c0ba8a46919b342c3454683919a1a0a455c30b110e22444558b269cd321bc51a4e678f5a19e2109c213041e1f02732cd5f192d397e6e88c9e98e307fc6e88c709cbb20ac3ec4e5b91e637a22cec021004600742b48db08477086411d859c8bdb026c2f64e5795e6247455f4a3194662fec5184e559052202a52bcdb31b91295652a8a571669394e3608c74995b2c9c736867b195938ee1838e3a958305940ef46d58caa1b521a1cd5716462c846a283428a5314a459a8ac1157d39464488c6488b7181422d464f902e193a727cb2705a62d9a726c749049a2a32725c8590ae5392660f8eb49c8f074437d4215963e20a43348214845320a433482289c8b1cf452189e31465390e5918057059b2c8c0b8850b061905be0b78836856b0ad41664d838bee30c21d6ced5075a3b5a369c8150da5276e593840f0a16360c4ed4e41881e0b441734e3f95fa38f649d84c89c770c2c6324af98a22070a4e1cb1f0e16270c36e4873912229f4484483390e62c7a36fcaf910662a3c36f4de78e56379a59fc513167d38e66bc8ed6868707ac1a14b518c1e384207acb2705ea2d42012c0f5004a0a4a327c64f0da538de0b08b2092e713844b94df99646079c6fc4e358f422a32261c4e10986136215bc2b7059938ce48e89211a0938c65568672948b2c7c212866914010e3e2b4838f058a29142404e2f84f238bc13c826f09e938be27a8e2d84e20a6a0aec56918ba32dc268815d053532de1618cb6919b2f7c4664e2b8f0a299a0dbcb2109ce078c0db437781660dda4e5c42513962e62714c159002e0a9c2b58aac9c4f2c7c4e783049c4b205c5d7880697eb12947a7497595fe2bcc2a848df8876226423e406180c22c9a060c9f711bd016e060805a905f19844be897485c72c9c417884705c62fd2711cafd10da28c2710cb1f0cd22724414869d0db924ae04d809712561aea68fc3f1084a2d82537ca910c1e)) (q (ReplayFast.packedGroup 6 0x207c73d8dd1153619747488c6b0ede39843b88e7707ca324c60e8ecd1dc62c9455181ed123a1cc42348e5716da117c4b68ac30fde219459a82a30e2a09ac2fc894519e507b65948ead1d6a3b2476f8b0b06ea0b0c090839e820319b4185830716421fa458f886b126a2fc42308a6112da2ca413485b9058e0dec4ec86390b2a02a4031839f14ca262c6bc86e5140503ae3498687163e106c346868f08b22bcc34a80eb0ad6040418589e706120c0c5348a6b1c222a3c1758a811bb22c8453f81150cda07b4435893517e21184530896d165209a42dc82c706f6276431c85950152018c1cf87a114ca262c07f8a0282032bcc07586870d1a1a3c34a88d516822ca45918b1f0836015c6ec811500ea19b45f88459053213e415587370dd210c4590822f03321f3c0808cc283db19b422c829909f20aac39b86e9052608bc05487ce81d70c1c220866f1645021607585b7010a2c9c18384410cde2c8a0cfc69f153a2ce45304085847203ac2db84b301d62c8427184410b6e021417c81f1084a273c58f8d0f1652067c0f6856b0e62108c4658c0a896724e44978935123a136c34b8b29038a2a4458f8ca5177107c611c886d15e625a40f8860f10da2bcc4b480eb08822c8454882390b6e02140f6856b164612cc183884c896707c435d8711163e071428082990002258c5678292833f06740cf8e6688472c84142816109c611044ca86731c5210c473342f981d608e422080850d3a1a7c3508a9d09662c7c22c8001058e0be43d187970b46214459442f985f2185450b8acf164614041494239855603ac22085b7010a1eb459184230cde08e4212867908622e7c4ca423981d60aac04287ad16461a542118e07165227fc3d48e5704722474579888710da133a337c84d1641108e59182ab01d602143d687a9030e060c43685b715e624bc4e289a10c2a08e421184cf952207e629881f888471eb4220884d164108e63d4873713fe11042db86e9164208e42718d6b155d08fe04b856f02ad07b64f28a91110e29f453a41cb9416259a075c0eb164e2a444fa888714d1070614e842315f1055e1018a5c81d703ac3438b1f13ea1a540ab81c114fa055a0e0ca6b0616072c66b841b05d22ed44de840503da17a20abc9f50d0e03ac591808502ae27d43438b1f01d61b0c5428a8f1522144c591805715e61a5418580030396335c20d89170dfa0ba45da84050f5607c459482f9157e25b43988ac908d2038c66c8119100208fc416415794d615ac0ab8a9d000221ac3918b1f00ae2c84540856b058e23046668e1882af1a1c59180850d1a2a0407589f50d2a055c594868f19a1055e58f80571642333472d8c85032e055c35a8547181e1bac0e085be85f315f42b48e57165103ae3438b1f164627d404282ab0f5203ac5358a810d3227d40758a6b15020be454885130556062c0c18687163e2c8c042866f11e62c842678b4a8d332ca472d85690dce290434c82ab11e51a6659082ab13121a62373c2ab11e627d45358a810556300c5948b210b462624267854d0a9e1f9a34cc2930f6e37342dec16316c5133e4c482930707036c67140eb85f22a4428987a905561a1c58f8b2300ae27d40428af30d2a0c2c00188911cb6106c59486fd05d21cc472b857d01c62b1c08c8b15100219b43a187ca81c710ac07180ea85f3061c0c18cc285d30fd42a283f0810b02145948015001a2c842b582a70dcd0aa617e8432814b2c7c02b8cb8811b287470f4085811a00340098411010a2bcc34a82e9055202940428383084a1a4c68740a5963e1a6434e8a3b190a101426b84cd164e272c5918a9110da302435d80c9099e2c8402c84610a3613e4685820b014a16f42b482f90f750e0e006801308221a541c1866d01050e0e1c187a105d227d40428013001a2bcc34a877716462bcc17482a9125e25a441c886f1bed1dde51d8c85089a2c9c45481c511b2146c74588fb14ea2c843a18a7f0ad21d343ec87ce85d3021434a830b11222d62154c0850d2a1ddc4fa87a105521cc472b857d0e9a2c82154c3830f4227d41548af30d2a0ba4350892f14ca15a45908785001a004c2088569058e2eda3c2c189053237c45348c45164e0bac3a6841b0d651dde58f869d190a37c4593474d802a00341538a5a8d671d0c3e987bd1b7d0ba60428695190a37c4593408585522bcc34a85b70a8e151429686930d0e1a3c35686b3163e021459086e716522edc174808d080a0e0c163866d0742043c3a682c5111233cc3a781890532330c3c68a8f06351d3e18588871bd22c9a3a6cb3d050a056c14d842b1a951b9e3988a5a8dcb207c6f046bb8dce1b9438846b59642055c0cb8b931b461baa358c5ad08060fca33fcb030d821a0431b4639861223cc3db8b928bb7030c2ed43759e763d0c7ae89490f0a19142b6838d190218e41ba87890eae1d3c3a687450d8230d414d8f6b0cfe3d5a1bacf3b1e862524322856d06ea0e3233fcf4f0876175a32ccac50c422c52321c5690b3a32dc51a459989c62c822aec5131469070e3398175822211da0b2cb230a1605d40e1829700ae37ba0a8cadf187105360a8816508ae05320c4c18b09b6062229ecead0f0e345a298ce470e2107de4f781f7192512de3a481711825104e59388ff10f900ae015805f02310b9659181e903360772170c56f0b6e112c2ae42b59926) (ReplayFast.packedGroup 6 0x12e2390c4690e41005e5938017002a23cc5b9474f91c6236c46947418f460a7c402472f93f610ec68043af875e2d246ab87328d6710943978ba107e1175e33486b288d7175c235473f9d122c8a122c2450496077a39dc0511735018658f841b00c11cde1b6857280c32c7c5938b230b7e0182391ccdf172e14bc38ac26507fd1c3e20287b88dd32c7c669835b0e711b9e64b88ef02091b963bd88ef099d1b16289850314e11aee2bd8b5486d72b3448e8a6484c7098c1b585e68d6b327c73f426384c61f52359c9cf01911a7e399877a87ff36943bd412787fe049a34cc47d171a11e2326c0510f42201231ccbe716d614ea082c1051692355c68e462584d2357c5a48d451a3918562fc8b288bff351425c45f990ba2b7c5df884a8be7087c66a426b8eb609aa294c9e50a5101fe594880510122f643d1828900fd170e4ac8c32872309a41c845c19d2630422dcce93183916be749876e8b2b3a4460e458994c61d9a2a5ca631cf9150650f87668a6f287c73e43939b8e0e4a297cdc718d514b65808d9c8a3b2c046cf40d181a2367228ac0d11b3d002e068800a89af162439f44cf8b121d0225cc5891b350ebe1d7873a89670ebc3aa4105820a1cea013c027164511fe0c0892a88c310942d7445f887225ca0a9c9f702a51166448874e8343138c575415182a22ca20a6c1a1029910be5508b2288471454591428385ea0a0a1eac19d184d0f1620d8a4486eb278c4c0431d88762182186c1830be50be648f85fe82ff035c0bf41fb802217020b7c1fb02dd0bc60078e288183223c06042dd9236215216cc9c90d16268a16bc7950f262ed2159c88d125a26ea0fac88513b905266e88b011b4a07d45ea831d168a0522135c75d1c720c720a4c149193d09a608287548473369434d8a568293367c6d98148845f0c541f8421f9052353a0fecb011b22002c6ce875c83eb3694005875f0eba1a6c6c88d9c805700ac14d41f1952231920c4c64d1a8505fe1be81fc82832c7c20d80a4820325f40fa896e81d7004c621409f951629241ea405180a22c9c346868f0d0e027c07581010281054e44d8a6082831164594856b164e2a4458f86c3110e34442208b2114ea0aac4918ab1181604445918dd9028235ac71f41419646066c266831110821eb431d8d750862312414d4101991601445938a910d1a1a3c22c869515e61a4c343809f110e29a458f80eb14ea2c8408084d7099a2a04220856b1006054c0a0829f0c7605fc15685d882ff2c9c43680a900b2109c459844f031214720a9c29f16422c9c548886d08b20ce4709874904560c3431d805902ba251c213414190da11644b384b108fd04065938a9108b2221c53a8a6916422a04220856b10da163419e8ca5115214c402c88b303120a6427c8ab5053e2c8c6b583391c2628dc3a48cb7185a20d2075c68d0d1e01445938a911c2d027e54884590b6e1b0a02dc60718ba384a028cb2100a216dc34985ad0b6614b42a085450d0e2c7c20d868d0d1e11645e68af30d2a027c14c84f9101a0a7c02d87311652021436188891646144c5488a8f05d62b1c6be85bf0b7a1bb40758b230e56379c3a48dee81d702a405880eb08b21ba43618b1f08360bac376829f164616fc5428a8f11121cc459482ab06160f144798a6b014a018c54087df0f1a1acc1d184d1103e17544d58b350fba0c6c30a81411af21d1c65782b312be28c2075c2e9122e1bf45a5834d027a129402f8a33053613040ae81691bea13a43ef82d7103e0ef416c405b8d0e2c7c20d8051179a1a3c04f84f9101a1a54579868d0b6e151c2a0852d053e2c8c02b85bf1afa2b1c14c82ab0b5a16cc22c81610d86144c54880eb06160c0c4f388f314d602940318a8112462db406284770222016c0a980c303ae0514249834b05ae05ec0bf82dc81d7058459189170dfa0d343dd805f08ba075c14d87490eda02d405b86e914662f8450a81ab08f902c617585131646075c5bc8b3e81532c8c14f87491ae5027e34980510b6e1a5457986870d1a2f3434784590a8214b45918b1f08362b1c04f89351b91027e58f80570836376403a811503162d4404f893503160b1c5da8a60813f170c3618a8114fe144c5478b6b02021bf4362834c813b1f8c479408585ea1c3a028c687163e021434980a916822c440288ba505562354594868d0d1e3442042c0850d2602a45a0854f0a5e152c34a8687163e106c17488d5165214dc075868d0d1e11645e68af3013a2c8410f8b290e622c7c20d811902c226f456680b1013e0a7c0f88b29085e250c2fc863483e325bc22f896d11ce21bc38b835105e2189408981f0843f2afc3d48d1083e3026c67b40b1963e1bb404fcab31569027604e829f0f422ad204ec08501522d041c3854f0a5e152c34a8687163e106c46a8b290d1e1a345798335022a01d433680af01622c8c04f866f013a1cc459187a108b21b0c6888e370a262a443a1821f069a1bf43e781ed80be2fca054c0eb010a1a4c3438b1f083632fc1d7875501a2002c346868f08b233547758bcd1d822bcc34a830b060e0c2418182f51eee2c8c6ab8b451cb215ac02b8dd91b3e1b0c60187e914d6384408a80750eba2c846a28ae1151e3cec5408a7f1cde19b40f58d9b0cfa1d94080829909f20aac2de843105262eac054806300d236946028743072612e43e78a1f1cfe))) (q (q (ReplayFast.packedGroup 6 0x10044a3898105ea2dac207863900760cca08fccc913ee1b0a036cb2100da2ca42fc811f136a0a7c02c8441035224a447a830f06220e1c6c284411296212a0d4c06d1652018454881a8825715f409541a99c7e1a3c180412b965226d41638bbf12f5047e19e843b0b260e2403680610c6a20a458f8b29127626d432a829f102e016443684cd15fa27840d681cd10ae1c9c07f8d1109a619b40d48af1023e04ac36a459380da0cf40308b21103e20ac2c9829f00b21484251c4a309361cfa31aca9100c1164e59486e3110e1954568891d0b262b9c37f4593965226d44a58caa899b0cf40368b290e621fc219ec06100da2ca454881ad06010c4e4638a8286032a44436829f00b220a457e8e3f163e06a469480cf0daa04ac19a811f084a30f20d6c68f0d1a330a036c06106ea2c84327819b0c6a0dec14f805900ba1104271859310522c7c18084fd11ea167c2af85830e7e01b40348dff091604542688da9035a0c4a180cb210c9e018402c84411522138c1a0837b0ad2263c40b89d5060227e44fb8a1b15dd0c064368887053e0ce451a874901521cf43c784cd067a0c021a0c30706810ee62de83b88c9f0184327868f0d1a2a44661464f902e201a2decb1f083623cc06b85bc8c6b014431a433d867a0ab429888348c6b205c403461d858e0b142b94617992616e22dec06902291476349894289a734a473842d993520b6204ec14101390b6644882d8854312745b34257992626dc486864e80cf15a4672406193423e8c7378b271d82355c37882691abe1b9c28e829f102e01644ea8061100e16dc66e86930d1e1a346e88b1f0b7e3bac30b861d05422c840f58067137608e40a48c9f1cfe0bd472c8d570a3a08e464f8bc11056207c18589cb1e76205c4ea841b0dda3ddc14f85a912122bf436187e9150229fc07f8d450a2602c454d8d1d01521f64644865d0fba2aac6a48b5f1cc21dc473b83e5192616e47668ee3164a2a8c4d987811e8626745858f6f1dbe3d6c7648f4f1d6a12642498eab1d5a13442de8e7080cf0a7c40b8cdd13aa2c9c58f841b066a201c3498ba107ea03bc65f89bd03d61bb477585bf1ba216dc7bb868d0d1e39bc6ab82691abe1b9c28e85a90d86144c0588a8500562d2c37e834d0152245c6d2823902921f7c5fa849d00be0c9457e8c9f0536396407f87d9146639fc05b8bc10fba2f242f78d4909a6095a030c81713aa2c9c14f8067060e18d43438b41173e018231ac817100d149602f8e1c89a7205c403868d0d1e16a42db80cd0bba332212bcf631cb239bc79d8a5904ae33cc3528d4519d616ec3a28e61136e19ac62385b90eb50186593830700c1019e40b8bcf164207ac5938b1f083626847608d570de209a46af86e7053e205c02c89d70d2a16fc6be833500ce26ec7378b2705ea39646e88d570a3a08e464f8bc1029239fc415881f1b4a0c2c3498eeb08361a54376868d0d1e3ddc7d1829f0b52242457e84d30f16205c57886a9078a2c8c59086870a4a03bc66c452591823214594868f0d1a220421882ab1a21134e36187e914fa29fc07f8d45197e144c0588a9b1e76347405487d919121f7c32e87dd155617546a48b5f1cc233ac3b88e770e8a0f946498c47138216e475b8eab0ef20dec7a784a30a49019e346868f0d261a54593841b09a62d0446a83f11796019c1c280ef144218d24ebc817100d275634a8806939729f430c8a6a8c6b2ca432a88171a220aac39384310c6a17ec44949bb82821f8c4794995932a167a015cb1f0a2602c46c3834d02d200aa4d0c81700a2201a4a2c2fd128926563dd86d90b7d262e20d808493130bcc6c040c7818e16d24c3c583083e261a299cafd0a6621ac51c898394621d240584981858a15a403e49739a5e17023bbce610eed246e48d815292df322466f46f199aa1bc4669496d911e24223a3cb1f0c0e04d43a3496996061f2a327c6370e8917962c885e50c9d23d649488f50f59258e0cd8e10916722cc53947778a961dda36ac9b50da9257e6e8826492b3078c560494d8d1607d20e7ca91157107360e781cd0da9251e59482c50ad20e9218dc82b0635129659482c50ad20e7224ec49d094a1cfa4a2c30b05ea369c5344943925e07d224aca8109290dae4f2836a837318940dc4937923a2afa0dcccbf037124d61bd84011a4100ae03a802a925715ac03c45c19a3227542e0426584ca2e5a48fcd910e45243e162833291cf243c5ce48e3812e289246dca911139234e5da8b36919708e46c88db4917715f469245379cc214da36ac8170da9226e1f687f3191e3412446c5691709093e123824f022921f61538ba890ef2a3471a87a300b921d60cd81be90d32d8c14c48618f5a24a2387c70f165121564a4891290a321a449a884d939e25320fac9a903e9117e731866a8603110427181e702b9068e18081a308bd212e2718c0a90732b8c7ad8e2a904320a45a74803818635fa400cc47131a2f223f3c50b00ae106c43a45e9936a17a23ecc7d101521f3a3aac2fd1a7506e658f8cd303721d523eacb210336139c41047d389ce3a323e5cb7f15c91ee66a4834b0b5d158e34388150ac50eae59481e91bfe0eac1d047ab9a8a0eba3c2c2611bc518966aa86248eef34642e0834b97fa39da173c2e7172a0d2a3b7cb1f08362a223b6c28516411d9e25a85228eb73adc6ef47559a8a) (ReplayFast.packedGroup 6 0x3d0c37b475d8ee223841f2878e8ea73dbc37dc6fb0751146e4e7893f0a351d4655485788df719142bc46e7964e1b9c37d46f79e76194c4a486450af20ea42b6c56d0deb1e0c32b850f1e9d1ab658686451e862522353cf430ca50f6e3318ee107b50f4e76f83d28d431e647b6469795c61e02332cae31eb9195e55187808ca72a8c7ae464b9d9e3b92321cecd0ee918fe7668ee48017002c3af463580161d72306cfa30cad17a67d187528af33e8c3a8453393da14ca2a8ca910c6914f656b8b2285b31a2416c44d78b5221a217dc00d05f511fe0c3847e89731e5444544958f16204a22dc981165111362d9898687ab138c24a439d91c62ca219ec5e91651098e73a826286370bd43f3430d81d218fa0a6c2030299089e07484d6838b13942bc41ad84060f520a8c8a10619049e4b9885681d30ebc25c40e581ca03a432580c10f1620a4408876119ba16a443487b50fad03be54889ac81db20a434381c481d32c7c06780e9052e03b420d8057066a03bc590809d067a2f4a076c0e9164e2a4407287310afa2d743f88b271c7d03a658f80cf01ca1e2c4fe8afd0182054420d8057024e2e8440b86e3035a26d449d86a7044e21a41808aef19b2058c37686ad01de03b4074878d17a61f0418d830b12c9049e5908151118203943988afd0f160e741558431024d054607281510b6e2c9c44381cf044f1e2c0d68e7082a32c8458f8151089a116c58f850108820394398822688b7073459388870f161104271819b102e15f45488b5d1c7e1be459486430d4e1a34403444d964e221c07281cf0739089e494830f08a61832093cb1f083619e418180cf110223041478057050a05842b5889b054e1edc2a8808b0dea089c33687e1029e1f6427b8511024d102657e8820873b15f45ae8e7085c7138c3d68d6a823f3ab419f853d0eae2c2c42d878907ae387c1158e6e81cb336c594837b023e2c7c20d80cf1ade11642b484050f16205c5908b1f1652242466c8a8101ca03a4076839d0f820b0c625411f911a2c7c5938a91110e2ca43c582e30b6e2ae408f42e3964e0dec20286530afa11345b242d7964e273c22d878b15fa0b8a117c2bd144105460a8878b0485054616b80cd127610240a882d7102e1e2c578866505ea08ba332c93b019a2c9c30786a0881329f45da8d831ce10b5e33282d7114a229c5d7824285af10240a88b2906f619941858de9163e205c53e82d68ccb05444f18a7d14d51026593815118b108be5f6822f163d0e461c88c9680572a4458f82970836015c015422f881203341178ba107ea2044212866510d62d82117c8290afa347c117886b0d2d1ace5eb8bd28d432c9c5488bf88d17278c53b8a8514e519de277890e8be717cc68e4653884a2714687460d88623612219ce591285104e59389cf098908ee46d8b2682a316dc0a881cd164105464dd8b270d66033c59389bb10da05444438b2682a308ec4be86530c1a2dbc0a88921084237b211dc9bb0afa2c843f2885d047610cc53e8b2715222c9c61b84130e7a1652306c86d080a0dec3068dec84772b7c48c89a510f62bf4593867709be1a2c35086f7106208ea3f2cb2710da033c4f186ff110e29f45488711194a104c21389c51a1e1f945b7897d0ca6248421081508fcb209c3f2844e93772ca44dd89c1043e2c7a4e0c3071b1526ee594840506f615f4593886d0c1a2a4426246b397022c7a219cb2710da15f4067840905fa00d421986b305562e2c548860f0e2126ce57e85931c350c1602c830490f3016439f468b964e27144428d66833f1a84345819e860b2c7c34e83048c8721b45488afd182608ac3218a350e92113c15688790f76057414f81df8092077a004c82b00111c0e17a8cce838b18143838702835b205c5ae81ad0389222e346888a80db0c0c184806c86ab0c641aa488d8afa30220e0c58503811a9e2be8b5d0b511a961bd888c8b4f1a9c35285a685c720a417149a19cb22c9c736867b1a35250e7308cac8b2b250c59342d7979e0b5c4844407880e16b41fb434b8b2a0d2c2dc481183060614665471999d61c6467442579b4a26dc64982570e8a064c4084959832e25624cec7930485252e3d187249287113c5f282a290af39b45938d2f10ad24364798d6c83ef398c73b81f691eb19ec5e14813902635c2463cdbd0fd636ea462c02300421f2a0d3c18d031e2da20d2c1a5034e2da2457c01900361f2a42bc67b1a3120d66448dd1155519ae72c8c9d0cd616e2410c5930dda03fa408cb0317911f4e28a8b4d1cbd1e3e5928fa3115d1de63fe8a728eb7208458f46ff89fa112c37f424d9522305a123c247049a1cfa39bcd870f7507160e288108dff066c3e946f188762e7c37846fd80b2144c39f46f189fa138474646e79bda113a36ac2ff08611b2e19185508d5301643a481da8cbb337c132464f83362c82269c2c70e6d13362668bdf09a518e64d48baa8c6b2c9c58f841b052e027401542b5856a3ad22fccd5f0dcd164e57e88468afb15f43c54141918e05022bec0611569134e0e88b2c899b074462d422b90da2a4451c822b06710cf6460832286671f8c65c829286031e4c40641e183c20a6a030c0610f15073618385b71c0506b6030878a82832ca44628401058a3754365406d963e1b640a0829280c301b42db8061110e073c548811e83532ca42b484ef058a)) (q (ReplayFast.packedGroup 6 0x1b5c09843a59daa3b5c1d688a3076a02ac288853c8243048416183a48a6b37645408b23164e2c8458f875913ea106c3d08af500ae14d449b89270e2e249418587368a6b2c8c58f8b210eb224147758cbf164e355c7378e59096636440688cd50bf236d46e88c9f178207ac6a28d990e661c8c389871d0eca15044528a811eee015c7a78f3b1d5a24940f381e3186a228c4c98eb518422c9429a8ec11d9124164fa81a08eb30734593411f963e2c9c34a8b2102c22c8c02b856b023e376458f841b0c2228f40388116823f2c9c5908b230eb207347bb8b1f01b2035c3db856b1dd632fc6ab8e6f1ba212cc6c880d10f421a541768db5193e07ac6cc8d450e661c8c69787130e3a39642828589114a2aec20d89f515ea015c66a8f4f1e76243c0cb8ab51442376457786c311e620ac40d8513150a02c45a5834d015221bc06d8a311d82208c62e8a53195e130470f8643115e1b0402f89050a0e264c47083e5180e045c4f88b25188e092c48e8be91d6e36943c1811e921f2c7c06c80d70f6e15ac3d0869516420584591890f19c611f408887bb1382201a310c621158a045a038c07700e2086a487ca81164e2c8459181cd163e106c4fa816100ae243c6ec871714d602ac013830b1b0d24964fa86c508b9243e34a86108eb32c7c4fa8b2116461d640cc819b032e0684361851307051d6644887a10ad62c8c590869515762c7c4fa816115ea279c3f48759079a0f8c06c89ed126e24945648ac308691d6644889f516462c8434a87a113ce1fa455d8af50eb224dc4928ac9158610d23accb1f16462c844f38b2913ea1e842b580d901ae1edc1f488910fd226a459386950836058457a892f1532268c4e389bf0eb21a54308475984da144c53987591502243a1c1c3e901ae1b641c18b4a93db2ca403e8095057a0e8c153861e84db2c9c02b8d87122e1eec0ed889f0e9232841368a3093cf073459349dd8d4639e24ecc51313b11a8e0af86a30d3127664ec8b269117308444549d98156103c1a643db9e7632fc3218757077632f42b68f4307b61c641e9425f8982097a222cb29058a10042f888ef08891c7606886348e3733ac67486370e361c724ebc48d124624224e8c1ff046e18445f047999e9e3cec093879893830a240dd467786ba19da389ccd51b2239647308e770cd60d2c6038993192633ac67482af0e262da2478cc1f1926264c4788c06928733544a18b1e93773cec0938e6111c239dc592856d17d23d0c3c18b0d0c1a3b241c68eb50af2324c32288af19fd26b65298c4c932739647308e77026115de6268577188d233e20088ee8df73b2437b8c210df515de3a58577119d046e1fd83f88097046c025829a930f3d3c79d834b0c861d741f286f69303106c36c858c92e71e8c0ff8a8c92d32c840b08e3090b7398c64e877710b504c60988c9c92cb237c23e81350c0d250e2ba833e8263324c4b4818882372c7c098811a867f364465f8c47067e06941578a1d197523c615781a50c6d17062e08bc88d433d3c79d8f6b0d4218c43c488af06ba34ac3ab46f79e9e3b54582869111e21bda2e0c1930c6d0cfe6c88c47118a22bc3e58c29067d0cc668c85c1118a22bc6148b96865b0cb419884768cef00ec33b433f96060cfa3ffc51318bd1ba665f86e8893315ec3ff44938926126423e48cf9b2218c42c88d4112851f5e79d8b291d56049c75a86431d920f943258b250ebe2fa458687831daa3b5c582860d13261f5c1d448a59a921ee41af89d08aeb364465f87330ef615d242aceb70d591c867a18b250ad91c566898715072507de0fb8eb484bf097c29145999e9e3cec76086910c862152130c261119d06d6590859902c228340da85fb0a1915d62ba81911149172e2e587208f3f1e7c30749438ef624143a5493f9e8a199238cc6c10e322b6247ace6d11ea2c9a490c637099d243e161867290ab1d5c1f28b0d0f121e0c7a18b1310a90cde17e8336863b0dec18e48ef96520df426a471d8e3a16c2471c723172e1ce446dc6c118510236463808c914f1e0c53348a59b221d2c7298188911b0af462f483b80be0b9a21fc43f0a1620ec4798b2e83ef07dc21946fb964a2fa4257c773161a0f947a187831eae3dc437d44a782d612bc253488b9d9234cc29acbe91ede19143b98b0d07ca3d0c34b8f570a69194e6108d330ca51f963f283ae90f73ddc32248698ad233b23a8c60d0ea10dc61b8807290b7238475a8b251d92216a3a9c60d161a1d4a42dcb0d0ebd165e7a1856c816702cc2cb4751871a32cc3a848019cb2327475a8ec90c962c941f0877f0c1a0ea42bc86451ede32cc5868dd71dae2c1440087568ea732cc3a9475f9e761d7a2b6cf3b0ad9044e084811318ae2e9a422c82b108911ae277846a90af0a7c4064821945a03223b7cb1f019e1dba3ccceb50d5b1e647b18f650982190c1f28ec90c962c945f487830f3218347b2838d14a615e470f86ac9027142c4d840e581ca1e2c12148118f762f6c14d47e790da2132329cf3b0c861d5c1f28dd70ebd15b632989490c8a15e42b6838c83f331540fc47e591de399237bcf3b1d92192c59286f717d23d0c3c18b0d0c1a3b5c1d487e1931a1f5e2bc8b5f15511ed62bc838c8df7183437d47998c863b241f2864b0f011e3e76481a718f10e4608288ef07211e063bf8b2518cd1dd6349894c8ebf) (ReplayFast.packedGroup 6 0x2c8c59082ff11060734033413787e22574224832c80cf2ca448c869318a622444e38aef0c22242440a881b120e29e446184691b1900b617b8041163e2c8c5908dd1164e07347bb81eb02c2351420d8e5900ce1a4409b830b06060c2404e82a7078e3bac34983dd0c22242467789071502023c03187c11aae3aac58a802d070504de5938b231642073403386911cb20bdc58f8dd11eee351420d8137054a0d145918b1f026e2c840cc82a5164e073403382f7083615ac01343459dd6163476083451b4a24ec0158cc2804f1a4c0608b2102c22c9c58f805712762c1c2d48cc3156a18440d08513053e01c412c8d87004d04de03386911cb20bdc0208b1f16462c846e88b27039a3ddc6a2841b079a36941d28693164e2c8c59081cd00ce246462989c7112226d43488e5905ee2c7c6e88f7703d605846a2841b0ad6015c57786111212205440d8071150229e423487c10bf604dc1bd8b17072e0e545ff820719c504de75583b5040e241c04d80631aae1b4458a813707050e96775858d07490f3658f841b014a341a1dacb2102c22a043e089b50ad62c9c3db8ce31246320c0888d950e0219cc04d8a211006036c4a7835080cf37440338b2700822c845948693076a0c0c18482a71962023c3088bfe876b1a4c17b8b2700822ca41bd86391cb22c840b08b1f083615ac59183cd0332224c02385fb07c607fc28c83b50d8d0f8e65f84b31b22034466a8d45020a010458f8b23164237441358db5193e39fc756858b1cde2f046cc8b27039a3ddc0f58da51b5e0cc46ab8733128615d41c18723136e228c56c8eb71d8228740d387870c960f6a1e6c69316422ca41e68207011e18445ff43cd80822c7c5918b21164e073417b841b165237143db8e09057a338c5408908876b08cc5b84383997e12cc6c880d119aa04141358db5193e39fc2c58b271cde2f046cc8da51b5e0cc43b98041163e3d3c79d8733128615d439189b71d6e1e1c6108d3307762fa43af878307a618341c685790c8a3dbc61a8631160627cc0d3866285ef2c7c5918b210ad61a5406b80d90f6e0bdc27781fb18c6220c51082c10c2225a217bc041163e2c8c17b83b51dd60fa434a8b2101b2035c59381cd15de206c40a8611136a1edc0b0841b0ad6015c1f183cd1232314c4488d850fe6156c4e38909056e2a0453c856719c6051c1c18c830f8211a415e80db0a222dd46ca870106a20dbc2f7809b06da0abc7168b2a876b0bdc3488e6f00822c7c5918b211ba232fc2598d9101a233546a281051b6a327c72c8bc101b2035c6838da504d639fc59381cd1eee07ac7a78f3b076a31c46ab88a50e26250c2ba89b71d6e3b0435642f79cb22c8c58f80d900822c8406b8d070f6e374459381cd1eee07ac6a28b291d5a0dec4348e0918e20af46ab8ec119c60bdc5408eeb11222422208cbb512110f1e7378e59197e12cc6c880d119aa04146da8c9f17821c742828e7f1b323ddc0208b1f1e9e2c9c79d8da51aae1ccc4a185750e4626dc731866b114a3adc6108b2517d212bc7608ec8876b010465883a59d820d1665f84b31b221c7428280d119aa04146da8c9f1cfe3aac2c58e6f178236640208f4f164e3cec6d783310eba3d8c7b28a510262398418bce77062d0c9e1de85ef0fda198441643179e9e39bc5938f3b0eba1f5c7b18f65192613044d640679b2233546a281051b322c9c5918041164207347bb81eb1dd6396465f8b291d5a019c18183091c1211240368ec11aae0c5a033c04116520dec7568b2716462c840e68f7703d635147758b1f0836163406b80d910d2019c6388ec105ee355a18bc7330e460bde79d8cbf0966364438e850501a233540828db5193e39fc2c58e6f024e190c1f28e611cee36940208b271286095c75b87870dee194a0bdcd9102f509b658187190d82088e4708c350f0107b620880eb19dd05f67568ec10f3105ee66f8714826304146cc8cbf1b5e2e5c29788c71241048614d8a3f164e103c14d810706a5044e0908b28808301445918b210226010208fc11f0d85044e5938113163e27d4277816100ae106c0988b790d86184408f81b28263292c5938b1f08362c9c089856b163e27d40b0805705ea0bfc441862113b21b0a08fc513064e0c5c1a6411385ee3812021c41b0e05010608f87a1164205845918b27163e015c2b580510836044c58f8b2700a22c8c590841b0ad6047c3d0816115ea015c0cc819b032e2de440286111bb21bb44fa8115066a1b0c28980b10152092c3e68041164e0c2c0018d87069a07b4111404192122a040d9802d0082010c0be817b016e02d423e854d17c1044e0898075023b0a7c41e8071947a01c408e41139bb22c8458f8b23164e14d408f80510eb227d420d856b0f42058457a8057066a04c44da893715922b0c577861119161b0c4e08d8f1056144c54287bb0bf6175408986d10a9a2eca098cd9119aa2c8c5938b1f00ae2c840f5811f00a21d646e88d45197e12cc6ab85f91b321ccc391813102c214d420d8335068a30d47378e5901a236d464f8bc10e261c743b28541114a283c7bb856b1e9e3cec5948ead074a27d43d08af516520dec593841b1352224449788b10fd2268c4e389bf04da144c361426d96522c9c02b845d04da1eec1e38120874b0dec75a8eeb0d620e94760888a826339bc72c8e611cee355c5938cbf04ae))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc4e885490c22326c3618be116ba08b411886fc828b36940d38145009639640138e6f164e2c8c65f84b31b221c7406886910b6e37447bb86871a6e14140608eeb1aae2c846a282ed0c22326c0f587331b3236d4152889502f6337c391877b121239fc5e08e61114a0294540834b065a3aac0be41a7828a07240ff8b29164205841308b2303d63b0465f84b31b221c7472c804b1ba2141401385b71eee3ab47a78e6f164e3cec06881a91a8a0bb47758d571b3236d43998c9f0cba39fc5e08e61114a049c73b87990c86069a0f7ce611cee3d3c79d8799034f324c1f288af034e2b644dd417d9b221dec0528eb502f907267568e6f1b4a364465f81450096009c6a283af1b3236bc6e88e59096603446da8c9f0e3a141473f858b16462c840f585b71eee06a47758d570e661dec39180a51d821e620becf4f1cde2c9c79d877307ca30845928be90ada1e0c7a1860d161a0e343c385790c8a05f47b741a98d0e2c840b0882916520dec2db856b13520f2c44889c9134624b469f8e8f090a18443d182a51502241c5568113011e1eec671822f1b7105160138144830b0974485417d9ec63d9425f84c114a615da025c02700961e8c4148ab4826302541d540f98136241a025c027164606a4590804b018203e434389d10d960a9464d40f99cde39640138b23164e2c840e6804b1ba232fc2598d9101a235141d78db5193e2f0438e85051cfe36640e48eeb01821a444da8f7703d6058436f86870ad636946d78aef0c22326c40d8907155a0a9444a85f716ba026c48487050da2355c5408a7917921c2c37086e918d2351c17b8d4907021c8c731866b1d5603e208ccb071a15012e59381a91646009c59081cd1eee07ac0b0856b1cb239bc65f84b31b221c740688b291d5a145c0838d570fca36646da87651a8a1ccc0bd8e7f0b1637443918e611cee012c0c5818505b23bac098817d04c216042c28234809739bc72c8b23164207ac6c88cbf09662c9c0d48027039a2ca46ab87e51b3235143998dd10e46398473b80d11b6a05ec5e08cdf1d5a0cc438e87651cfe162c08385171eee05842b5824504c216042c28ec10096190c64981191dd607ba122cb27004e06a45918b21165237446a281cd03d607bc09842358096324a098cead197e3bac760813083df0dec3438e8f0c220a94483808f10d107263448bc68353009c0a2c7a110522ad209dc7a110522012046ce591cde2c9c6c887891daa3b5c58283b1131a07bc5e4808d07ad04e66698e6f164e351c19f41318966364438e8e590a0a03441d78db5193e39fc2c58e6f178236647bb8f4f164e3cec6d28daf1aae0cc439986430ef60f9405281219d6a1bea08ccf3b07ca3ad437b86ae820f0a1c27684030ac904163d18e5481f33cec760877107ca3d3c4708b2517d21e0c7378b27014a1d2c75a8ec9161a16647a18c471eae252474181a70d42244a052ce6f0a5e250407e4067896636440688db514ae236c1c8404b8f962ba4137890a805b00ec30887c2800b364466a81051b3236bc58f8cbf02622e5c297800518521b04267402b81ae03641538cee804f2c9c01382f5005a16dc5d08b1f08362c8c02b8b2105fe010449d802b0d1e37ac1928e0b198500ae5938b1f08360bd4591802b17420bfc020840b110613bc0b085b30b5a15ac02b8aef0c2201c44838be10f86026c1ab85fb00761b441a6812109ee1e6c13a813b03920cd2020cb2903520b1420088ef0f6d00ae58f82ff03f613bc34a80d718c628841978d8f15dd009e013804116462c9c58f805708362c843f1806d00560294023cb1f052e04540ff856b049e08d43928be1088e1edc51082450362224a015cb1f008215ac590802703fe1a5406b80d90f6e1c944e840279cde3964020802d1ba232fc2598d9101a233546a281051b6a327c5e0871d0a0a39fc6cc8b23164207ac0138eeb0b6e3ddc5938b1f1e9e3cec6d28d570e6615d44a18723136e398c3358ec1114a2152013c02d0b6e2e842d985ad164e2c7c20d856b16461a4c4d483e707d6224459081610096066444980470bf6009c0ff802b0d8e2dc411985e704c615241a98a73020e03e45408ba6804f2c8c01685b71642012c0cc82a502c20fac1e583e70d2639645d08b27163e106c2b58057004e355c5948ead00ce16fc04a8071053e0e8c14487a70c3d012e020802d164205841f583e713521a4c5d085b30b5a2c9c58f841b0ad62c8c02b8139052e07fc19981190b7e04542238725056e160412482330f762f845b6828901361b3c0258767027504e601685b71642058444883eb07ce26a434985b30b5a2c9c58f841b0ad62c8c02b83451232314c4e38aef0c22242440a881b00e22a0453c843508d21f0416485fb065a0ed410389070136018c38086d1162a0b1c09c84cb08ea05141a64345805a2c840b083cb1cb22e842b58ead13da019c6ab432d85ee2ffc29f82a7057a302a17bc08f0732338a09bc08f1441019e5938d9119aa35140828d991b4a36bc7378041005a374465f84b301a236d464f8bc106621c742828e7f0b162c8c59081eb0b6e3ddc58f8733128615d439189b71d6a1e1c3258ec11e9e3cec3218757077632f45f4856d0f063d0c30683d3071a3b543f08ed6805b2c9c58f841b0ad62c8c590816105ee00b417a8137164e2c7c20d802d05ea0bdc49a8b290816) (q (ReplayFast.packedGroup 6 0x1bc2d98113005a11ac30f8ac5155a09fc44c835916761052037c56b0876058434c845303f613bc59381051b5a15641c384310912288402a82fb07a201ba062c027005215ac21d8911164e2c8c58f8b2102c213bc0fd8453083a0bfc20d86d90c36220c32c4031964600a40138b21034e00c2037cb2705ea142c1a4843f00aa212423b4031964e0bd427781610a162c7c02b8d6305fe005c20d834d018e0314149843b0f4215ac235847700e2196418c828900de0fd4349880680530454591802700522c8421d856b00622c9c3f881cd1052046444a8ab513ae252a08cc0c1023239c208acb23164e2c7c02b802700522c84229843b0ad600c428581cd002e106c22686d91276047c0a18199144210c41538d850aaa16b408a829f156a1e745da89d6822b2c7c0b0856b022a0cd403181350266241c0d588de82872c8c590811f0052009c593843b08a62c7c00b86d90a1611342b5890d001a081c1c385610e4a36142d681e7164e015c285863b03b60a5424f848b16960b9c41189230616134a08fc0310052009c5918b2708762c843f881cd1eee36942298b1f002e1b64285844d08361a4402b8cd503d605842b58cbf0966364438e8e591ba21414737811f0c0e042423e8023143a065427684e900ce09e41378ae9198a327c760876b07222f046cc8d491b5e050c0d58b970332288473082a71a8a02ec02584cf011e0d2c3a58eab11c2311c75a87871aae0f6a0a1cb270a1626c208fcb1f083616fc32c829f0f462ad2084c60702860a6a025ce6f1cb200147308e7719aa364465f80fd00962c0c267402983922c8c0138b2102122c9c2858b1f00ae079c20d801702c2031c08f8a211bb2045419a843b00c601a402f80290ad6087417381ab0c81047e593850b023d0426591802716422c9c58f841b002e015c0b0850b018e04245108dd90b7e045421d860700c601a42b5847d03560872084cb270a162c7c02b8017018e37645938b1f0836015c0b0850b0b7e181c4088109087615ac23c41438212208a063c6d9018b3764063404b9b2232fc1d78d991b5e396459380a51926133c0d285c080632c8c593804b009a2ca42bd80270a16050c21d843d164205842298031033228841538a4d011e1c942d685b3171e03140d584d111be12240eb4031964e2c8c590802708a6012c00c801d0f760584594843d04461a1c41480310f460a9c41e819680632c840b08b29087a18440de8bff00623a02111c02702862ca45938b231642114c025843d087601342bd850b163e1b6448682070e4a128424682e71696208c491836f061618720ebc36705cd065e01881bc82872c8c0258b29004e2c840a181c9164e10f4510808f032e0584026850b163e106c36c8dd9066a045402f802900d20b9c24b848f17fe06ac26841439642006400e87bb028507264148c8a82872c9c285811f809a376422e404b804e2ca40258499164104765938e410535012e0258027164e2c8c08e811f03922c8208fccbf0966364438e8e591646009c594804b023a3744282843b0af63ab47378f3b01a2181c4738b211b2e36c42ce84e91eee28740b58195112e37f413782791b4a20a452b8c9f1cfe2f042c58ec10cd2047c2da8369075a351468c8771075e23846cc83bb1b5e2e5c7308e7719263ad47648d330ada06a40a18f42839320a434381d703921e8c40241d796520dec21e8095087615ec2858e091b5a041c735855f00aa06643d185831c9a0eac0ed41c98b6616b4594837b02c2025421d857b0ac2187c06283a107f616d40b8c4e911bd050e7758b0c823f0dec6d68e6b0f4610b208ec04b1052322a063c1710e7d012e08f8b29004e10ec5918b27163e2c84229801708360dec36c811d1136031c14f804b0f462ad2025cb23163e009c5948b21164e012c08f843b08360dec08e8453002e1b6444d80c7052a05842bd85610cb2176454084e90b6a0fec1fa830b1211031e2298b1f002e1b64593841b0b3a10ec02b857b0a1616fc06385d910220d340d58a210b7a023c5ff411d88a62c7c59380170db2106c285844d00ae16740b0843b0af61a4c448811d0b5a0f9c2488b67018e0a7c14a81430f46201208ec453163e1b6420d80570a162ea443e87a3033204746e941438af61584392836d0912208c491861c818f2c7c20d859d0876015c2bd85bf066a22e42ec8143032a13a413c80c6823f2c8c0138b2908762c7c2bd8b27164205842ce81c90a8e151408f80950c3e0e841df83c90cb1047e02b850b023d0726593850b163e015c2ce8453087615ec0e486930d2a2d0c1bd8207191a047a0e4cb270a162c7c02b859d08a6058421d857b0836005c36c87a1023e047608e85be823f22e43dd816b1bb2075a025cb23164e073459040418f4220a440240279646009c0258b21164e044c41484f1039a1a1c02081610ad60304334811f084a106464d861116c20e9c44a8be10f8621bc1ab832f0ffe0b9a08fc68702c2030464d8611112a2d743e1890900b20cbc502811e834f20a43d08ab4822720a434387a3100903e63668871051203e2020cb271646012c5908b2909de05842b5837b0802010422d8113033200dc643417d9d823cec4518222828b0bd417f8ba4820b220c01b84ef0d0e220c08281991b1d048679d864307ca3d3c090404b828a069c02580270b6e2e8459080c10d0e) (ReplayFast.packedGroup 6 0xdec1c4838708622ca44f087b7106e24ec34c8749096e315461d85a902a20a8a082ccef020a013a090c2ff1105047e22986d482372e5c0f74105952215ac2a98b1b020a110427f41058ad6154c223802b12762bf44368a910aa62c6c3388a390e5e08ac212841b0c1e37b4454853104b5031665f8cd30dd21b9202dc2bb0886130a023c005004e2c8c0238b2100b61a1c34287af09f223ac4438e110f861104197884a80b7221c2778161165215ec1628401093217c423a89fb12c62a443d889cf10da2bcc709805b0456031449c807c809f2ca416288ce808f009c02388871be1011e591800516421bfc2208b231642066c00284ef02c21ec40138b1f05fe111454889f515e608ac2b5890300b618a415682a302a238fa002c027000a013c08280470d0a1a1c414843b02361e8c4024047800a04140278687105210ec2b5811f000a011c21d856b091a248a08fc7250f46201208dc56b0e4a2bfc2eb88671935011e5918027000a013c08287f116422ca40238685110e2a443f3811b04822c1a08dcafd15222a345138a72820b013c3d088291569013e0028027009e04142b5843b1642058408d811f1502248c49d843b110e030454881cf092612342438cc314361c945ae874110f1047e013804f110e242208dcb1f164204145918005087615ac08f8a810236248a08fc04f004e221c484411b9652325415e843b02c20b6c2ce837b0ad6124c24684870a42155422685ad040e28840ee81310f75045614f8804820b009c02788871be1013e0028b23009e2c8460a84390b6e24a4171830f06220e1c6c2404f9646001458f8b21033613f421c856b182a16dc49482e310820e1c6468d971bb218ea023c05d0b6e21044944005800a011c0138b80808f3ab472c8cbf0966364438e80d1164600141ad804719a60e446da87651b32009c02781051a8a0f0459081eb02f615042c58685110e3ddc7a78f3b039e37443918e610eee3b043ba8eeb0d5a3ad464e81891aad044e4e18afd10da221c5488a73045628d453f85b10b41041602789f5004e221c5488a68813b1a1c04e40c591d2131c227860511ed013e0028027009e2e02033c7070251013e5918005004e2ca403385b708820dec2908aff139e21b433480ed12d62a440274067800a009c3428066813b20a42e2406f8f52201a033c9f510a2340428d4053861622141f64047804e21b400289cf1646011c343884d170219a40768afd07122ca44b58a91110e1b7c027805313f629cc51a822b14fe29e4140826712fe0a8c28382050da5014e65f84b31b221c7472c8b23004e0014023882910da21341c48b811652273c57e866912d62a44076804f1642374428281eb1eee1a147568ec10d0e15ac7a78f3b01a2014c0d48eeb1a8a0bb46ab8d991b6a1ccc64f87230a8239843bb858b0d5a3ad464e8067152236f455382671c461f1c40240678e961dec6d281ff13a21c92029cafd0cd220a45c285530f4608a441688cd05da1b6c10b8eeb18e236d472f85910c65013e57e866910522ef443b805d0e7a1e8c41682171642073445f4047800a009c59187a101da20a43348af30d0e15ac44389f50d0a384c6808e7116422ac44b185c916520584037805304b239543e88acb1b262d5a002c027018a2a444438d51000900c6274847708fa044425a829a800b00145908027018a221c0e789b5152215ac57e8e3f127617dc5ae8d0d07aa248c64188d111ba0412002cead197e12cc6c8871d1cb22c7c0338b231642374428280d1004e031454880311a8a0ebc6da8c9f0a82162c6cc8887039e2ca40f581611eee044c77581150a7e111c2248d570db21ccc39187771d820014321817f04c207bc3db8e6d009e106c04e8046822b019c76080050ad607fc392858116522c840b082611646009c58f80c5152200c444381cf02263bac7568cbf0966364438e8e591ba214140688d45075e36d464f85410b1636642d685b303d63ddc66a8f4f1e76355c39987231cc21ddc32186ad03de3ad47368c9d00ae301c12384f719890016591802700ce2c7c0628a91164200c444381cf02263bac7568cbf0966364438e8e591ba214140688d45075e36d464f85410b1607ac7bb8cd51e9e3cec6d280051aae39843bb85751c921ab2089cb2906f605842b5869307961dd40c082a50bbe27b41ea82c3057a1eec1538aef0c22270409b821c806303140138a91110e35447608ead197e12cc6c8871d1cb22c7c0338b23164237442828b290d4a36940188c9f0a82162c5d881eb02c2009c062888715223ddc2b58cd5039e355c6a28c710aea39843bb8c1f02423bac349894d054a2234153402980521ce2062cb23004e03145908bdd0882138c4438c831522073457e810590da38fc62a8b5d1746235c37340c786f60e545b240c580ce11042db8b1f16462ca402e837b1082148459081610336138c0e2860909b2051c0158a0f09ea027e20b811a80df15ec0b0829713ea2bcc19c8e130e9207fc130806f16ae079c0ef406f82c2078c12f406780ce009c4438df080cf014459180270f422c840cd816108822f74425888715760b1c4fa80091c26027c52789ab00ce23ec6508aee80cf18444b8403199aa2c7c65f84b31b2203446da8a5700ce0e44014c8c718e5009e5918b27004e00a4018856b087603143438b2102c213c434c84a90956))) (q (q (ReplayFast.packedGroup 6 0xfdc6e8838b072e35141a18ed51d5a069445287770ee2340a027cb1f112a39647378d91026632fc25980d10cfa07ac6ab86e902f62f0438e87650a82337c1ad8cd3000a178c7a78da502320314756858b1ba2247c05283311cc2042c3218d451daa350c400403794e6144c01b8b21004a01b458f8b2301fa145c1bd856f10521a1c02c8055062a1634027823700ca33ba027ce59197e12cc6c8871d01a22c8401281330cfa1d94002806d163e2c8c0f580c91aae1ba40bd854118b239bc5e080fd10521a1c02c8dd1123e2294730804d10661c1c63a8b5d00aa3b0466f8eeb1eee213c1bd856f06b6178c7a78da502320314756874b0662013c2318e0110d100de1238da5018a00dc212875b1ba2247c4528063022500de72c8e6f197e12cc6c880d10cfa1ba40bd8bc10e3a1d942a08cdf1dd62c7c4148687000a178c7a78bc5069204dc6e8886f123e02947228e61114a0d2c36d88e1006e3b2475b8d450271044e6c88cdf1cde396448f80a50662398475a86431d92192c01b817f1da9042e6d28b1f000a178c72c889502323ab475a8d45184204e409840fd800a21cc064cb21039a2c8a031c0931d5900ae4f18a911a690096760800500da04a45918b21004a2ca40158c591cde39646c88cbf1a8a0ebc6cc81eb1ba2355c399891f1cc239dc75584b301a236d464f87771eee030469b8eeb0d221c7428285410b1626d441486870bc63d3c47080370ad605847648eb5192603f446288af0ef636942f38be116e2203c2fb8b06805703043348afd060e140c48b80c90de62d7464d402580da213c28b837b1646015c094800514fa2c840a3830b1c76144c12380250c72024c65f84b31b221c7472c8b211646374428280d1000a01b4089813b1aae1f946da8c9f0a823ab42c58129028e38ec2898ec118b239bc5e08d9900ae145c1238da51b5e0cc4321830306123ddc775884f06f615bc0f586870bc63d3c6a28733123e1dec73080a51d6a1124231802b01f233bc76481ed00c6192c1cf817f006d024e61885f70231009606b810b004a024c058417f90021b6c463874a828f01b4089837b0836163406b80d910d104ee20d83070275044e036851715fe001459189e3133222444d481290d0e29f433489c9056621cc18389171c8a25ac64d81830bee17d408982550c4d04a665f84b31b221c7472c8b211646374428281eb19aa01b400280d102fe3ddc62c8e6f1aae1f946cc8db5193e15044398eeb032a0014590806d164605fc4398eeb1cb231647378dd1197e12cc6c880d11aae1f946da8c9f17821c7428285411b323ddc02b81eb0a2e3b040c28e3b0a26091c6d28daf005222940a38e6f000a178c7a78e59197e1a446a2804b12861c4c75b8128828f32fc2598d910e3a39645908b231ba21414068800502fe355c3f28db5193e150462c8e6f178207ac6cc805700da145c0c28e3b0a26091c6d28daf0052229473083091d82213c1bd856f10e63bac7bb8cd50bc63d3c75687770c8621a4231814700c60e7c4008d450ae906565948eab0d22162c6a28733123e1ddc0d287731d6a1aba0c2c06d06f600140bf88730836163406b80d919dd05fe59081cd164504ee4278e870b1901b6028806d02762c7a083cb1f06b6334c7378e59197e069409c8eb50f0e1d5c3258cbd1bae02341f0883880db072400280510f4206545908b231576065c775836b1d5a396465f84b31b221c740688d570fca36d43b28dd1193e15042c58ec118b239bc5e081eb1b3235143998cdf0662190c48f8f7716523d3c0138b23038205fc02b837b0ade058408387e3030a33e40368011088e0d3c3d989571982091a0d2ce591cc239dc6c88cbf11e1009e66a8e6f1cb2398473b8cbf1b4a095c4a18eb50f0e1d5c3258cbd1bae0f846598027114d065e16589a911223944497868b151e268c4df8528832b2c840e68b2283230a54211418994862fda0a8c1511645050e0a18b2283032ca448e833c82a3140c02b842f053a0b920a3c0d703b100a666a8b1f1b2232fc471872300522e5a0a1c1e7009a076a09bc18f032213342f54135860e0d3c26e834082672c7c1ad8cd3197e36641c881b882631e1c01b41299d92308401b411390b20944464404f8c862002023c6510c4500de592877307c21dfc3a940278f121c6404640059646001459084ef03f604c434380270f46081c4418a21006e363c72a40279646009c0028047009e04c2082c79d0f3d013e4148687139e19a40278a010e12211408285b7025227ec21d811282532c84343802d0c2204ca082c9cf108a041433489cf14021c2441486870ad6154c6d689fb0882044a082c3890fcd013e59081fb02c215ac17f81050b6e2e84016804f087624442298135142104160948104826b32341494131800a2c845918b1f024204c2099c1610ad62ab44ee8c6082632c8c0028b1f164207ec27781610ad613c417f8131174216cc099843b08a612b434c82930db2021c23587bb007601243e1827f113225941b841339646001458f8027026216dc027ca9116420bfc027893b026627ec397860f14d104ce57e8a9110da2c840b0856b18c20b1c160891b1c7a1a3c01686110d46354a027c4ef1652013c1628ce2826300140238b2116462c7c0948b23000a011c0138b21163e0412094c11f1b5904160b08a9110da0bfc2b58afd020a) (ReplayFast.packedGroup 6 0x135c68c888f10d600dc4848a3103de351453f871b0b750326012881715dd02c6012878b102e03344f188070bba286a037cec91d5a1a6c65f84b31b4a002c72c85050a2a232c64f85410b16355c7bb85f319122aac3bb864300c62c941f080271daa3b5c5828719131a2f243a289a7188e1dfc0238750804f2c3465987830c1a0e342bc86450bc63dba012c025000a009c59385b718b1009e59180b1163e015c59080271652001401289e30b6e01bc064800514fa03040148b1f083624ec7388afd160e32643a18b630a26032c04d40c9804a00144f18a7d0b6e29aa04dca15146501be2298b1f14fa21744da809b002e1b6428580290836015c064830b111e12446c38b0700dd032653e8a6a8163009c594800514fa00942db89e30052030464d409b8e9e3562014c89514d5009e01285b7004e2c9c62c8004804f00144f180250b6e15bc0028a7d1642316459180270f0a00a458f841b052e015c535830b14e21b140588d87069a05a414d805f022e092a023c7871b6d00a6014888f112a326a014c025000a29f42db8a6a804f396400280250b6e011c62c8e6f1ba232fc2598d9101a22c8c6ab87e51b6a327c5e0871d0a0a15046cc8b2103d63d3c7bb8da51b5e00a43d0805106d6351455d8ead0e66065c2c583310e463bac01b81c9163e3b0401340299b2200940028a7d0b6e011c5918cbf0966355c3f28d991b4a36bc57e8e5918b239bc6e880d11b6a327c5e0871d0a0a150459081eb1e9e3ddc0148d91004a00142db8047164632fc2598d570fca36646d28daf1cb231647378dd101a236d464f8bc10e3a14142a08b2103d6178c7a78f7710e6013c7758ead1a8a162c1988733006e1dec0528eb500c62c941f0877f0c1a0e342bc86451ede32cc04d86870cd220a457e888f112a2c1c114883d105a2f8413b8e1f161a3b04764409b800a00942db8a7d14d500a658f80290836015c452809b1122223c44a8eeb160e1b1455a80cb015235145188713006e023c756893b142a135a04dc00514fa29aa049c5ef1c9637ca047cb1f1d82009a023cb23000a00942db808f008e2c8458f80570836142c22980170db2024c185888f112a361c2488b0700dd024e01285b7000a29f4535408f94fa18aa037cab5053e01d439f85250669011e01285b7000a29f40238a6a80c733d43254047911e225464d40379d82190a012c04700c62c9c5948005004a1e9453e885d136a143401b8be30b0e15640c084f90d561afc4034063804a00dc2c380051642011c2ac81650302026c58f868700c6223c44a84f911d6241a031cb1f0d0e2ca40c0864914fa30c42fb86bf00de3442023c025063a00de0028025008e00dc0318b1f008e2ca40278004806f2c9c5948a7d10ba2f8c44389b512761e9414c872912a22dd401b8389123a22ea031c005164200940238063164636b41c28453165229f40368c311b5a17ec1c3843111e62884449406d965224ec36c8057083626d442e830b11222ed45d28bcb0e5206644498b750bf6265c679406396521e846364047808e00945d4800514fa39cc00280251752011c6018b21000a00940238063163e223c44a8c9a80c72ea4591845306f6005c36c84731805011e0128ba90f420dec0028a7d16420b8457f8047164e221c0318b21004a011c591819b09fa114c5d48005164e14741bd82e10afe160c57f81c50f4215bc53e806d061e1eb436c808f03b238545b6866d1bb207a4172859f0e9204343e78b990fd61fbc4de82ce80db2c8401289291645018e58f809d0d0e19a44e780ed105208a445b86dd0d720b3a023c44b06f60b842bf8583038a2ea42b784fb060e2c8c229819b008e018c28e8b65026a37fc0c8406396460c1c20d8df7002e174424f8ce1025e0542023cb230336169457f87a1163e2a342e68e4d105208a449e85c9026a050c0f282730d5208945b685eb02b602543404037965225f40234025804a00141ba8b2680572c9c54889e3185d00966e88b21164600940e68f76804b39640028025163e1a1c414802b1cde36445908133197e12cc068867d006e2ca46a283c1164607ac0bd8bc11d560d6c66982270662013c32e86910e3a1d942a0858b00da34dc76087711dd61abc75a8d570349013e0278895023100de01b8b2100da0c2428b837b0ade018c11b8b6d011e33ba031c005004a2c7c01b830b009e37441bd806d006e0c2472c8cbf0966364438e80d116420094099867d0eca001458f8b2303d6355c374817b0a820c1c62c8e6f1782247c4528f4f0bc63b047bb88731dd60d6c6d280c510d2213c23186871d5a135408989bd01f1013e53e8092806f03f47758005019231647378f77164201b40128b1f164607ac28b8aff06f6396465f84b31b221c7406881330cfa1d94343835b13c629f42f18f4f1aae1ba40bd854117823b0401b8ec11cb200140648c591cde36445908025026632fc25980d10cfa01b458f8b2303d6278c6ab86e902f62f0438e87650a8203f47758f770a2e0dec2b788290d0e0d6c669804f112a223c5838e59000a032462c8e6f1b222c840128133197e12cc068867d00da2c7c59181eb1aae1ba40bd8bc10e3a1d942a080fd1dd63ddc28b88290d0e334c7a78059009a20cc3838dd115b2202c48f82891cc222946a28e77034a16e4085823717c1013e0278247046e144c5b68977084a)) (q (ReplayFast.packedGroup 6 0x360424889bd04fa2e5c4528b211a8a07ac51087330ef6204c0228893014a228c14d85fb055a02540838ead01fa2fd40ee83ab036206bc6bd4139800e1e8c58f868710522012083ca7d1276217446988c90e5217ba07ec777006e3ad407e40c59cb22c8c65f84b31aae1f940038d9101a236d472f8e6f178207fc6d28d991b5e374458f835b018a14bc73080a5069600ac6a28b2103d62c9c38e85050a82229401b8eeb1eee3b04083408d800e080c1038135164e23cc591808d002e2602046c007026a2c9c72c8b23197e12cc6ab87e51b2203446da8e5f1cde2f040158f770e3a3744282854103fe36946cc8daf1dd6001458f8cd306b6031429780a51642351473088a5069607ac09c8eb7011a001c0ff8b1f105204d4593802b000a1e8c0018c0114560d1a046c08d009e3ab2046c063006e2c941f080470bc61a5c30683a90af219147b786651e8a3b040464135800a00ac62c413391e6235409a8a7d163e04cc4148669139e158c72a8afb15da310440d86b709e6166a015c13b0056001209dcb23039a2c8209bc6d90b8504d64c082bd08a104ce4438a7d163e02744148669139e395411484f312a104be4c18a34811b1d5c04641018f7a1e32033c067163d03a65938a91136621b421340259d5639bc72c8e610eee0c5a003c007004a205c39d40b19a5224ec3c84007820216dc7bb8dd1174202c4593867b1cda009472c8cbf09662c8c6ab87e50a2a18d4282876b022e04c477580e9031e064c1578b2103d604bc5948ead0b16001c2c889151e9e15f44368c591522104c79d8b1f19aa35143998c890cfa327c4d0803707ca1dfc306838d0af219147b78be9164a018c75a84330b762c0c360817c800f03a40128b23022e02c459387db026604bc5948025016204040748569164e2c8c3c585b71642045c443843b0e4a2bfc003886d039e164c54880ff091a01843338823098a0a64163896102a504ce39e8afd0f9a33f460940078fb61e2c443881714fa1ca40998a17140e2b5456d8573108629cc47d8a97166a0a346e7881f0432286c2d3800682671ca43968a7d0f16221c40b87c510be191c5fc861905322a5c4298573143223ec11e881f14a904be59180e9004a045c08d40e9804a02c459381010b6e2c8c08b81311dd639b433d8dd11cb232fc2598d570fca145431a85050ed6221c7bb8ba1025e03a401281010b6e2c8c08b80b1026503a65948ead122a162c2be886d18b22a4420986f919aa23fc47c8b211a8a18dc3fc81eb01d216ec186867d0866344c760879882672c9c443857d039e2a440608d110df22ebc50d82f9089d04be01280b1164e04042db8b23022e04c47758e6d0cf6374472c8cbf0966355c3f285150c6a14143b588871eee369411c812f19b6327c7568cd50b16268401b857d18b22a4437c8f3b11fe23e41f28b211a8a1b6c31b81eb0b761d142198d3d1d6a1e1c02380631a66165a098c99d0ee904be0588b2702022c8c01285b7022e04a644381cf1ce1045e40b868f16ba0184404410181622c9c4438025164615f4058811700ba04a40128b230162040408b4129964e21b45948d29136a195440b8a910e4e030437c84c5085234445d78a1b0ba6094c45a895b0e01046e3938e7082032c9c2be805d165226d432a8441102e2a4437c844f15fa38cc5ba8101116a1b2208bcec101622c9c4438f77004a19ec7368e59197e12cc5918d570fca145431a886d1522073c62c8b211a8a07ac3998c890cfa1d943b581170afa30245ae889d0df2131466a8eeb11fe23e43fc811b102e19544da8d110852368425c88b5117a256c5398d230e01046e5948ead17620dec2c589fb12ea08ac31b85950db60c3415687711ba2344c08d411788762ec45948d291ce1043644381f081632c84012810d0162045c0e68b22822f205c0608d29175e2f3c08b868d100d045e4ea8113963e330c59182eb0aa1043608684410b6e0c1c3378b22821b009440b8aef0d2a2c840128b2319b62c7c02b841b016224ec3c58d29102e2bf40608e711986135c18085130dda1efc3ec410b99b61e2c5908b1f1646015c05440b181620c1c59485b7004a042c3cb8c22821702c402e8b288213221c54a40fd91c23b2459283e1004d02c601280b10f2e205c02888068193205c0288aee81632c8459180b1004a0322054ca7d102e201c406868f0d1a272c30c8bb50d8a1cac05440c981921e2c594837b102e106c02b821f13aa154412785490d85032666d8b1e81632c8c59080250f1602c41218eea81633ab4012869b197e12cc6d2800b1cb202c466d8b1f1ba214146ab87e50a2a232c64f85410b16032466a81eb1e763ddc07e8025163e221c02b841b02c21e2c594856f102e2ea4229850b087610f42d985ad0db21c9457f8857101a33642df80a90dda1d1c3e68479124618bc30e40fd9e9e35142f98c89155639843bb803707ca3b0407cce59197e1ab475a8c1f04da1d12064c02519b62c7c3c580c904863baa064ce6f01620094064869501f2009410f878b165215bc40b843b0e4a142c02b841b10ae33642df873f02d6127c41d810881f33b04346868f0b521a5402b878b0836102457e8ead0d3632fc2598da5001639646e885051aae1f9428a88cb193e15042c58bc1043e33540f588171eee215c40686c30b7e20ac37685130fb202a43ee87bf16d2) (ReplayFast.packedGroup 6 0x1c001830906060a9a001c0070006009c40b8d29004a24ec66d85b70216011434a8b1f08361b8c59180570a5614fc2a187a31bd60304738812909ae330c3a18301092a215c66c8d7d02c6144c54786ed0b7e04f4034834d1b0e1f7c02f83bd015e00c41bb8372808b1e8c4034025800e07fc003802506060c241534025808a1a4c7758dd11cb2369465f84b3004e1a6c0058505000e2c8c6ab87e50fa615040e68f77000624ec05886911a52235475586151d82162c01280450d263bac01388d50c2a3cec00186911ba239646d28cbf09661a6c0058505000e2c8c6ab87e50fa61504755858b1d821dc41f28b41070a0e1c51081cd1eee087c58f805703d633540588d291026046c33f8d4518e21d1442d40259ce216a46808c7100490116013821f163e2c8c02b8003127634a440b80070f46202c14f80450b7a0aac6884045800e009c0018d29102e1e8c40580450f46090a022ceeb197e12cc34d8b231aae1f943e98c711cb239842a58dd11b4a002c28285410f7220ac14f8d450caa26d40e98c1b039a3ddc0f5821f19aa2c7c49d80b10dc6011459181cd00ae106c49d85a9093a2d9c0778a810425011673885a90bca03346808e6f1cee095c76089868007001c0ff8b21008a009c5918003000e087c58f841b00ae14ac29f8b2906f6045c40b87a300960264406877d100e215c6be80a90dda16fc34685bd00d22884000843d057a0a6441182d513f21d0c3938afd025e1f3c3ee89cc80972c8c0f58ead197e12cc6ab87e50a2a18d472c8003000e374428288cb193e15042c58045004e14ac29f8547043e335458f804f1dd636947bb8b2900da012c7a78ec100d62c8c0138003000e011410f8b1f0a8e33540278eeb1ba232fc2598d570fca3ab472c8c591a8a31c47378e611cee01bc12b8eb480d73cec6a28c711cc21ddc01b806a80972c7c20d8b2300ae142c31e8e43093a37e42de8b6718b222e402585be80db001c01388170f46215a035c3e501f1000e0018b20809710f436c80991c85000e01388171652001c3d180030416082447988d5100d000e035804b008a009c591800300da001c79d8f4f1d5a32fc2598d570fca145431a8e591ba214144658e5f0a82162c10f8cd51b4a07ac0278eeb1eee35146388e610eee00dc1f28ec101f101b606480268007012c0228c591cde001c0138b2300063d3c10f8cd500d637440f5804f1dd632fc2598d570fca3ab472c8d4518e2398473b82571d823ad4037404b800e009c10f806b1652013c036843d009625e446a8309054d012e21e8b2300ae0dec14f804b01320ee2036c027043e01ac594804f000e01b414f897911aa0c2418182a680db2c8c28580570f461cfc04485bd1302005409980168007000c601406b804e2c7c10f404f804e001c3d1824280972c8c58f8057053e19d42ce8994808b2c840e68b22805f247c0f58b20805707ac34f40279646009c4d48005000e1e8c53e88911642012c0138b211122001453e8b231352001c3d18b830406081c0158005004e1a4c0fa8931008a16dc0038b211646081c101886080572c9c479850b0c262c7c00b841b00ae0a9c36c8a21121a361c248802f0b86374c2fd868300d6149c4808295058e00ac5d083cb00f900ae10180170db22c9c285844d040e23cc5c1802b06f6027c58b8403012a2ccc1d9839e8097278c0ff8203040e184c1ba8afd163e2c9c20d805711e626641a689171c8a024c33087d9042e2f42022c89114fa26a465a851f139500ae1018207164e23cc53e8b2900ae005c510806d026e0a9a013c00703fe369465f84b31b221c7472c8dd10a0a3bac06880050f462c8c6ab87e51b3236d46d78e5f0a8200ac7bb80451e9e31645938e6f1782009c5918007000a00ac0228c590406081c59388f313c62bf453e87a3011a00a4025893b018239c464c84d70e86144c48b80c480970014015804518b22c9c65f84b31b221c7472c8dd10a0a2c8c6ab87e5000e03446da8e5f0a8239bc5e087a303fe031c63888a51cc236946cc8daf164207ac6a287330ef602941a580370a8e2bf42f18f4f1eee3bac7568eb5011e018c34388290ac6395436f8229164a206c1f0877f0c1a0e342bc86451ede32cc023804b1d060c9c742404b988e1d2c50e8e1f1d8203f2013cb291d561a44027858b06622c846a2877303d6012c4a18eb50f0e308459283e113a6009a063c00704060014015804518b22c9c10388f3011a2604000841b1646015c4f181ff15fa29f43d18029020e3ab449d80c71ce2135c48484cb0e86032c0624107800e00140ff8b2300560114101820718b22c9c47988d5197e12cc6c8871d1cb237442828d570fca03446da8e5f0a8239bc5e08c71114a39846d28d991b5e35143998b2103d61dec052834b006e3d3c7bb8eeb0f46023c4148804818b2854518408d800e0014015804518b207fc7a78b1f009e3ab406240459646001c1038203000a04d459388f30a16023459489b502722d2c00b841b00ae0b4415386d909222c845108813008a224c14d85fb055a041a09cc007011a2ca40ff8005009e2c7a046ce59164632fc2598d570fca001c6c880d11b6a397c09a8e6f17822c9c2858203040e23cc0158f770e3a3744282854103fe36946cc8daf17063bac002837b011a151c2d985ad02722d2c00b841b00ae0b4476082a70db2)))) (q (q (q (ReplayFast.packedGroup 6 0xb40638eea805b185c03180c9164a0f8404f8b0d005a228a089c9db1cd203d2080cb1f039103a60748007163e19a457e8005006221b44e7810101da0dec001840112d6171c4a3410197022c7a074cb1f165204047608b811cde02bc0018b21165203a41af8b1f0d223aac65f835b19a6001c6c88d45044e12cc06887ab1b6a1c74775834319220e4c1e78589024e0d944708b2507c2027c5868ec918f231f46e880a8821729f401480c119350406594800700160012074cb1f17022c9a066ccbf1a8a001c6698b1f06b60d0c5908c7d0151032e178829a80c7238403186910195031653e8a70816f2c94062406b997e35141e04045813e1fc47a7400980d603a2003c0090d2602dc3c9879516722424003856906f60112003c0b700121e4c3ca8b3912121a4c0038b28816f090c004c009000602dc343868f0d1a1a5458f898b164e2a4466140b7801215a4591837b022e01144b68e2480770d7401d8cc680eb29f42084045902e001c0224009902e00243478aee806f004c06b895c80132c8406686951652000c00482f5043e2c7c20d840b1646015c17f803709de24ec2d48afd0f16195440b810b16c6058c40688570dda01d405b80570836000c17a8d010e5e142c18d849d0946129c6bb40b7854202dc5f781130f1a1f743de8623058e2e9c2658caf122e04ba05bcb1f00ae01d40b18b290006102c05b82bb12f60ccc08040b789de2e9c5bb834d0e7e02dc207410b965239c2004cb271522000c591821f163e0bfc01b8b29127616a43c58731102e042c534860f00123402085cb27070e0e1421887b7144212dc5be40cd902e2bba01bc21f163e2ca449d8655000603340858b2108520a64185860f006e000459389af1372106c02b840b0d2a035c36c897914420a7c40f882b059a14ca089c187022500de06680370531042e06682dd053103161f0809e802b128400a409f818a027a084c45f0569027e79d809e820f1194238855280df1a4403740ff9282238459280f917d22c3437a8ec9011a31e41d488af0af218c4049409f8d4e1bd4046809f071903f673681f681f33cec07c40e98eae03a207cc6a70dea02341d4809f8af2024c04f850f1e9e24ca074c789127e024a065cead18f1031e53e80c681933b0404440b1963e2ea43d18612811f023c68c88e1164a0f8463e8c791d922c346598783011a02c41d4409d87ca2c9404e40c7912229aa054cb231aae02a2062ccb30f0602341c680b18af2178c04940af927618040c1818b1d1d02a60f58c06813b2fa432b809d01261ed200ac011002a18b2052c62504d217e204fcf7110f502767b785e881273dbc43d408f9cc6152a046cf770c1902262d78642810f162c321407d9a921dc2037c5af0ee501b6144880680d70c7c47a40698aea351a022c141000500b60168b20805f01140174061957a067a02fcb0709ad013e6b480048097027458f40498a121132023c959164501163d585fe806f2ca456f8bba804f2c9c591805708360bd4248801708a60c946c0402588360bd40a28b650a16015c4f482d306a9002e48e89eb159a2a62004cb2116460bfc229812103f610ec2b581610e4a1b641498699010e120c24586070092215c39f4007800626d41894003800e07fc0018b27110e009c0048615165224ec69480070f46009457e8a911ce203042d48e3f0e5e1d0c26b8a7312ce058c540800a804b009c0048b291642185449d8003164e34a400387a30882138c57e8a911ce203042d48e3f0e86135c4b38163001712c423d812b08f900260018b27004e001c3d18025110e2c8c08b800910da2bf4548884701fe1c9c03080688013000c593867b1cda009c004800702921dac72c8cbf09661a6c5918d570fca1f4c5e08d49004a045c0988eeb043e33542a388871eee36940058061008a3cec59081eb10da2a4409484271d5a23e46a28c71134218dc219803700be3ad41f28d3d00c6011c390404580062c9c0128c588017009c00388170f462032004cb21004e2c8c0038003164e009444387a3008a01845ae800910da2bf454880ff0e4e01a2004c025004e2c8c00380031eee32fc259869b1aae1f943e98e591b4a002c28a88cb0eca15040258009008a01845ae882919aa3cec0f58b270cf639b45e08d49110e013c7758afd15221be447f88f90c5e113c36d86370cc21ce43c688351ce239842198ead06963ad401b806307ca2c943af8b0d1d823b22034c6f9098a199c4b082990b5222cc0a9404f800608ea022cb23164e221c3d180e90af900265918003164e009c0038025110e1e8c4448009009e01a440f806116ba01140e78a9113ea136c37c88fb0cb501a601380070f46164a027c025004e2c8c0018b27110e205c027806102122a4402882010df1017e6e88744809f009c40b80070f460144405404b80062c9c0128c58808b2c9c44388fd150e1be2012c5b716422c8c022804b004e15f40018b27000e2a4444382d70df22c7c3d189b3053e18bc591857d15fa2d7402784e308822bf443688170f460ab433087cd0f1a1d24012815d025e27dc50d8806809f113c1158cfd01fd012e013857d0c9e000c593886d06f6009c0038a91098a10941078841178a093450981b4808b2c8c59089291082001a018c73d15fa290c54889e312cd00ae5918d570055009659181e714bd000e590800703fe) (ReplayFast.packedGroup 6 0x15422580030de2068c29080151b09016e2db800680ab2c8c02f868f0d1a0154593886d0afa16a4548805b084a1c443078d0080b7001c220805b000601940318b2900be1a5417e8055164e370c1f88b9f070a0e1c26182c70656246c6d58ab680cb017c3438b1e80c7017c34a805b000e000c2db833680bf2c8c001800700be1bfc590405f96420154593800700060bf42db8a91088215f402f8b2910da066c26182c712362bf471e88a1107d017e003800300b6383c58f821e80b72c8c02a823b0af9015600385b700062c8c2208ddc809303945914047824e2ff468c404596f606ca021c5b7050500ee63e80378212313c63c402f9e7616241b2802e806304b4599402f87ca3cec09380fe805b3aac3bb802d010e0272016ceab0eee25047558b2911c218fc3c785e08057138c0b081c31205009e3488c20804b171c230401b800e016c0014009800e000c590819b170e34b40db4007800e0014001800913c62512004c009000e21cc0024009800e009400289e3000600ec013837b0012010c20d8d1501b2035c20385b31642056c591805700c6006c16284ef0f6e30641c784bb00560a541ac8351069a21bc2ae402b804e000c1bd803b0012010c59080251646015c02386d90572001c0318afd02b6035c06c800513c613bc3db838f05aa04ba00dc00718b20012004ccbf000600ec58f8dd106b635140038cd3004a1a1c6ab8ec10966364406887ab1b6a327c63b806b005a00bc7378d2f06be033430b826b0b1202240158eeb143a006c00289e30bc629f401480311d5a002476b8ad90eb625546e48c9a8063001c00289e314fa03040148c9a805f2c7c4148007000a278c548803080571a1c0204027965224ec57e802f1646001c00289e3164200ac5d08045004e29f4060802900ea383402f8743122e026a015cec1000e2c8c00180251ba232fc2598d9101a235141d78db5193e09ac0178b2105fe2ca4348800506d600ec20d8eab06be3bac50e8c77009200dc7a780551cde39fc1b28d570e6600b4047874b1a0e36940154055800e24ec00289e31a0209345068a6e806329a40828ab4805f009401d8b29163e3b043488b23000e00141b580551cde32fc2598d9101a20d6c66987ab1b6a3aac001835f143a31dc2f18d450782089c6e8802f0e2a09ac2c48d5706ca00c202acb1f17010126001811f16ca0ff4229816b009213c417f815b003e008c3dd83ed006e1b643e485210afe123424d84a10a460ac4137832906320afa01dcb27000e3164002402d92de0152012c025000e21cc0024025805a000c59080250076106c591806500d200b40018025000e2c84591803b00c6262c06b80d915fa00144f1816109de1edc1c78a7d0052031473885130e8601ea034c37b080219dc22d8947020603d2032c007021a0012031c37b0802114c4c4403b800e00140868b26804b32fc0038d911a8a0ebc0168b2100762c8c594893b03d601947608eab15fa00144f180451aae1ccc4b78063004a2e840138a7d018200a40628e7100be144c3a18a1500f500963488cbf0966001c6c880d1075e36d46e88c9f008a39bc1358e7f06ca3bac0f5800305fe106c1af800513c600dc0128f4f011e341c6d2806919aa29f4014811880f7245c5184027804e000a012c11f08a60092022c93b000e00143d2804480ab099402a40659652001c0028b270f4a24ec022ca9115fa278c5388a691142183c022805e80c737444af805587fe14ba01dc02d000600ec5948401000e00144f18af506f62d94591856f164213c42d9854706c2015402b841b1bca018c003810d0009018e4ed834d06a6144c437811317121d0c03184db14fa00a2031ca99141229c202ac007000a043459340458e86072a01dc007000a24745668d60806312cc6c880d10f5636d464f8eeb0012301c63e402d8006018c0168f4f008a2ca42b78b1f00761a24018837b020202c41ec8829164601fc4ed4045963e02bc01dc06316422c7c3348afd005a3d3c0038003006200ec0318b1f0cd22bf40168f4f000e00144f188290d0e1b7c49d89c3008a10941e283150cbe1d6c5b08709104e21944358a2905de1ca414c81c714e61a2c53d87fd15a6172a022cb2100c600c40038d91197e2c7c1ad8cd31a8a089c1e084b301a21eac6da8b2303d61c5438e83cf1cfe00b47a7809f0d223b047378eeb00060d7c3348afd000a278c2f189db13e637441a18d2f00fa355c0548c7d00123aac0228a2b018900ee594856f06f620a43438b230a16015421283c5074e1c3401d811d008a02545168a9f076e25aa02ac02d1e9e142c0018b2908020dec17980070ade00c42788b1f0cd22bf44ed8085168e011404a836100f607cc03285b30e920a9c1d58a2100aa076a022c0950ade25cc3c28b6d04f61f32004c12711c22c941f08c791d922c3434b808d008a0e346d280090af1027e003800b000900c658f866915fa001c00289e3152200c443689cf12d620a434386df1c4e28045d689c311ca1c244c2877880c72c7c59389cf10da001c00280310cd22bf40018b810fce25ac594837f080203b42e38946805b32fc58f835b19a6001c6c88d45044e0f0459084b301a21eac6da800513c61c7400180e9164e39bc1af81010d0e2c8c0f58715079e39fc6e88343019a34bc760802d000e2c7c00289e3021500b67568c791d92)) (q (ReplayFast.packedGroup 6 0x1932001c06d00162c8c028803d02c215ac00382850f422bdc5938b1f0836033c02b80710c9a0a7c376833500060aac1018157047e11fc5948bb500a6013c4844003807a002c003805f164e000c59188c10f6e15ac47982930862314415b8bd30a8e038a036c00b1646014400387a1164e01340368b1f0836033c0928115066901b63d0882910090156460828503fe15ac03c805f0fc60c8c3db8084807b002459140159d821a44637400380a2002c04587a3002a001c036803d0406153c2a6889100aa2ca404b856b080a020c00682a7154a023c00380970006200c59389231529023e21580fb00662c8201ec08b03fe00f2045c0150016001c02a8b290b462c82041cb290016001c58882bd073901fe590803914d901ee02f84530525015600589f5000e2c845918055007206845364055802a002c5908161000e2c8c48e805118a610944488d37163e033c2b580550a9a153c2a3807b00fe2a044918a6d1816044401982a701c20fe407880e70186206458a407f8016242202ac015164205840058007164622443b6856b120e2ab42f68909009f2c8402f856b150229b401987b719c6248c0278a9280a72b344f58936807b1e8457b892f0105002e028800b163e20a43d088048017002c59181cd1641003603f83a080172c8459180090036002c01e80cf16b621042d1400b95ee2ca448e808f00162ca448e8b27011e1f9c00d800d08822b740678b230b6e1094590850100a62c8c0048b21050a10c41b5804880a7022c2108053061e210402a8b2710ba27945488c2a80ab015404a8dc080172c840058b2710da2f74548888703f10256004856b0cb205646c4408f8b6e2c8c00d8b21006b002460a805f10c1003600d803d019e2c8c2db8035001a1d5430182a90a9e2e7c3788b27152227d419d8749187d00f601e8b2081072c7c34e8082811710944e28678809315ac22082f116420674015401181a603aa007c00f00220c443b4402b800a2c84142802a802b012400a400d8036003400980d30551022601e8b2081072c7c114821480c315ac4c740458f0e0f7a01ec03d1645010e2728566807b006c0048285033600f40b084e30ad611040e681bf010e2c9c4e28043008a10c40a680ca808b022401e81cd164e2714021844100120584271856b08ee0b1c00d805f0b6e1fcc430808b157a3404030404380360c4428083050ff500f600d803d133e010c01e891900362ca46938953164d010e71086bd15dd00f6349803d00362c7c71089c910522e4435e85cf101500f600d8501019e1a4c142819b00860f0c218837b02aa29f44488b29007a137c0918e5d0f7606f2021c69300360acc067808315fa023c42e84df164e37dc72e83070836015c021886f14fa14e404a815b134a006c42e828503360abc0f181bd008a00f4464899b105e17ba04ac42b127607540358299160e0cd458a8743086d023e00d8b291a4e07d4593408b8b6e006c22081cd164e137c594837b00ce3822044c51d039a2c9a041c1ff011215ac041408986ea006c0448b270a062c7c3b780cf1cba015c14b80a703c1022600d80090d3a058435d8bc71651020e00d8009050a02240b084e310ea01e202dc009050a16dc0418b310c06016a041c08b070e034c04182210466155a00dc5b7003502262208054810f138c0b08175120501ee5668af700f501f659081e900f9021614988f3056d01fe087839c80fb1374375403d807e00f41cd407b8f42264203ac56b19de041c684406b95fa119c07b406588820c1c337404191220e6a011ca231cca364466a8d1d12de33ec3bd881d1b49000e59180090006008c28989f50d85008e0048003000e025c590828502b6008c0208b1f00ae376439f4023801202d42bd821a8013039400a400380ca1e84011801f0006010458f8057012e15bc028806a8007000c412857b0b6e2c8400484e7040e356c44f406b8f42292c03680a080cb010458f841b00ca1a5403583070b6e1632035c00701ca025c20280650d2a057c1bd88810eda328a032c7a100d6010403a806d0616001c0728097163e015c0af857b0176086c05a80650e8216f2032c00701ca057c05d8065013207746dc851309d501d60358007080a010458f80cf08360ba2035c041163e015c281830700d601047078b1e80d7000c6f4837d06f2359452580aa80831a1c020406581720192034c5fd06c609f2033cb29057a1c3a032c0bf0435011601f8b21050a01145a940639642138c3fb405f8ad61d3202ec0bd0bb5001600a800480ab2f74088884a8063052c0b380308037001c00d800316461bfc590401b80362c8a025c0070882341200dc015000a0154025805d0036002a02ec00700060bf45938e5d083637746fd85d11642115422b82ff054e1b6414984311a4232343dd83208037015449d8afd002a00144f1800700060bf44368a910f4a304c2648749054a2c840cd81ad0862110400d8d8480b705bc218404b800e000c0258b2708823772025c055163e273c3438015000a2bf449d80671c4e012c30588310312218c46c871e80ab001c00182fd165210041bd805500b60174001800716521474707405d964e2c5c06c80d70c062e1c590405b80aa2c7c0e44055965215bc1bd80030802001c27082c50882017422d84a5128e0844106848101461f5429d40159646017c028800700b6) (ReplayFast.packedGroup 5 0x27a415b846f08da01fc4f18c590052005c5838b1f00320a6c0b584a7112e002a001c003001900660048161050a007c048821b04f6013a001c009000a2c8453e89fd00be114c14288c111e601ec21889e9000601842378a6d007e010400c40038096000c03a401988a6314433c8b1f084a19a44108972801720a4334809c800b002459080350ad6010c002828502c203040188019003e00840488a3d155a086c2b887a317e609c403b804f110e073c00580048063010c5908005018201e401a843b0ad600c40248051110e2c9c460807b002e2c7c685876080a300d4484404f80f22c9c460803d00f620b400b88ac8093030458388951211010e5908035001900c60028a81124601fc303400d801a2c82015cc4d1c3e31ea012c23f00be23b200dc007150229b2006cb23165215a41bd80070012017c2d18097050a00340b080671442277c10d82a7010200cc3dd86ee80271d8c58f400d9652025c2b7837b080a0032008c1ff1255003e00d80891642003c28089530055003e5908089163e009418783111082028c018801b00120a142db84050ade004c047800f00221cd4036805b161e03540a783f302ce0142018cb291701009659080430336006c012816d02e605dc0bc816100f900960188b1f003600942028b29170100964368b2103ca01642db801b01122c7c02480a30cf2109414283ef01a61a5406e80df0c06014c57f80631702013c3ad87a3170608a401240319642006c2db8089163e01240518679170216dc00d8b29080a025c2b781c500da00c41d04025804a0e82031c25d0521010e00d840d00850166590801b0336018a024cb1f1642006c46087fb00b23022007c5b700360dec2b7800f00e100ae00d8009050a05840cd84e3037e15ac220808700be0a2c2db8049005606ec2188e67012215c46d440a387121f9a009c01306f615bc2db820300e1015600d800900a901962db8064806b006c2db8034813b2bfc2c387d080f7002403d40118022006a021c5ab008500de01b80fc807700ec07e401b8036001a049cdb504d61ad2046c77f011a024c04e838c81432c8c00481fc813f2c8c0048d910a5902760018578809f000c027405b8006016a025c003009500be001802e805b000c016409b800602da046c0030119026600180f8812b000c25e408f800621f2045c0031a0902160018cee8107000c683407980061fc2038c003166101b600187f480a7000c29040518b1e02cc056404f8b6e2e043f38b290712213c007860280170a3c6548761162a2c7c20f841702e22cca001c00b0006221c708400380062c8201ec29f10522c7c20d80cf00ae3032001c0031052))) (q (q (ReplayFast.packedGroup 4 0x340038b211a8a0bb40f58db50126327c7608691002e2fb402b80cf083611643598e59069a3aac5e0806906ca0004003800b164500066d2806b10fe335401183311a3a23843bd874b0076005404d80011e9d005e5918887000e004c2d685b3164e225458f806b001700240ff8b21050a002a009c887164e001c5918b2111822ed41558431001a221c5938891000e1a447608dd11dd6357444a8b230012364404f8d5711562c7c669806b014a02540498f4f1646002400380191d56007444888ab002e004c642401d96460024003890900422a0453e801b1642081c019802519c50066003801d03fe006444a88ab00d62c7a00ccdd1164600241038a911cde364404f800712122a0453e801b16420bb44fe8c711e7600cc6da826b1cb2338c64f802f004a00640c7818d003e2d7c016401d8042022c2238bfb003a34e2014c007150201fa010cb230012001c484801b164200cc02f8084803b2c8c00480071642017c04188c100662c9c00d80ee80333cec00686911cfe0d941f28e6f17822c9c4a08047005e23840c78b250056026200bc0070b462c82005cbe100aa098c590801d009a01fc0f3803909d204fc039400380ba354a000c0070ad610ec4438b2716462c8401a80051642002453e805f0a16114c00188c111e62e8403d800105a6) (ReplayFast.packedGroup 3 0x397c0128eab13fa39646388537008e02843b28589054e036c0708dd1002236943d18c29058e00fc0f580051e9e351479d8d57001a002c30989a5163e33546798d1d0ef61d2c22f803700de009c1dd8013039e3a5c55c40139ba22c8c0048c29000e00446d28d911aae184c66a8d1d0ef61d2c2b5803f001a2a7414c880505be0744318808d17d2011469e803d01e6200a005cdd11b4a1e8c59180091b22355c0068eeb00162c8c0c181cf1572144c5a5806b163d002e3b08cd51a3a1dec3a5845f006e01bc0138015013500064488dd100262e842d685b31aba144c4438e6f164e3bac44a830b164600246c8809f1aae)) (q (ReplayFast.packedGroup 1 0x2c8a000c00d01820004006893a8003000448482ed013e2c8c0048d911b6a001c53e80290ad62c840b0801b00662a0402f8ce30f6e248c08882850006) (ReplayFast.packedGroup 0 0x8b230006003c593400380ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000802000088054002000000000080020084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000802000088054002000000000080020084000000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000802000088054002000000000080020084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 115, 157, 170, 172, 174, 183, 187, 205, 215, 231, 235, 250] 0x400088000802000088054002000000000080020084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
