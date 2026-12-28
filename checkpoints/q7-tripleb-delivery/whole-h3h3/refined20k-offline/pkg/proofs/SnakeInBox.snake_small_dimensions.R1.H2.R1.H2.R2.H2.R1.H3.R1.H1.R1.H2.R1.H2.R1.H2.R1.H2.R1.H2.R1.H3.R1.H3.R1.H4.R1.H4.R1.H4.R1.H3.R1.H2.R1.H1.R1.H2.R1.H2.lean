import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca1b432863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c63897)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61dc39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x17e2dc578a7)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b435865) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c470881)) (.fork (leaf 0x1622bc5588f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62744d88b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb4561234)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1101c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x19623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e639471863)) (.fork (leaf 0x1722644b889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ba36c668cb)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3346288d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746689d)) (.fork (leaf 0x16224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e636c69853)) (.fork (leaf 0x1021f43a86d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c63867)) (.fork (leaf 0x17a2844e88d) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619431823) (leaf 0xbd5732e4)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1b432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0x19224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722c454889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3384f) (leaf 0x124898))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xda1ac32863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b635c698c3)) (.fork (leaf 0x105177) (leaf 0x12b826))) (.fork (.fork (leaf 0x109145) (leaf 0x6604c)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb8569236)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b234464889)) (.fork (leaf 0xde1b43584b) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4c821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63746d89b)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722d452835) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1942a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17a2b45288d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2744d893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c436869) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be35c4f897)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3746a855)) (.fork (leaf 0x2022043f87d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x15222414809)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc157b2f4)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca19431825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d459833) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22a453889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023846f8d1)) (.fork (leaf 0x13e2644b893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec578ab)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xfa1b43582d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e634c59873)) (.fork (leaf 0x14e29451883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2cc53837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b635469893)) (.fork (leaf 0xee19c2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7)) (.fork (leaf 0x1622bc4782f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b627c4d893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xce595242))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f89d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c698cb)) (.fork (leaf 0x15a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2cc4a835) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d432835) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10613f) (leaf 0x110a1f)) (.fork (leaf 0x17a2b45582d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b22644a889) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1be36c6b8d3)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a22c448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de33c5788f)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea35469895)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17a2744681d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbf57723a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 4 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11e23445883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1be35c678c7)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14224447889) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43b839) (leaf 0xf15db256))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422744d895) (leaf 0x125643484))) (.fork (.fork (leaf 0xce19431843) (leaf 0xba56d236)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e334658c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844f821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f636c698cb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20230440841)) (.fork (leaf 0x17a2d452835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc33857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2f45682d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x13e2744d81b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xb255d2b8)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1be36c4f89b)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be3646b857)) (.fork (leaf 0x2022043e841) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e22c457831) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc357f23c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x10e1c5)) (.fork (leaf 0xca18c22825) (leaf 0x11f88e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xea1541a815)) (.fork (leaf 0x16e2d459893) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6388f)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2744c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c22844e891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15e27c4888f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc53897) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5)) (.fork (leaf 0x1622bc5388f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62744d81b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1962ac45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e2344678cd)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644a889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11620c05803)) (.fork (leaf 0x1822c4578ad) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0x11d80a)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0x120890))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b859)) (.fork (leaf 0x19226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da394668c5)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xee1cc33863)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b635c69893)) (.fork (leaf 0x10a177) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7506a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb956b236)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3184b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844f891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19a2744888d) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d44a835) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc39857) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15a2944682d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x17627c4e89b) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb155b2b4)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021c428831) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x14227c4e89b)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3544a855)) (.fork (leaf 0x2022043f861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11e88c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d436865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3946686d)) (.fork (leaf 0x13e25c4781f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646b899)) (.fork (leaf 0x13224444809) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846e8a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1b23542c855)) (.fork (leaf 0x16e2cc4b837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4e01c)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11b806)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1822844f899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2e45a835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d432855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622b44682d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12e25449883) (leaf 0x134838))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3544e895)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12222408809)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc05792f0)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de39c678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda19416825)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d439855) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6394718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a224447889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce38c53867)) (.fork (leaf 0x17a2744d81d) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbc5712e0)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e3346588b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822844e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c6589b)) (.fork (leaf 0x19a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbe15c27847)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62744d893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xb355f2bc)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3446784f)) (.fork (leaf 0xee1cc31833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1be36c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1da394568a5)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c4b857)) (.fork (leaf 0x20220438841) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b454831) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc3d802fe)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1d432863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4b81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61dc39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1de39c578a7)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc59897) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x20238460881)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x139842))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31827) (leaf 0x121892))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4e899) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b23544c859)) (.fork (leaf 0x15626c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec59893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344678cd)) (.fork (leaf 0xea1cc32835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca29451825) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224446889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b235469855)) (.fork (leaf 0x1021f43685d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbdd742e6)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x120810))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0x15226444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62d459893) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4b893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f63cc5d8b3)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x108139) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x106a0b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x6704e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8d6a236)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3184b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1822844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c698cb)) (.fork (leaf 0x15a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ea2e45a895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39867) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2b45282d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb0d5a2b2)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0x1021c436851) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6789f)) (.fork (leaf 0x16626c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1ee35c5b897)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x2022043f879) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x19222424809)) (.fork (leaf 0x1822c457831) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11e80c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18628c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xee15c1b817)) (.fork (leaf 0x1762d4598a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1722dc5a8b3)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x10f1cb)) (.fork (leaf 0xe21bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ee2dc59897) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1b635469853)) (.fork (leaf 0x1ee1dc33857) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x87)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a232462889)) (.fork (leaf 0xd219c32849) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2c45682d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1f63cc6d8d3)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2d44e895)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea35469855)) (.fork (leaf 0x1021fc3783f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x18620c21803)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbfd782ee)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce33c63847)) (.fork (leaf 0xde1a433827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0x13623445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7a0d416825)) (.fork (leaf 0x1762dc59833) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d439835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ce39471863)) (.fork (leaf 0x16e27c4b817) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e434859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a26c4681d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbbd702de)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b634c6589b)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xea1942a845)) (.fork (leaf 0x16a2944a835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e234466851)) (.fork (leaf 0xf21dc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc70881)) (.fork (leaf 0x1da2b44682d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea39452865)) (.fork (leaf 0x1762744d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10915d) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61d439863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1f636c5d89b)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b235c63857)) (.fork (leaf 0x2022043c861) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c4568a9) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10a163) (leaf 0xc357f2fc)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca19431845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a899)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846f8dd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622bc568ab)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1ac3282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e638c69873)) (.fork (leaf 0x14227448821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc59837) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x85)) (.fork (leaf 0x17e2c45782f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17627c4d893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f89d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2cc52835) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c66891)) (.fork (leaf 0x1ea1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45582d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da39471865)) (.fork (leaf 0x1722644a889) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a228448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be33c4f88f)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc56891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744a81d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11d88a)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c4c859)) (.fork (leaf 0x1922a444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc59893) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d439865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce12423843) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643274))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb9d6c236)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c48821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19a2b44888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc778df)) (.fork (leaf 0x17a2b44682d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1d439863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ba36c4e89b)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043f841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc2d7e23c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda19422825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3945686d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b859)) (.fork (leaf 0x15224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x20238440861)) (.fork (leaf 0x16e29c4b837) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635469893)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb7d68236)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d232462889)) (.fork (leaf 0xde1b435863) (leaf 0x122814))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d452895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023f4768bd)) (.fork (leaf 0x1da2c45682d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3cc728e3)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x108a0f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a625449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17e2dc4f897)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b23544a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc0d7a2f2)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10d1c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235464859)) (.fork (leaf 0x15623c45883) (leaf 0x130830))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1d439835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762b4558a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422644b889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1a233c668cb)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14224446889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744a81d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbcd722e2)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b6334658c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844e899) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13e2444788b) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xde19c27847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc558a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1762744d88b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11a804)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61dc39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2744a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ea3945a8a5)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ae34c63897)) (.fork (leaf 0x20220430841) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xc4581300)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d421dcc21f0e22197432a43af8cfa08021d6cacf0cf61b521bfc1db04d90df61cd839704050dde0d68ace86eb2a6452f8a1115650dce0048a9f143229f455c4371912e2e6c44d4363810209e4077436193462694100435f914e2284102435987ae12521abc96b12ee2b8a1a9c90506a50d564aa894d15c50d4e483820486a319ec4d28654869f2b3c36f8b830db10c761ee83f714e60c6218dc4c309150c663fe89f713810c561a5834903fd0c4e44c8ad2861f0d1c1a281fe861b3d547b242ad855a373a183c2ad1b990c161568dca85f30ab46e44233846633aa17bc23319d10bd61198ce685e708cc67242f18466338a11bc23719b90bbe11b8cda85db08dc66c42eb846e335a174c23719a9094e1298cbe85cf094c65e42e584a632ea170c25319710b7e1298cb685b7002c65742d78542316216ac2a118ad0b461508c54859f0a8462942c584ae30da138c271184d0b0e1388c2484ff09fc60c42a384fe305a128cc09054609445fd42c185462fda15fc9411746251215ec8d312ea24fa15dc5cf154a1e6a15cc6330c6a2b8a15bc7fb13ee270a15ac7fb13ee20da159c2090b0223242ba42b19bc2378c157c81b05ca2b4a156cdc300023712155c75f0ec21d8c3b28205055322d445c8ae2850b06ac567426980ee01b212dcc2f010630c2129ccb3043e32d211bccd10d02334a11accc1163e330a119ccdf04463382118cc9f193a2c5c63a40f781ee3222005c00b19323224119800b05160a8464c823118923164635800b0542095c64c8231193632046418c7518ce315c1548c468467317458a8c5e8463322461f8b091881002e15582350542316c1458c4d050a30f41388c2d04d208cc11b825304b608c40058f631ec22ef2005c00b179508c61188bd884b7096c5f1425384a62fc211bc237180108ce1198c1084d309a460f423585420a2c12b827104fe31bc6388c5f18b231246258c411872309c60c82ad04a208d45fc8bfb17ea2fa406f8be6855b30243038c0485570a841458257190a321c63a82a718d6316462582a9986e30bc5818c30854f31d462e8b1118bd0a8e1518be5040e2f9a151c23517d10a86627822118a10a2e12b82851875095e14582a104ae094411a8c0b181a30145fc8bfb17ea2fa406d8be6854309fc60d428b84e230a2142c28504fe09a460e428584e230aa13fcc1300063052138cc210412308a134c23304ae303a119c23704662ffa11bc253046e2fba129c25b04a62f8212dc25b04d23d847af8bba84d3002c5e4425b84622f5a12bc23304a22ff2119c23704662fb211bc253046e2f7a129c25304ae3d7c7ae8bb884af002c5e3425384622f52128c233046a2faa119c23704662f7211bc23704a23d747ad8bb684a3002c5e2423784622f4a11ac23317b608d411b8f591eae2eca11bc00b178108d61188bce846708cc11a8f5b1eb22ed211ac00b178508ce5e8823195922f32005cac5177d00260048b5d001508be0048b5b001508ae0048b590015089e0048b57001508960048b4f0015001e0048b39001500160028af3000d088e0028af1000d08860028aef000d000e0028aed000d00060008aeb0005087e0008ae9000508260008ae70005081e0008ae5000508165658ac715bd080e5648ac515b908065638acb15b507fe5628ac915b107f60058ac3001107b60058ac1001107760058abd001107660058abb0011075e556800a83932a5400541c59322002a0e1c98d001507064c5800a836b262400541a59066001a0d0c82f000d067e4168006832f20ac00341959052001a0c8c825000d0616411800683071f84001417d8fae002a0bdc7d5001505e634a800682e71a4c00341718d22001a0b7c68f000d05b6345800682d71a2400341698d0e001a0b3c685000d0596341800682c7194c00141618ca2000a0afc64f00050576326800282b7192c00141598c92000a0abc5af000d054e2d5800682a3169c003414f8b46001a0a2c5a1000d050e2cf800682631674003412f8ae6000a096c569000d04ae2b3800682531594003411f8ac6001a08cc561000d045e2af800682231574003410d8ab6001a085c559000d04262ab800681ff149400140fd8a46000a07cc521000503c628f800281c7147400140df8a36000a06dc5190005035e00385170009035600385150009034600385130009033600385110009032e003850f00090326003850d00090316001850b0001030e0018509000103060018507000102f60018505000102b60018503000102ae0018501000102a62768008814f13a400440a589b20022051c2f3000902861778004813f0bb4002409d85d6001204dc2e70009026615d8000812f0ae40004095856e0002049c2b10011022e157800881130aac004406b82da0012034c1690009019e0b3800480cb0594002406382c6001202fc16100090176094800080b702b400240598156001202bc0a900090156053800480a70294002405181460012027c0a10009013604f8004807f0274002403981360012016c067000100ae02f800480530164002402780aa0012012c02d0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2b4a099c21f02650f4e11283d28bef088c34b45f5841201b2017c207005d06be0d78ace80c3000c030443f887e2b5221cc43915a910f621e8ad4887710ec56a45f3843e1952190c32115a517c64328ad08bdf219c56845ed845e2aca2f5c86b15a10ca61948ad2863f0c7c56945d980122ae2277c2090ae90b9600484ee84ff282c25389be816f0b9405b8ca71952327c64e8231022a32246468c7904fe0b4662e85d318bd02de1688c890bd6176405b827f18f63184167855d04b60b0c151857705822fcc57b8bf48bd70b4464485d918ea31e413f80b798ba02dc62f45e583b60a5c13745e392ae170c15f45e185f60bf40ff45df927e2e844a245dd9a3e1ba469045778aee301a168c2d11921159e2b38f288bb7159c79345d985a2324a12dc25b186515762ae8c428b8b1b5c56745bd90d22b422ddcd6d0ece35ba2dcce79121239ea2d8cd6d0eda35ba2d7c95b09c2250442082008b5b21b401b45ab85fe25022d4cacf0f92151436f45a78dee074c1028005040516966d487cf1b4d168e6bd8d6d166a35ba2d0ce37115238e22cfc59b01221d422cec0eb161a03a2230c461143e2b4a29dc35f0a7608120d8c1b1159d0d561aa89448b1309dc13543bb8b320eea2c2c53110cd15e613d82648a4f09ec132832583f207dc0ff42db8b32185216ac44303aa0622162cacf0cfe13ca153c1490506061a150c65f0cc60a0c019818685170c945694257840e149a129c3871cd108de33b87610ea908d646488c5040108ce1cc839515c103de71b833b1c71031e4a18ba5127d002e11a8579046608dc1388ccf04a60b54162800b04ae0a2c1508caf193a32c462e82a701ee317464e8c2f018d03de61b8c4b01ee317c64f85fd188103de62c8c4718ae31b464080f719290b161628c6705b608c463e42d585b608c416a8c81192e002c658457999da33da11acd091a0e15e411a8cf88af309c466582ef05ee0b9e6768cf484e30b9c2bc82d1192e09c416a8c828af332b41688c91191232ac64f8b1919390b461388c7f18fa0a9c13fc25118c509c612882c518d1094616885790b0a09c413f857704a1161612d8c348af3157462245778aee300c2aa8c048aef2b4c2bb8c050aa6300a2bbcacf180a012c60145739b6a001c6db45719bde00146f8456f9bfa0bfc6ff456d9d460f1c752456995a23bec5068ef88acf3c942538f228acb3d141178f4685af3d340048f4e85ab0b1463682d70aba0a2c62442c585aa159412d82c48acb1574623456387820804421893e8ac319fc3e18758807b2b3c0dd803d06ed157e6b6824f1add157661f859b1881156e7188e431c8a38dc71c8e2b168a38822acc67f0f860f2a0d6c07900d906ae568884112b614bc4334063959e06ac03181ac8aaf2b4429c895b080d150e568895b15a214e441f88668a7b0b7417d82c68a771fe44374533894e28ac24945258ec61d841af452391522b42290c58d0c2e054c3ab451d959e1b6428e812d0409147e4e18b971389147656784f302ce1b6228dcacf0f9a19e4279408d811a080a28cc7c90c29145e1c4809d071d0596567816502da1b5a28ac6190a02144e31282048a232c14109450f828206dc0c6450d8472050410a423d895608f410841df83be01b2285c0b9017607fa284c3f507e607fa283c44308922b82282cad3078e0ca2281c8b3117a081217fcad5108e0bfc56945018c32050c30a44ff84ca09bc59b879a89fb12841ee849489f708ec10144f99dc227ec77144f7928e2dec4a444f5841e2bfc10944f38daa2b3a278cad5087e2d0c21c44ed8536099a275c96d12f62b8a204c4c3081113a655288df0baa24fa1e0c8df0781139e38b871509c720fc10044e191ba20fc4a044df8b7a237c4a044dd8dba2d9436d44db964606ba26cc77315c5135e4fe89ff15c50d361a685b709010c8e1918ad2885b25fc21644d59a4a34ea11fcd6d047e35ba269c699075913462c68756898319f426044cf96ce187a266cad507d2115425b44cb903228741e744c995aa0fa422b84b6898f1f342c9871f07f5118e4ad8462898b2a0c33b87510eb2164c0bc84c195060d8425dc9e9173627b225cc65f0ca910b63e8842c886f2b5421b8b51087512de21b8ad489533c341138f0e88cb256c232448796620992242c3dd0925120641d894688eb39e41ce8e7a88e70cfc24744719caa3992237ceaf044a3ac222ccf2f08b111ae1f4848a88d32d24248446787ba1232232c5b71076251c1edcbab07b5118e2e18aa51076250a22dcad308be0c8a202c4051e7111662028f3688a327d44f98ae2878f26141e38ad288631a6433d83b8885b2a7c55c442b89262cbc2454425884a186a214c267165a098a212cb650c39108e3b0875a88432a8453e87cb1571107e4f38bb113d510762d885748837199c102441995a6117c1924415894a078424744138e161952208c4a5091d0fe654583f886db0dac59d836c88172b3c22f83768813078424a440795a2219c5cf8864880b3ccc1158f34880719fc4f244018f9a0fea1ffc95b07b50ff6391872104010fee54183f98cfe1d421fbc71f0e3a08021f1c679040106ce0d98ace87b716dc1ecc97d12850f5e0f3826487ab1b545c386d687a3228c4528ae2879f2b4c44a8b9f11250f363ff8a61137d0f2e38c8a830ea10f0646e8200864f0c9c56943bb950a)) (q (ReplayFast.packedGroup 6 0x37444008dd28fa33a5c1db8e9884eb09f413a8ae08f8f043430747b38cca0dd43378e8f0ce20bd43d947b58ebe1ed229dc2050a761fe43e0cb630c011efe33489f913791ef63b087328f7300d4101411d993e327408e812304051ede2f982008f6b1d9457146139ce23a0a096c12d0222184a037c06f0be91ece3428ec30f5e3b343d8ced91dcd0ec61d882028f5f1a2c18384050c760b9c22c82f689db09ec27647878ec608123c2c29d15c11e0634c869d04011dfe6a68d6089971544265477d8a6208020b7c9bf02de271a3bdc52b04ad05e633987610eb105ae0bc816b0eb11de63ff811f8bde047c301476f95aa111c27847698c46163c30d474d83ce1d26252848c8e7b1cf456a474795a214e450585ee8e831654277473d88be12da39dc67f0b322a2c3a847298f521ca236dc6c10db51ce6230845f0c091cde3fb857a8e6b080438982568e6719dc3ac472f8b36023c30a472d8f461ca634d879a8e4f062458e818e8e4b0b341cb836e8d2f0d7c3b78696824b049c0928ae08e47130c20a471b8a5e095a389c6a50d460802388c7bd0f961142385c5010c3204ac3604709852a09ba28ec6050bf2064428e46ff8d421a7c10046fd8b1a1dac3a946fb8a62095a374c13b02651b960a281530c351b7e53987ff138112e634f84b8884719dc21146dd840a0d7c40785fe8db7271c4e287fb0cd2081236cc9c5034226fa36bc9971332080236ac7f30c1914ee29d8ad08d9716343b186c78eb62e143ab46bf932e1afa362c28915c11b064fb89f90409136e56784db06ed1afe3fa857a8d771adc358807d06d91ae625281ef091d1ade0db81bb06f91ad60aa813287df0fc41f781fe8d67063c358c1b70376080a357c29504f609ba0efc09100ea077a355c5c709dd1aa64ce899f04011a5e1e8876906bd1a564ce88130c191a4e4ae8ad086eb11d4741422f91662b42079c959045e1ed41ba40ed81e62c0407646919c76393a347ce111c4d0bae7088e2c85870b0c175468d9ae6361a320cd731b1915a62b48d5c8c7b35246ae45a79a92358a2b2c5651a750b7e16f8d168b4b33f468b457785be34422b9ccfd1a2115c62b785a51b1115be2b685771ae915b62b485731abd15a62b485711a9515a62b2856f1a79159617885691a4d0bc616f82f11a2509a61048013061e09a216fc2e905be33fa036c209017201dc0f9806c8abb1bbc0e585a688271a8c4cc821f0cf6198420944c1818202b4260425184a21902151c251191a0a8c2b28ca485d30944174855d191d159e2b68566895312a431e468b8ada18f2344cedf1dd51a1e76f8ee88d0b3b7477446839d8a3b4a338cec51da119be74982f88ccb39dc74346639cee3a1232bce751d09195672a8e668ca738cc72346519c6a391a327ce351c9119361588e1c855b364c156464b9b2a0ab2324cd6b1afd191e6b48d7e8c8b35ac6c0400b801634ca321c00b1a61190664682e884a319041288c648c83318463d42d79e7a0b5a17bcf3b05ad0bbe79e8f4085cf3cec7a040b7816e346a160c0b71a31002e05b800b1a3909c61608d00816f190417382f705de02dc1388ccc8c830b04682463f8582340a16bcf3f05ad101679884048acf3c842b3463d9e3e159a2edcf1d0bb518ee78d85da89533bdc254456d9dea12a2183cef1060d0c16777830485f33a8417c42f59d3e0bd2237ce9d08de15b4754446f88de3ad2158cddf05610bce6ee82f285db376c17642eb9bae0baa156cda505590b866d182e0859f368416742c39b3a0b0a2d2cd710aef356c2b9cd470ae334e42b7cd230ad3343c178c2df19f50ba665182a285bf15942b482f105d2331465082de8ad333b46774565991615766308c7684b72fd412d430d97e6096a16bc30d05ae15947a542d785ae3d4a186c30d0aba15947a4455d85ae3d42254c4a91e1615a478044a989523c52183c3071e1215a477f430789523c4a182c3051e0e15a477e430589523c4217cc2f90ada3ab217cc46f1d710bd617a856d1d550bd62378eb685630bd417c82b11bd90be62b88dfa85eb15bc70442f385e60bd41588dea85eb15c46fc42f38ade381a176c2ed05e60ac46f442f38ae237da176c56f1c090bae17582ed0562379a176c5711be90bae2b78e02855b0ab417585a51b650bae2b98dc085c30c1c17085a51b610b862b98dbe859f0c1416785a51b5d0b3e2b98dbc85870be416185a51b590b0e2b98dba85830b0417a80b719920bb2160cced19e50a8e15182f305d60b8466342a399da33c212dc2cf0aba096c16182a3058215da31ccf0308c23c12319c99f0cc21c442f9457b8002210c40a87e88aeb08242bd85748a7b082403a806c8a23000429e450d84720504288850c890b128424244b9843e12e2312c209012201b20efc20903bd134e112891b132510b61048077068201b2004c0090859132e2658ad28843134c567441d841210721a8c00908410ad600282b4835b087c1a840bf817e0824047834103ca06b2159c5d50e1a0aca310c94116f2252230bc1891636062a218c9a5086102be11080ae8c271b7c5674611800e1f62307c6dd159d183600087e88c13089c513422b84562a5a303c005106d18164498ad289cb08bc272437392f60dca163c001058d15ae001856a8c0721bc568460190da2b421b8c37115a517fe44e8ad28bfb226c56945f9912e) (q (ReplayFast.packedGroup 6 0x12324d1c5350c011ca62e187c30e321ca24d0c7ff15a10bd674782f4933b011c01749938d8219a44e049918cc217ca4c7c9f7102227a24c6c1950409262e0f3898984f208421f2c3e507ce07fa277c58109dd18fe31f8670930f02cc414498592e225cc570455385e2159426a87f11a15012e0258553159d00e601c804d04212276421884512f516ae73f846f913a3a342374057929216aa02ac05500b60842028c05100ae0842402c6e7100925ee38b8715040125de40089c292e738dc2918e388fdf1b5c3f7860c92e338e471b833512d72b4c2d08ad092d338dc5a28e3886730cd419c8ae08a47148c19c8ad291b7236c271c84109c5259e2468b4b09212596569897d12c315442fc495f92fa18524aec75717021d524aaca3f148e18824a8c0a30405014e1068053042525366ac85bb1ac235da431c081042d045663a81148ab7156c431494992a62b4227dc23909f50d8e05a8362927b129424a493b91a2235410044ef91aa165c27749339ada35bc2d8877715c503ee05a80fb01d924c62e789229013111440445a39afa168c6ac8d60825b16f40cb812d040924a64a988c710ce138410044fd867e130c27e426384d62c3c131492391a625e42ef423d83b608f2191cad305162cf41914865918e2192490c54f0a5b1a742968256923f13443ec820483a309ec0c441cd839a0744570491d811e17d248dc0b1016607fa48cc89b1d99245e22f82848f4f1e9c50385ec922b0204484491389c2250442083fc921f175c2ea8200921b0b341b749098d26254c1b54907829226f2482ca8514ad0e361c78b3d071920064008ad09203210c3d9436f86de2c041b448ff813e0ccc10148fb8f8a1d42479c2af05c623c64f78b8313d123be4e08b7d138d23b638c8a8314ad23a640b860c91cf298c52b48e5933a233a471cacf035e2be40d848e182760a0c10648db8b86256c4a048cf907e1b52466c33715c120b610086a910591d06349895306cd188e4ca8a8114ad0c6e2e4874083a707d418d41cb9a3e34840e581d30405144e31185129183061c03381888c3b18645b7861c80d308340348210917b154430c48bb8f921cb22aaca0b15a1119e25084668097012c2aa8ad28d7322ec1fa86b90a1122ee2528491092607ac18746b9861e1ae21dbc3b709ee22de41d8ad0822b08c417481151911213e2e586a10a9a1bea13fc7f304fd0d96427836490fb020443e84b1109f2d1c1b3484d867e1f4625283668f6725f42e7893e8f5f1aa436a46398c721f444278e451ca638fc3d94271909a34345678cf90fe209c468a8d288cdf18e43d745678c72159a31fc7d10cdd0c1631c830488df1f44237456f909a18fa161c7d305850bb63e982ec84b7213412d856f1b190bce3e982f28c9b1f4c32642c1909a0b02456c84d04e10b7e12d884d05bd02de42680b68ad3213412d85688adb213412d856c8aef096c42685768ae3213412d85709157096c426856f1b0d1596426825b0ac90bc6426825b05e10ba6426825b05d108c6426825b04611a2e31c868a895318e425443078c720c1a341c84f0d0519c6427867085eb1f4417a42f98fa23a5417c489d909e3b0244dc84f1d8522662e488df127d145606685450a29225e10286c1101e27aa44ac27b030d224e0508202911f2b5422f84b6911b2b4c2a88a1d0c090e9e6b6824d1add0e861d083a715c121f604084b106c921e613c826490ef2a0c33f875890df327c3158c9c90db1b044ca84ba90d7265436089c490d30a541354867908221964a989408a5314fc2948256847701ec11d8214900712c440148639c46391442fce2b1c16385242bc75317161d4242ac7c50e2e0942429c839107a0802428c3c712fa0c7a321c2af0a09002e426864300161fc4685400b8582002a427cebb13363af2426ccc10292330a31cc63915a91f4e3e98ad0909717242c984ee8b9b17342a586fa9093177467c48478066111c41bc147030d20d65238a3b13c900ee01d8031005d1fd61d983b515c114862c685210ea215341d744ed816a13b2392c7f50e4a080a419c59b0b320e32418c3c712f20e4a417c5cd0a96095a3f5c7eb1016183208acc9f022a32720cac19513d920b63f989be905717242e68200808b0114414c033005d209e349894681bf037c06d86148c53186c08586148c4f189c3148ae2904b08142a385149047188c2c6861a883b164c20e4821853610a20cbc5bd032e17ba1eac3d5159d207e56786e30cea1712043c08700dd06560ca89e4892f12d424b84948c5f18bc3168ae2903b2b5440dc447087114ee568835f0a751ece7288e631ce21eca409cad106be08143fd8602901b2a0c3de47c18f82180a198c331040520262208ae0900f0a5413148058dc608123f6c7ed0c19200e04087da89a335b43b88d6e861b066439342a386be149426842518b261d42118c25104620a8a12dc30d006e096a3fbce151c5503be077802701d51fd603e839b06d91fc668f81bf1a410eae73c83ab1cf51fa610186b1006a1c9a3f3cacf0cea27b40b9860e8fcb3b2476b47e38eea08123e3cacf058a19fc3e347e19a3e1bdc69047df9a8a35320b8cacf0ce61d640b8860e8fbb051410247db828e0832269c1530ed60f442698ae28fb335b43ba8d6e82d31d5c0b487508faf07c40f981fe83cb078c0f281fe8fab347c3778d208fa7) (ReplayFast.packedGroup 6 0x39fa573c67d13212b9605782010a9a095a4e9c54d0a0119b633681fe8bcb02d413c85e48d5715044e945958b2a1aaa56fc7030e0a0802405c13f02651fb640587ec95b315fc56c4add8cf217ca412cb85104921266858849159d2b6e4be894695b320944114ad783d21c6413b8264909315dc4244acd8a9e095a0cec19d0c2d2b2e0ed886894470eac10183a59cf20e9473d48c383d62b0a3eec8c3144505c60b88561032a1f743a8484989aa21241684825819a03545634823904620922bfc0cb01a22b1a20ec57f08391ff63fe83408ddf1bbc37b82048a27035406885130c3e2d9c4114ac99ada2a846b74ac78d8227bc25d880f158b19dc1024ac3827604ca560c677097517e62a685f8954f153430e431386260812211c59308452a5e139829104d51c6e2a6871a93e31c1420e466d862a144231dc63b08b1154e553866c85a32a5c16885528c7327c455386388cdf2a9c337469193e21a4212dc2d1152e096a32ac9f10ca911c64f8847085bf0b4416f456985a22a5c2b4456d85a22a5c2b6457785a215da2b8c2d1152e15c2455c2d1152e22aa2b2c2d1152e1592178c2d105e108c6168823089ab2a5c26a400b952e002c6a18d56880b2a9c2024459954e116255fc9f11ca12af654b8d4095772a5c69f4ab993e2394a189cad3101e1b745b38312899f133c30d4ab789262ccc2464a558b6a144c2fd47878cea27e452a413d8ec21e1a014c13d0265009e014802707a5058e11f8d5882bb05740b189be956b35e46a2863c9567020451e4ab18cc2264a557c24515c12ab629f877a8c8319041434aab92fa28921f7c261017602e41f784bf067e129424a440d894e10343ff89c6917b25f445e4aa987860b9228ec5930d190536280851c826b053409a813292d338844b48e22954f3cac5468f2c9543093412482029537079c3244a979a6a07a469b4a959c6e08bc71c4a9390160802297cad112c614ba490c9191db11a36421884504010da61be8368868327dc4e340918d1a0b0a036c091068201b2312c1ff0a160c5431245c18b8221144904a9189f6080c03f8214951f27dc4774a89901e0c4a540c39116160e4a53fc29704f602d41374a29944e10ea478c20112761832174c83b05fe1cf4569411585a20ba408a41a19a9e35845144185830a06844784473898611ca53cc953046a188253ac8d91c5d29c63ca8d82882b130c19f841494d702441c4486f8a1615e2174c86f05d1299651385f094bf2b541ee876e8a2b210428a4a5b8b32240a297c52f0c0129564f58b9d13d9294e0a48147137d1cee3e6873a94a309dc0f38264949f0a1c6bb8d8a8d130e245a3838a86ff09dc1bf42cf8dde1712143c287059d0b0e14382c285c30a1c170464b850e192a156c287055919b676a82f31db21a2433784f91dcd05b633685f302da1b8228ecad312fa147224ec49d09c929363e6867f0b1a215a319c6790c65139e42084e6920b234c482404f8726013c1c44a4b84ee1c22522c9431756251a232c97d08c9156e718855a948325f42e7895312851f7e0f7834b011e14f22d1cd7b0b4616ec3ef4a3d894e298c1064a338a9616fa403c869161e201a3adc7c312f6080433c875a945308fc6bb4a27941a2b424f3c9e5175a279a512c953107613da07bce371c7203dc1984a2394c2188a50fc69d0e42243a3d5c82b040221044a3479f8f3e1eac5714a17800a081245dcaa50e1e22ea508c7110ae5283e2ca861494132a941fe862293c702b406086990cbe19e44f14a03954a23b2498caa5126112064ba848094032b4c1948afb051527fe71b85031c711f4e33e85f2850f36641438d96816f1f4c05b89fd1a2902de05b8d2c93fb347c6908d0d1652342a4f8ce4d0686392a2dfc5bf0e35278e35487b693c319ac3ff89bd937a2eb44df46318c6218dc10247ef8fde12da049c20d0126083a097c12f02c208024efc08105060834595820a93bb00dc141818e93b7118422a89ec88531f3c3e2842893b3166431449d592a61a4c48480a106cd274e420877a8e930c3c3a441bd923609a20dcc9c1172a2712057c5c70b960802028c1bd03722b8201cc05100aa00e405743e5864a0f940994487890e099a2ecca890bb124fe2e983c1127d27465678551136d1c260ed8708939b1f3c14a8756939716d43cd49bb84f2142c13249b9810208324dbcacf0f9a0b12109c213160a08524d9c07f040526c66b682491add12be25784e4935f129c10649ad84ca2c4c13546498946259a322c6490c8a35b46b78d65166a35624c9ca63137d252e4a988c71295261e13c889b83ce09ba3b9caa504c91c4664482d104611bf656986cb06e20d7c34b86770eb227644eb83ce89a71dcc26946838e221c2a338c9d108a21b044ea86fc85f30be434142ed85f219c2167c2cf05d90b061608d2c8fa702dc697468391361a0a179c89b1d9d0ac617987d30562387a489c2f31c3523661798e188fdf118456a46dd8dba2b4a3d7c0cb13251cde40587ee8d3b2e4c48945cd81861eba18dc8bf0b020c6a28ac69d0b9902ce0658514808b02cc022470d932e1cda34ac8d90d291aae38685810d5516b62d68ad084d3003413440438086261a472c8dd11c90cf61ef833d0596144235fc8c50d7d26ae2538a2f091d16962b785a489df1f3c3e2826687db1c1427743eb87d60fb40ff49a58a12)))) (q (q (ReplayFast.packedGroup 6 0xec460831706222c621e6c7e7159d07060e0861482af2b545b78ad1079a1bc421783dd07ea0fcc4cd8b65159e1f0c33f89530ffe11842e784a50c1a12941ee83f507e6266c56787c30cfe0a0c4a987ff108220fc27388f502ad183627b894115462a743778a9d154612941ee83f507e6266c56787c30cfe0a0c3ff8a6916ea25bc3ad864b0c1a18b43cb8b628eb725ec47a46ef92de1d6c30686ef037227b41538a8d00661ae23adcb75159e1f0c33f82830ffe25ec0ab46f196260f34568897d14491bbe33884510a8a1bc42e241578dde16342c581570eb6054447b46ef8dde00cc0ff820916e6104c10048f5933629cc47a8b731096142410082a10f6d1bbe1418acf054e06240dc83190dde2bec360462d959e1f0c33f80c90ce227b4546862d006607fc18a81ef135518b656787c30cfe0a0c153818916ee18b43b586f30c221e0c3074b7788a22b8c50289c296eb2b3c3e186a50a960b123dbc7130f6d2dce104877b0e2608040a485f296e301143ef81fe96272dbc1e68b65159e1f0c33f8ad515a2254c3ff846115a6129419f8967085607a40f781eb151a1d443ac866d028a081c2788855144e1b5c4f686c10f8e047c41f87128bb32a8c4bf85d8879b2b444a98ad514a202ec05c8b71159e1f3428481e70cfe1ffc5a18a5f09e2289c5b98a61132a2a0c04083cd094a2c4c38387310eb12dce28484a512cd2dc6569883b15d12dbe56a845515a22b4c4a9883b15d225f45124b6d8dae233c1004b6b83d2123a5b4ca270bdd2d965308b0a96c72b3c33f87c70c1e1bac1024b61823e247a204c4a5067e10220abc157029e162c3ad4b3b88e229fc59d4b1384ee079c21c820d144e294a574ca510aa7174c2a94adb84021b5c33089be8d2329445898b3c8ae316dc56d455392fa251a237c1e708210dd667c88ad016e002c6a886451aca35ec326865305c223647178e430caa0b4431e86411c2a38ac58a8abb1ce219941ba82f505f2154c2378ae90d221a3c2b881a9164b0c9413d826e8fcf1c4c100854f0f860b1239fc701027a1cfa17bcacf0f92156433f87c7150616343f342e785ce0bda412c82516492d7e0e58b1a8a3b14744af4a6b898629aa208c33f08212d7634b87588ddb327c3188c9c8dd71bac3768ae296ab2d542464b3184f62cc25adc2310ae52d667178b579c8629fa5a8c4a501020842092cc9f024a327250fc1a916791f762cd839d071917363ee8a1f107e205c2e64b17867e08cc1c74b0b932a280a55ec97514492ae6545881913cd0ea66a28d4d0b4e0ea2557ce731d05073e68f81cf1a410b0e6a2856d0122058c161423b82ee08ea4f1cd6d1ade157c557483d962e347a38dcd1f0dde34821f2c01700260f920dec013002a06f22d9c83d0b661c6a39bc0c50e3a278a325c0bd01861cda158c64b05610ab615682b08c9b192c3264405855a1932177c40505dd0b9e20282e68cab2ae432a4abb9572398a53fcab91cc10b061608abc816f02dc55e42e19b220b823ebcd2b157518963eb86249413234c5044a3383ea29fa206ca0d081927c63528a329177173c45d47af81a21eba2e6c0bd0b9925364648b0a8e072664381484f8afa27c23efc0b10fbd12e641e884e83431c544cc867d097104be0d0894c81fb03f40974b4f8a020d7a2cbc7170b2e1f0c1fc4b2d8a8a18624efc4a513bd23ee33e82d28ef707bc03a820c8a8315043bd48ab993e3274596811c85a7166447d42c785a60b1a038c08500e10b0e45582c2969b050410b4b498f861c043cd4b479aee1902143c1490419096e12d8286968b3c643d84b4181e2080259fc4a112cd2cf613b81e704d51f6e25187da9677195c738863f1d060bd43d8ced51d8e13e43d84b3989aa169a279c54b09e52cde54585990f9a19fc42b4af5806e061a0c5c18d15ea062a138c27115752afe7208abe92a325441c94b3586be2592111cc9f193a088c08e4b3381ca0742598c29b04dd09560198254861b1b2c3de8204846f2dbc11b425584aa0c32094c12902161712597c07712392cb6002863096571c9c0c78149137d2ca6131826701760c92059c0b304092c9606b80cd01aa225a573c2f31db109ce139826e88e707d423947038e062b9a591c81511191c4638884ec961f33e45678d0d0fe22c3a1bfc50b0af10a5e14b837e8753253411f8d76874739e473d83a307522b820d4cd0d0352342a590c035031d2c7e6c782e0963b3b844fd8ee292a3013c0158950963734a455d449b8936125258cc37d07252c5e2ae8d2094d70d2c5354b0b8b022c2a58ace3f157d088e11186308b17162c2ba4b1185721b02587c57309a9016e0f581ef03fd0136026805b07192c3601b85ee96171c144254b098e2e1072583c67713f219a43b085f6841f083c58d8210960b13546a74b0389aa18f22edc37d0119144e2c6851288b3176c22c4b019c2e38aa57fce3f157e397257dc5450b892be65648af7800a247a579cd1f1a42072c11086ee956b39a46b285a31b1e0b8446c8d611aee19447178d8b1c860a1c55c8e150caa38ac31c494d9a9e25320b8c171159d25366ac894d1ac22ad2578ce6d0b5502361c9838f05b20232577cd8b050d2bb626a8d4f1ac101c603885f487130b741c4498d896a126c24745718ae20b0a3f3c7e713191ec634289190f6219ba575c5350b792ba672f8e6d08ea) (ReplayFast.packedGroup 6 0x159625e8ae08a5f048403045238a0600dc2f8451395a2282c0d0850595a22e94464823509c61612279cad10bbe2a741ee8a0b12a6266c0258049008e142410484170cbe147c36085370be222d434144d394e619ac2aa89be866b27cc4fa8b10855f25f40d08a0b0b9e214419182af1166233c5b6897b0b161b0410286671385024e4b7897d12f20f1c1ee8a0b07ea266c22f8509062a082403a898d16da0abc32183350a4629ac33888ef1386129c53981490ef6024c36244a3897a2aa2248c04b0092185221ac1eb03de178220bc95309c6251a1e8c09b013e14121bac7c505b508ae05a822a86ab026c04f8a0084af117c25b422d92de0d52115c29b130d06a66bb82e0833b1dc450b8aa0833318f408a8b0e832b27bc5c289ea81c7038c56a415982b226fa0c3ca8b11f5055e46c8b58829f032c334873e825f166c36340e382ae038c21788cb118e1d32092c4a7091d038e56880e302ae22fc46388c9118a053c46581991dda117c569883b0ffe16847348e8908ae388422e844f1ab211840c3899b086a0fcc1fa84f3104a32243e285cf0bb225f45208a9d07a235140ca8a7b151a382c0928ad3104627e411681e71355049663a87f119f208c42d28b1b1e32079c285898d1356123c4c3819d0566127c0d48291024a1594570812f044a24cc1ba41958f8a2b4c2bf822b093a274c4bd41879dda117c569883b1e323a2422b87f11ab233e445680b7001611842158a8d1c16061c6a28d511aca19140ca8c75022a169458d8d4d0b4619343e285d912fa290454e84910f8a2b4c2d084f91d8e388476a8d5904561c544bd878f14e22b9406f825715690f46569897d10761ffc539859484af1d0c6b7422b95a6148424e86770afe1d6436b86970bf1065622f8ad31076115c23085c30f8a17644be8a41153a12443e287ff15a62b6428986d7093a16cc29786770f1e2d720c3c7ff08be11845398ad3107625f42ca414f95a2055c230819901c6115c25183dd028e105c4fd88cb118e124c546848d03d2117c569865b0ffe2e944628147050606540c6818713de15fc4f681bf006e16b458688730cfa229443a835f140e26d411a890f04ae031c3c487831546134c3ab814f028608ac30883d08b2b1c0456987c50bb21b2c24e87bf0f5e281c36b854d0df9156e569883b0e021652230c46115a90666071819908ae2b520cccd8301c61fc467c87110b4a2c6c6ac88ad016e354c6b285a3163e382c46c8a1f0ae613540978aef1c2a156c0058645056238c43278655167a06645688ed515aa3bb422f815701fe2b4c71088c7117e3b1c2d08e2b1e3239a427c8e890c711c2e00d8019003a1fa2161ce430ca905c6161856902e10c462d08e0c82e316ec04841618536322207fc44704ee23da071cacf1442038c0b881570e2a2dd411a40fd934217ba071c15701c62b3c51089d115a6231c56a88bf11961d34217831081c705c40f480e30f9e1622071c1711186055c5d288c501fa231c0b0823511962b3c51080f101c603fc56a81e915a21ffc30085ef144e1c2c27883f307ea0dfa385cad30e16266c3a6470b959e19fc348895f12fa1d2c38589ec858b0f743b74171934e055c48e88c315a22b3c51087c31192231438982c5174a1ffc0b8899b0dae13c407c80db16d105c64638acf144223244628170934f055c48e8acf14422324462871313a22b4a0b8cacf0cfe1f0c38987c702e22a342374929959e19fc3e3816b8ea205ac3ac491d95aa055c46588c714a21d341f983f50a1505ae0a2816a91ef051c0c648f58fb2146e1d3883c829b2b4c56787c30b9e154428d851d0299088607b822113fd225622381471129230e4618b5315a9230e0ab84bf118e232c21547dd8b461f743f08b1a8fbb35ec57b87dc906f0a0c41b41958506269c0a38af5080d05ae4f6819502d60812460c1e513751f9e2a8895e8fbb35ec2d183a716bd0bbe48f800315910b5e17782d68eb7217457246f1864a0d12306c2f51c161832377c6f70b8919b63e48ad31076173c4be89650aa22d3a32dc2ff0871189e2c9861489972b4c4c084ca8b9b154428045bf8a9e16fa2cac97d0f8a1b2c24e45818d8206e20cec033033a20a2279c7df0086142224ecad306be1b742a3837082af2b54568895302ae117c569883b15d225f4512449183ce0d1605a8b3086370cfc3a642b3940a27cc4e3422d938e06e4502865b0c4e2a9c100414d95a62b3c3e4897d0299085656787c909e5055e0ab8ad112a60854569883b093a25f427b421595aa2b445678157042a29cc4a987ff03c20acc53989530ffe08b42e68a5114be174c05d80b912f2248c2848947148613c4420883f063619b2116c1e1045a0fcc1fa89bb08261652116c4a5156e0d140f08491045a104c2ca422d83c216244dd822d11850ace261841508120cfc1f983f51376104c55285cf1252160415987dd11ed19b65138ada8b2b254c2ca897909c613da10ac15715a2254c336815715aa1bbc5b282148ddf10540ab466d95a620ec24e897d09ed192e4898e2e8c5b00d430b421982ee13c210ac1e1050629442c480bb01721424336813b1186020410c82148c1b3a0c46c8b591ce117364a98aa50b99127613d8553090d0a36146849c88fb0fd4284831512390c5e284866c86230cfc5a1827b09e20fcc1fa850b06fe149c23e8033005e)) (q (ReplayFast.packedGroup 6 0x1ef24f4cad50bc212da0d9cacf03622bf40d949e78b3225e43e285cf0c351396192849484fb09f427249e5938e289c21d42678f9e1f0c13349e3944e118421f402983ee00a24f0c149119d274e51384f093972a3454281ac91f7081409e877103ce2d421b4c06906d1021604088cc80e701cc04285f488bb113c22e8ae09163229c1b848439dda210c3d8466f91620daa07ecad112a603f2332ce5d1ce6199431f868511f619ba4dcc149156526d613c81e504d91bee35086fa9357178403649a796aa123a06ccc7501b10d9e06780d306cd26861ee8a9a93072a3425f867d0975226e54684bf13cd223e13b889a90df2b5417e888e8bdb258c5368a070f5a17b2421cad508ae0fa421f43ad959e154450e83ac9007286440141a592fa0692401c98306a11f2e14188028acb12d42b247a981aa034437647838a721ea42fd448987ea12241f9886f118e29844cd8a028ef717d433e87c50b3d0d76100854b0e690b061608d1f016e22b467c8b271a410d6e1ae835a8eeb138c421438f815a0e3a298c0ad0a611dae065877a829f035c0a741dd83ba1daa0f7caa510c901e60f780788dab265c36a45d9932e212a2dfc78315a1095e12b8ad48273003c09c448b8d4a16fa146c3b5051911a63e585d8835b11a424540b18d4606b2037c0b100dd1c7e1a581f90172021a1a4c8df0e3d046e1a4811a833b1dd40ce404585fa01121d5c3ab1cf125864b08ad292db007400c81ca9297008c00f81ca9293129c531808111c124de4ca8a630db514ce54685328c13285430445cb94d229b457144af8c5208121adc80106b60a1c4df441988320bfc22f84b688332b4c41d8ad08763112425740a3814610620afc15f16810eae73d83ab076114662a585cb0a310e6e0208376807b2b3c14d803c818f173c4be80c680ff01fc081c39b06d504061698101020624d63408284925f0f1c2ef45e3954a178a48ec7c514321762481c7b50e021b1a47dcee71db2246417a84751d0514360ed82770a19140e06480cb0a062b4247bca27087123be569883b166923a61f983f509120dfa473c5e10999233e13c84a503ce26e2466c1e7094a01a2425c7f311d11c7e38f884a9187145421882008e4328744f341ad8e4206b245ac3a703950a061408245042122ce38788e6916303bc1be48af872e0b64418462d8c5a080a43ac283137115ee335899286c30d8410083c10af5178e46385e289a706f4073c5e109a5039607280e7031101be042806e811f023c0de40439236010c59781fe90e70524335818c90a325b44a1462394c6188a354c70f04021aa433087b68c47234c311443d941a10f22cec0370b39211e0d7868109b61f1442b456d959e117c2b644f588c2115422f89e50cf62b3a1c7c67b0f6d0aae14184fb0072050427a41a59076252a0c8c191034a27a20dac1b5115e0aaa08dc3f30a21016603e83b3023603a201fc059007e0e3a2d1cd4d1ace168a421c20110561bea3f4c447028e1ac40c547c18a72282c35e47bf837600d4595478f8d820cd42a386188f132b542278785888610ea3c1c8a71345180617f86008ef7033429a8a548ed71dac34b432795a60c845a183268dab205436a4079801a0c3c03c85f48ef30df41b746418506211a2b6c1bb0082136a26aca830b1a1d721d4ca2b146212ea12dc843121d058e08a856f1a2a2c6c2b984d5075235142b6825b02c61902282c9b1115506d63da88b10555024e0da80930b9e015c56887ff141606842824683991215da2cac9e3065a116a198c33b066116164a984e30c4106d60da83dd0e7901c603881fe8aeb22fc55e453186c21f4a038c05b123601c2125c7cf0495148e3e287190b09147e397842c8a27231c5b244f388e2195a093c12707a50b9602d8748854b0a94172425787ea095a269c04503fd116e6b68d6f0abe2b241228333119906d6568895314161ffc04985cf0e7a266c289835312822aac2ef83c707ea0fcc2e78ad112a6282c3ff81a109ce138c10485930aea142c2848047005e148c22d4093954a1de41ee83f513362a8c54e81a101260bfc2f08ad10aaa08244a987ff0e220f94282860300ea10d45b68743082a06d43e284d30ce2147c4778149094e09e410640938aaa024c497893712721de41ee81a107ea0fcc4cd8b7b08be2b443ff84e71076138c1a982090b16142427983230a0617c401b802f0a150abe148878481271dec4b787c5124e24d4552877907ba06841fa83f313362a8c54e845f15a203f438887ff0a62180c15780470a120c5402d82090126105434184bd0ce216523bdc51309ee254c568451395a21ffc2894779954a1de421a84a512cd1de622f84b6882f22fc4bc84168e972014370474385fe252427b47118ef22b42362ca730d891bf64bd82d28d9f054c30f427584ea09ba20dc6c1138a1ff420d46c594162782341cad112a6282c1f28b6c8ccf18642808334807313ec01c82028cbf258c29c84068b0b1ea44e541218242080a1f2cad11082161209cc13902960f9232dc59b04d10fb62ea83ec8c8725e42e785de8c731f04568424b8d021b3c14242478496091c101432b86562b42183ceed060d17e63a98b8f0ea90cae18f832b107622a430145b383de14f21a9c66713f2270a145c59906a620445458902813f026c04f828a807301ec01c45298a5208022cac9ab11dd) (q (ReplayFast.packedGroup 6 0xa6457041d3933626540e9426b83d21c6413542bd921e0af21a8cd651af50b6e25f833f0925060e3e682da81bf2b5406f83f507e6142a0b6cd1f1a421bcc37c8ae281bf037c18d413b8d361d2a06fc71915aa00944ca80b5154a04ec06f82610ba209640b68ad10bbe060c1a188df06a22b5405c80bb0a110d464e98511154a177c0c183510f9212c4058866113c114462bf88010a22142c10f84e313f621841ae457f938626e44e3416d827602d43e480df0ba22b4c3f3881502da164c389416d827602d43e485d115a61f9c45e8143143a154406f8815132a2a9456885df07b220ec24e88df12c205b43ad44f5877a0e54540413b95aa04ea274c7bb0f3504ee06f813b15a620545cd880f0bda17ec38c8a83132a2b3c2e880b507de199c2bf80c109ea13a22bfc7c515a615fc2908ac70a8e05bc20c8370827717b42fd8025159e098412f85d104b22b5422f8aa50172199c25b84f113d20bfc10f893f027601740d8413b956604ea333c0bb0172142209dca83132a1c645528a5708322b444a186930275183e0dc8ad08bfb142420445fb8bf62b521e7cad11c1623641e745fb817202ec28484088bdb2b5418d83f507e6142a0d5c1ab0dad158e2c385fa89eb21fc39c40df81be2b5405d80b90a1112c62ef88df13f60f044ac854b0ccd107e54e85ec87fb232458443e1951a0c3210bcd0d159e33e410b43cf9d8e2b4c71085a11c5e194c1f043c38d82065217bc3c315c1056625f893c81bf037c5698159159e28745688ad30aa20f3a10ac149120e2ebc4e140df86362b4456a84f1144e085425b845502b22b4418d8aa515aa13c45138215096e12c44ca85d101be21042ef83c1150613d206fcad101be2a942e8894282f726543fd82b70682052451e40df91ca2a944ca8acf0ba2253c4ac8ba1016a177c27487130f920d4417b80df08a2056c280854b07fa0f0415d867b02f6183a06fc7c9083e19ec3a7820101be0d7210ac4b102b22b3c13082ff05f613a447287130a16087c10082150d022b0a258c025132a056456782610ba21fbc50d82ff05f613a455288e51286256405a850b043e1f241ae820110c2036c280894902b6271a0acc15915a106b625f81ac82b71b0419a8b2c82b309840ad84b102b2009413085d1154a177c56a873d05d20bec4a186930a16087c4a4893f0275056e25289668277056c09d88ce82b7265438c8a830f8a2254186815b155912c60ac82610dd22b544d5873c82b300942e88ad507de1ad456882e902b210fc513888d154a174456983d90d2613a42ef802511ca265412f8a351492056c258885d10b22b944df81490cc2233a258c5fd009615341bb893f02ee12c44674159954a13a456983d90bbe265423085630bfe216c42c8835146a056239cc7c50a39158e2b1868d0a9a1ce235ac261094a259a20ec8c9083906c60d88177026505560aa86b502ee06c2405c54711611fa646988d70e9904061f7810104c21fa44ca81ad16961d32080c991126a09843f489cb10ca202c12f85d10f8a166439d89790eae04044f78811016a12ba080cacf05a61a042e88461050a04041ba4991926a09843f489cb10ca202c2e889f7016a1f142cc8757095f16643e284ae926b1fa4204489581aa033436d8a2709e11d76102813d0b221d72257c9e712f2054c257422984522d42432c7e904c21c64252896690171fa4405871910c9202e130880b0fd2272c0b44865867e1d320b4c7c50b3205a2405c7e904c2202c26181ac901724c456846e982aa1ba2163c2c9058d1fa656a83f507e6142a392cad31c4603dc32942858096118436982848d7b271c5bf89c28c93250c5d48940897319ac35e44b19322104c49a43e19c862cea10bc7f102c500960128ad507be0f84285402595a2207417f876f15a61fa43d983430fd21dbc56985d112fa0f6434980b904c2192459f87e90ede2b4c40e802505fe096404084b110fa0b2c0ff821f101604fc49f821715aa12e40328895006a1c92429c461087d19263f4881d05fe09842e888650c911fa61308aa50c910d66250835887372b3c0dd839a8f7f1c6416943d990760f623c5c1b70e4d18663b887328af7118425b448b90322a1c50c89ee87331f242e787e686cb0804429848a82071284392407d80fa040a1adc2030d6200d40e84241972a16f20b7c5010c3204ac102415b918e0d0c252807f01020dac1b288df11ba291c51a8a170af60a0c4008399072e0e540408a3b149212940f38a1f0e261e2c56787e90d6e2b443dc8443144e0d6c4df816f14a61efc0ad821713ba0df427184fb0bd60904151823308ba2b4c14e84a2943f079c14188010102291c51d8a49094a28d446e88df06861a442c488e90f9e125420484bd143e10fc21c84f108c20bfc04b8ad306fe25f447085210f7a28823dcc2830a1e1ee40e84a21893a2b4250fc507144e022452982168af720041cc83950dfe1e0456781e704f2099413580bb01720a7414885090466117421f8441144e15ec1ad4a17851a112456a4a018f022b724fdc82b09c6250a1d8c3b5076124060c18900930326041ba4359897e0d62235c4bf08d505163ac81450ea122e62e7897d0a01197e32f8ad08df702ac27186fa86a3286c1a846f5959e1514373834e8c1322e437a860893d72b542f0873c86272b4c36587bd05460c4a2adc55b0f8a) (ReplayFast.packedGroup 6 0x1cfa522cad300ba292a4d1ca45172a268a3adc60b0eb5291e3478e5c90b3032c42c49b99a2a26e22ffc46108be17fa425c83f11a2212a4d1c111134506ae4ad8a45040a1fec0d585be948b04445754665968e1992521c3c114c62c2a520c295020209ba51ec70f154a188a51dc5bb035128c654689ca94572c5448949698c96285a41ace15106922165828b3890ff0724571466594ea2d5c70a84710cc920d646c89688ccb38ac58a8e590cc9206e56a83dd10350e46085810907210afe55282bf110a21fc41a4885954a250c4a088851069124e25f83e90925116633481b8860b11647768304807f00fc3584a258196034442cc0d710b1288602e8d82943f231c52b45a9959e1b9c2d44a1790be245a11fc23f149d280e4ba83b68fa302043e843a19a3e34840e783a1039528060dd804100c127fe4708d450b45239e56a845f096d158e70a88e687231e942b1438f818202b436b838e87170e2c5a5839085b7129c53182da85d7385c17546d5821217aa05ecad3017a03141e086d515a1100e54184028fcf2a0c3f344e589421392458c9790b9e1f144ec46958fe61a523aac75712ba22c43aa46178a0e185a4b5c9ff15a103de07b896a852704541498cf8926b342c49a496996ae245c4b48e2a93fb09dc13749e189c61fb410049dd8b6e256c52249d185fa133227ec1f509f917e63ab824b0bf118ce35186328faf00d41014115822a2c6c3eb89fd0ae518ae5818b468b6b03ac07a85b50c56133a4e5c4a714c6123a4e3c7fb151d26fe11f893e80c72b3c024829b00c526e63f88b1a887b1fc4581432b887a0caa4d5c80107c912464bc8490932301741374957932a266c25f833f085525263ff89530c0517de3b885f6927f3564581493d8f861d42118c23116361f5c4fe8b5a926b239468a87d7052633e45ad46bd8ec61af216fc8e505bd245e7228a7e9227391455d46559c8a195246cc9131c61193e46c864e91cf236471842e19af20b823d3cd7915dd0b061608d508e730b046a9400b8582002a05bc0b71aa11c5e05b8d528b4f02dc00542d185a2169a31ec2d10c7916961688d4e822b04542d2456f822a15ba118c2310b49197656f865c8c0b0314302425b84b61ce21e6c7170e2a0f32394c8e715a90d76057835c871f03141c74699954a1ca21dcc699077111362268ad487cf245c56742c5858a2b52120c24115a10d6619f8358876329bc3d3402987ce00a2144c28907611bee05686fa8a631c7429848398f9e166c083861e8dab20e436a490d95a625f406f490784660e32478c69b100a12e22ecc83f11a21762243c27b090d2396118856e8d1b25344ab82350d1a15c2470cd590b760d423eec22b159e342c68a87dd146635646b248d7858235140058d510c890eb656786a3159e1f241d643d784ee0f5a22ecad5092e117224dc4b5093501e6009807880e701cc10148b184962b3a453c081094a22960f588e0914719f43a84899810223820a8c4bd00a104c609881510ead20263f5813c872f0e5c486445d88ba202421f474195a217ac2de88010e8121965678a1d079919e602286788e670c3c3a646e986be077439942bd8dd22b3a0d2caa50579052e2e78aa5034904de09b814b07ea04ca430c97909ed1de619f877890b7033406487c30cfe04ea34ec7930d39208605a882090b3298c4ca8937040a2e543d744e98e021e7427448498e021f14365465d8402197450047e78cfe1c823c2c4a50dbf0fa424a468f962a2afc4b4868e8d5702040344679878a0e221ddc7cd0cf20eea2e4c5c90b261f9a333ca8b14b5181e3fd839d0c0d1986569835f06e228742a486dc8ba30fa40f381588a7b198436f43b98cf20ee20acc33f02b114ae3278e0b11b10e860ea83a0889b11343c244df8a16114e0ff85e1006626720f2c1e50a79112e42089f087df2b4c16e83ee87b70f6c2b843ef85f60c7a149cacf1a161774313427391ae1294247426b852609ca130c44b08a62b8212fc97d113109664ad84de843f0bd45a241b1894e298c4b3405d8cce017418d4155909218f202ec66709e2289c02e83ef08110176541825904be09ac3e2866715a22b542788a27154a00944ca80df12fe02e41308acf13d60ba422f821f129205540d88a030d02017449283c10eb2051446787a70db606d429543ef87de19fc541825904be09ac3e2866715a200944ca80b904c2174443b84c7028a216c4ca821f1292280c46e83c10e261aac42c88fa90b727a44f5850b08c20004389892890b31fec1a0452b8a5616f240bc149056d176e261833f0bb5199e56a86668ca3205c478464f8c9e19444b48e2e8fdf1ed45718a7b0ac11d6e4b789028e9f2b4c2a88a1d0d46181438941fb85062b2401a81fa8e970b24359460595a625f440a868d0c090e260ff831507111ba650e89d08d2f2b5422f89e88ae704542b944d9886a13320a7c7a50b0e29cc0a7409b8136072a0eec8a51146077426c869689a32b444ad883b09a11af656887610a4a1af2268cad109a21f641af86bd95d6204a35ac18712751ace011801d0ef116fe3fd89f70d79090612085ac8a6b16fc4538535048107ee6b683a703f61aca04dc09b01420e4a33dcb2315a5189e68a8b1a8c4302bc31382008bf708d451245ed84660dba2bfc0770be91446465862082e707d4434416782ce05cc25d44b1851e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c2a3803d08be2b4c14a80cb067e117c56984610e02119c02f899b104a21243e2831d172a102a02fc4a512cd00f601e8547007a0a5402f8cf914160cfc065834d08ce266c18e405f807a0a5402f80cb1e31017e03183dd1336017c19f8e690fe200f4744829508ea31d42b781150e2e23842d385bb1ab2191c3808e590aa221243e2831d1a1a2e542b98eed08162c144128d61112206a415883ce8197298c585854d10920f0436084c080c70cfc0318995087e2834223831c80c712944b3405f807a0a54025881915160e1c360805f13360f7456384bb091621ec509824b0cee08142df82b5140e242c47e890280bf00f40d284a512cd00f603184751cd2388c5698c750ade169c2dd8d590c8e3a2472c82950fe200f406580c9019a042c086810912d6327c02f87a31416068447884b91a1a03c477682c51a2a3b1c7058b1b0e2e2384326865308e2195c31f81b114ea2d5c73881b680bf00f40318e89052a33e402f803d0212044419f8ad313a610640d585bd10021a4c3e8434d867e129424641b79d060bd43d88a431e3106c63f88c750ade345458d81a91ac20d143418b0480bf0f747638c750ade045438b88e10192032c4b580030fe20cfc23a8e6915a6169c2dd8d590c8e1c0472c804b0f8a14fc2a28d0d0ae62c146b081a9056214ac23886570c7e06c478c8a63161611ec23f8a83078209ec33e83cb0eb2166c3b3838d0d6e0df40d7805f10c506c623a8e691c463964776860d0f6100f619f803d141606c44cd83dd063906c619f8ad3036219ac5058849058a1294435848c807b018c7348c750ade169c2dd8d590c8e0a5467c81150e2e23840db83dd1d8e0fd41f9899b067e11d47118ad30e023a2472c85cf10921f1418e86c1141a281c5028b950876160c20582ff05fa17847058005152a01dc326865308e2195c31f803d14c62a9423d81b904f6250c43986b7121100f65698e0b1dda11d47118e591e321ec417a8e831ce22d5c53a8b1f14422c9401e871f03361ee20dbcad313a621240db82c5126d06de19f84a5091901be04780e680c70cfc1a683f507e60f744cd8295147a3c645458ad30e023a2476a804b166e21242cc816905a63434423896b00c606dc0dd88ab00de22c408384d280df31d42b787f11a2a2c6c38b88e10f8a3b1c7118ad30b4e16ec6ac86470e02396427c831d061a282c514800519f23bb42f082030ae6382c0378b050c9a32246b086530ad206a433243878e0216443b185f8869b28f419f84a509190c7642487010f8a0f8215fc8bf10c10a5656a833f097e1e1212cc5cf125d06fe3ce87bb0ebe18420d2c83b0d2a06fc4cf81a4837f1c045318aa5120906ae08886d4832f18bc30d40438086174456a414f954a0f044a040438b86065c424814f0a9a2b44021896307221a340d58ad1029e20ec0cb854d00861a344b18b67069a21243e2870115aa0e442c387a507ba0b1422388530dba0c4c06b86590a661cfa0d5c6c1037d053e0cb884915a2010c4b1839115a62b540498701058a053c10280050d8206fc22f841d09c606ac51389d314520fd418e85e10292062c38f86b0843f08d44f04197832e010c2f18414837f266429e419795a6061e14a827b00ba07d4137415f8ff627220a1ca830625010e2e1804280e7012c34086d1035d010e56880431076256c03987010f8a2b542a68b670a8e050c4cd86d70b261b1c292813d101e17fc21f8a0d0d79050e0218ad10e021f143d28143030e01cc6ac85bb00861544686800b0c8e2b4441d895b0ae21c042a686b51cd2151c42486c11dda057c3e287a502863c6474484751cb22a3425d830d158e1a042df8891050a282c67c82710fe222b438b88e11c1619341e781a91ac20a6c5088b04830f079c208415f8f8a01cc3808ad50f4a2b440218143067e0f742428447151a214c278855a8287118c445883b12b62a9412c84e1057e057c3cd407395a2010c41d895b067e0f6c391406380961a0436883e680871c042e180431336265419f874c80872b4c56a8a4502861f14568845f12b6065c0218a27140a2e5450389d314520fd417f85e113463a242c189dd128601741048849067e07e43cb840b0e06001454a803d0da6152c54983c2808729145698ad50f8a2b444248197037e017423a8a4515a22b4c56a895b0f4a1dac2be8849032e268c27181871cd23964065896b1c4635642dd814319f222b42d386471c161514138871711c2193432984710cae106417f80831a1a1fc47638eed009620a4284804319122d6c5828d61147629d45ab8e711d060bb419f81f90ef63a24541821e807b07e478c8d590b7633e445685a70c8e2b4c70587f11d8e388c19f84751cb23434138871711c21934329847100e600f4031407399122d6c5828d61147629d45ab86630c7e210c17a8e831ce239a4134838708dd018e03180728b0725fc3ad440b840a0c3451887ae837f0cfc0f383e082871f14568845f12b60cfc42481970f4a012c50581430cd606843e085830d9206fc49b840b04ba0f844cd874c87c31b6c2df83e11395065e1ee876e828703c429c8a0b03421a9c2c18b07032e16fc0a1404395a6117c02583c507de2b444ad833f13460bfc12b81e70085160e08589a30f0615f42714143827a0814363858302861e0a0cbc66b0f4a266c36b84b70afa0bfc3a381971352) (ReplayFast.packedGroup 6 0x25f42db8822804f00f456a83c915a2020c22f80270d8a25344a983dd086e21bc27883c305f6289c19282630f9e01dc5418707118e25540798ad112a61fe43f6860307ca0d641d7819081e71c44186407795aa2b4401389a10d89009e01e8ad503ce009c1f983f50a1609e41324027807a2b540f382630f9e0f2407987070d962b44041873d09e20bec5138027126e19ac4ca80031326200425289bb026e1de2013cad509e20a4414e833f0796128413e8497082e04443fa823300fa0ef4207836b00ee27ac09c8133020623fc0d18193004e14ba088c33f15aa0f2c250827d0bd903ce01e8ad503ce020c22f8111007a2b5404181e705f603cc1fa89ba8223095c25b83f3137503ce19f874c81072b4456a80830d8a0f741e1803d03ce098c3e78ad101062b4c1e481110e0e2034365897d12a603ca088cad515a2020c4d086c481e709cc29d408395a62b4401e83c9010620ec4be827303ce098c3e7811115061c1c0a180f30619044656a81e707cd03ce230811081072b4c568803d07920bfc0f382630f9e11045418707101a1b2c151897d04e612741b88a130a9a107401e8ad504c61f3c1b98ad101e60f243838a8305220a7419f83dd094209f424b83cb08ba08cc3fa85ed044a0db440087b501061d641a4867d06c1110656a81e707cd10765058936882f2b541ee845c87cf105c1f983f50a160f9a20bc33f0e99102e4138bab07310fc605d82fd13390fb64bc89d8851725e445f828a87b711b41ed43e7807a21e20cbc9f513e6065c3c743e18d9609e427743db853a2aa215cc2b90409065e2c68196879f2b540fb81f913d60fcc26f43c983ea201a1c6c82b0a510e1e0fb826286ef1fc431341678fe2059a1a2cec906890c467108ad30ca60c4432742f385e61a1a1a6c9190d0d0d1648c8eda866b169c323400b8016191a18ec5a70c890b7e78c868a85a33c6425442bf9e3218ea13ac6510401010e26d804284e7202c56941f38a6a2b420f8c8d304e507ae061860480770bf401d413783d604da0c3c18705a106fe2eb86fa818303042984187822a16920b3c2df1635057e360815f040904be2388662824f012c031411792a60afa021c1af06ee1a043e78856807b0094080803d0536261a01ec02512f2018c021803c80c7173c1ba4025804a2b541f487c5063a2b44031811715a604bc568802500c61f1408b8ad3063a20ec4be8371067e266c1af8b0702ce2a340f389ca822f009456a83dd14e60cfc5bf84a707e60fd428581090b9e0c744cd818708a6212400681f904d22c9437889cb0a3e166c41c837912fe06fc19a836f140a25da031cad10f8a2b5401283dd063a266c093802515aa0fcc1fa850b07ba173c18e899b030e114c00681f90de22b441a587c50e02018c08b412795a625f441d880b06e2049c097c849146622e2093c6c108b20d7a08bc109037201d44f985f50b361cbc4bf81be80c70d2c398812f0b65017e541831313c624da012c31b004a017c569897d01be292a02fc02500be07cc0f8869680bf017c012cad10e1e2b5420c802510922a0c1a6843f070e2b54568870f15060d3401285cf087e110c25b841903ce2a94289833f063a212442c8a6316161f144ca805d13a6225449b827b068a0a34137829d052208cc09389250c2a18740b7859b022e0e342f5847900c5049e14e82910466250c08f83c7100217b423c849910622c5c13a87f50602049c41c4387944e2b4c1c38936804b0f240128a4a87930f245688ad5058a111c42987011506156a1e5c441089e10fa1e4c9a115a909f622284ad076a09f21acc32506b109d6157827487870ba456843b1901e228415a413d827a13521ccc69307b1055e7058ad115a638842d081568723166c1cc438792fa202a1a6c46108be156a152c3c90549042654e8108851b1124146431d808600f214ac33f090904ee33a813a843f087c569424b92de253c4a14223844a159209ac3f10269087e1af8a890409052e7108ad30c96052a0e0c7c50c4106fe48181c10c3d06de35d8726836335bc3b88d6c8357008c01080f6834b035406b896a8037006400d80f682972d5c1888834822312dc5148437133616fa086c94915a1042e4a686bf040100f60f3803c821325641d840f9822204242f840f18122036e111863c81970cfc1be838c810f252c4554063900217b201ec03d15a1017e02e86ae807b2b5401e806300be130c0a5841080c72b4c0c3805f80be151c01e805f0a260cfc23386bf109215344a686c104021b5c29e405f807a1ffc569845f12a6032c01e829515a6017c289833f08ce3b1c78c8c750ade024c67c81150e2e23843f8845f1c46169c6ac85bb0c8e1ffc53984f91daa018c4cd83f50f5e3a24424894d063a1b04102896b141a14f44f289c11dda001410f85e10292382c2a5818b0c9a34343588573010e2c145108ab480c72b4c4e9806301b6253436b831c8197044408480f10be1017e545803d15a6117c38087ff14e6012c4a988bf07da017c0858111021a042445881bf008a018c4cd83dd0a12212c15981bd0b361d543b280cb140e28a41ab874280bf00f41f6804b08be2a2c1c386c100be266c1ee884b0a7a243c20b40f18c0228a2065cadb01f221c2031c41913a603f202fc95308320afa01ec03d00c62d9c02f4063807a061c569405f81be1aba01ec03d08be)) (q (ReplayFast.packedGroup 6 0x1f34568851508d20cfc72c845d1cd22b54744867f04fe0b6c76a808f18ea256c12380cf1272213c24940cf804e2b3c568833f04fe038c711867f09f21f3423a8ec7141619ac06780e315a62b541f481ad03f207dc39440cf9daa033c2208c89016a0f5c3cb85a9025a081435682b7082e1b5c4eb8854819f382c53a8d0b0b7635640058ad112d62d5c309828b0586194c15882ad11c2360c2128797090a31d2047c47512d6009c0718e231c16342c2dd8d590016109406789ff0c9a194c2798ad309f20cfc7638ad50cd62b44145861316ae29d422081e71912023c24544938dae197216dca0b0cd62b3c1f482db12ae271c36d81b9100a15144e785c489170114284831a88832b3c33f8a0b1a1624d421189ff163e360c3cb85a9040a113c15b427f8f9a19ac365844115be265c13f44858a7204b21e7c4751a1616ec6ac800b159e24d421189ff0c9a193c279828b03ce10643098a4d079d11a622e86c515a111764d08ad4888329343658a8d16d510c6327845c87730f9c515844086b339a423a8af086032b3c1dc8707046e131c0648155060210c446184e30ebe1d940da8a150d861b343f58ae3040a18d4234433d867a27441ac4431959e10c427187070f9a230c0aa86f51011021e2bb808688f7282c39b8515105911e656980c9143a23ba0aac7cd10ed021e6448b03010e0552238ca8315a6287411b8a4d11dd11a629b856a88c709dc4c8858888bb13cc41a844088b3107404840258cfe00945ba86a8801329f40044453959e1f0c33f8a1d0e4224a440a83cc836f25ec0db8200889f266c4ca874c888b1afc0c944418c260a2a21fc17d10fd10f64908306886f237c432414d959e1f0c5698a1d029910961bb87388847100439c423f910a08fc49f87a6883b06ac00d8ac888332a34541841085f3184c1cb85b905f1105e26e8ace881f0bac52343e18e0a108a17cce5915fd0bc623a83e085170bd417c868505be0a2c173418785e2061c0d1851b0351102e0d488f503450a2e4908307057d04f619f84928193032409e40cd819a035c14543778ade0ddc0674401926a23944dc42d19dce0b42183cee7060d0fc670b88d885bf3bb416f43ed9dda159a161c2c30cad0f9e32a865687c3195433143db8d1e244a09cc13915a9055621e815486230ac418843d594b229dc52b42a98b620aa457c43cf92d62d5a0c1c54b0305059e0b380ce879739a423a861283272b3c3e185c9032504de3f38887026d0f2626c8ad4848f2b4450587f30a85084e0d5801b130a091c2558213041e05044d9413d81aa1c1c09e43c38cfe287437043bb853a128a1d7c49909661b7a11bc707150608dc406413d8cfe1f3409e40c5818a231446d439788ea2aba1c9c0df0e110e1e50d846886e71dc43f1436d93f22b021b3ca050c110d863e1867f143a05aa189c09319f10c364bc8768848f006c12389848613236c22583c084c329d44b4826116ad0c0656787cd0cfe0f542a2816a859f163c21242cd83d2078416942038076080a165cacf0dee2bea149ce2314e909f638e83ba84e72d5c50b81ab00362b2452742619a8a06ac00d81a515922bcc315414d829a17243a742558356069457941b7846a162a0d1c1a9137e0b820c9c3ad10c906465678a1d103d05ce5678675059d050e56887ff1416197a09cc50704c210fa09bc995143a1f345418ad8826713e41a64111941633e2085c3e902b1040e13b826481c72b3c33f8a1d0aa21f341ea40d3959e152437740cf8ade0a4a041ca670e0e2a0c50f403d859a21f2014c1570c25009e01e8027019e009c4cd8029007a2b541e483dd07e60fd4021850b040e00cc1f8808315a62b444be810b04e61b0429e408387c207a42bc405f84961ed2021c3f307ea020a013cad105d200f4568827b02e600a4069870712a6009c1e78a5f09e2098c50687cf0e221b2c49b4027805200f40138ad101a6231c13d81730e0e254c569897d0aa609cc2bc84ef0086017a069c03d004e2b4456a802904f6034c47383cf14be13c417d826304ca259c50689530a16129c3ff8b0d137a05240998193031d034e01e827b15a200a4569895303ce09942a988cb0e99010e56a827b02e6206c223843f01c6025c5948255064900a6021803d0052033e56a83f307ea0dfc1e788b715a5010e014841915a900a60148ad0807f0fcc1fa837e805300a401e8ad507e60fd40f3837e80530cfc01e802704f613b40b98111026e02e42e9831b15061c1c4ca802907b6033c531889515aa239c34b83cf09e20a3422f8387152e125422187cf09320abc3fa8233061a0ef41f68393162e0b6418483010b360f4c200803f0085033e05d833f04f6128427282cb028500a6013803d02220c6c4ca813701720cfc13d84bd096a120c23c8263152e00a45318ad50d2e13c414689d3088617b411987f510020dac4c980cf02922cac0c9813280530cfc13d870b02860b2c28581390052040c0c980d30e4d050e385833f028504de01e811104f60f3c1324111807a009c13d817315a604dc4be85d304e60644569803d12fa09cc13d8173151a0c6c241870704c61f3c36581110625064618d87070816064405d833f04f612841cb84e5036e0b2c1b3419183ce098c3e7805f8d96017a0a1c3670f161de209bc03d07ad04464298ad5088e017a079c74b0405020e285852680ef) (q (ReplayFast.packedGroup 6 0x2262035c06b0415044e1ca83b301022b4441d8279016a044c1df83d301ea0d8c454803712b6090207ac113076603d20dacaa50b9e0f620d6c39915a1064e232883b0f66173c1a183990cdd0646552882082f306c42824171822a1dfc0058d4482df0cd418e85bb1a8a02da0a5c447106d04ce0dc8081050d04265ab8aff021101b67638e210296184c17a87f715fe39b42d5834502660b7c03682e682db0b6c228412985ea0d64094415f87e22d5c175840f02130bc41cb810882ab2c0470583da8273217c1f3412d9076253c42841098c7e0bd4342892105be0422094cae7060e1f941f68ee5060a0b9a084c307057e0b9a076cad30aa225f45a78960819f18bc15c40c995a625f456785510cf62234407882b15a60dc40c8816e811f0d2c0ef4083873e0e82036c2bf09f20c1a030cb5b047d009e2e989228017009c00580610e0e188a013c415004e2b3c59b800a80bf2b3c5698a1d1076173c2a883ad07b2097c4b281eb10ba0d72005cad500162b440138acf09fa28cc02f8a250106023c0138acf0106104c02f800b15aa22ec2e78ad109fa2894146827b067e074c0fa84c3139601b4030805d04de0a6414780c9159e1f2419f8207108227c4352882f0a9614241a78037112a03b416a8631019d03261e085df125e22bc04084a50bfa00ec2ed84fb1699023e5698a1d0cd9020e56a800b00be23a4204405f882a002a01fc7cf04d900963a681e7007d002e0968a83004e2b3c33f870704f60184568800b016a099c43b8145004a173c02f8a83058a265453188b30c66237c46e84e307821c4c5a485410e56160202fcad3017a26544598633086d00963838027159e2b5413d80b504ce0fec2cd8ad1135a07dc0fc84830cf2023a005c12d15061c1c0308ad1004e2b3c0aa84c7132a298c52b88dd0016173c1c380250c66042450a84e300bd002e0138d0b191204b456784c715a22a0c56a8471132a018438382c514c6295c46e88c319f22d6c0418e5909f2382c2dd8d590016108c49a89ff0c9a3b1c064823712d61f3433f84751cd23a246c188e90272274c44a864f0db61c6c279854515da18fc527883507960bd41a6815f1c4620ec50e82a30252171445e8119125a16f20afce5915aa11d473487f715fe39b42d58345060e0fb416b83051dca1f942e88ed4825b009c567815f15aa2b440968171008a05b20b8cad302e211ba0b6c0b502d905c650e883b021219fc38087c3151a226c2b0814502f2203c3b2875f040a198427589f306cd05b618d808103ce11f2096c4f902be009c567841315a2042403087010f862b542e7872d19f20a3419f85bb1ab239a47058e891a1632240a68387109224d42118b5b058a27fc763816d1cb205c40c98e23035a06a453a83cf1daa11ac1f48455025906b619f8aed1a3e34840e7883d08de129403f81d5076615920c9cacf107628740c9897d0aa20d7c480889e82e32c1c1f087bd09c629ec12586ea82db2b3c1c38701129a138c1258a790d4a2dd42748a150fdd057e56a833f03ce15e405c80bb094a269209ccd83004e342c58f83d711c202d46448422826f057c56a413592fa1732030c06115aa1054552848700da02ec2fe40cf9072241a054c4a503ce269a045ced509f20a2a037c1e90f2a15e2030cad115aa01bc51c8061147e1744045408f804e11c4567408b95a6009c567836d08f101860308027166e2b3a030cad500de2a944748a39051a09ec0138acf067e19fc04784cd05c612fc17e82fb064a2ca41bf83af0f9e04d442b859b10661a24065839501520c2c1818035039a01840458138811f2b54162806f154a23a45688a2509f23b540138acf0cfe11d4734808f058a3b1c7058d0b0b763564005806f154a360c2028a39147e1c1c5318a9f153209ec67c8ad11d12274c44a81e70ee626b42e98c8901921bb40d68155126a108c5ad896b0e3606d44ff8aed163e293c3278563058618fc34280cf1cb220d41e582f512420c1c1f682e7060a3b943f285ab1cda2bfc20787f702e2388c09b8c74819f2b443ff810d1562138a037c06f067e009c56786730ec219a456a8ad113f20c043c687950eb209fc54681e7052a272c0dc406f80de174456a406f84a2009c19e8027159e19fc1288ad1055a2dec3c687950f2e104c03785d91516165c100898f0eba138c2a0406f95aa0c6c1f983f503ce01bc0478ad5058a0ab47348251153a2a8c0f3828d0b76356467c80271a162b3c644893508462d6c4ff82b30352033c57687651a3e34840e7816d08de075411142b3804e32243cb82bd1c4621245678aa30f2a1e3454e8b7b1d8e13e476a8e0b15a23a2453a83cf1cb229cc3ff82b30832158439887b505b606e219ecad306021e5c2298a8d08dd0c0656a81e70af202ec021831a85b725bc0ad42ad95aa0c6c1f983f50a160f5a13fc99b063509464cd831a811f009c567808f0dc62c1a0afc45513d1023e0af808f15aa01b455281f5067e130c2bc80bb0a12129424a415f882a023e047815f004e2b3c3838763147216344ae415f82be023a0d6c7cd04a1057e5318a9f15322eac5688a0b0cd6009c567899502be14dc0d6827f15aa0cf40138ad115062654180427f898e11ea0d6cad115a620ec1af8661124e16f2047c08f004e2cdc567412d83f207dc4f440cf83ce2c7c6c18a7108321582047c027159e) (ReplayFast.packedGroup 6 0xdfc03780830e26114c33f804f00420b6428b855d12a2166c0a283270ea61e4c02581050d9d013e0e58af3009e27dc479409b80160fcc1fa847706fe26244bd8075040e2692046ca83151a11ba041cd211a3e07540e7806f129625b414c808d010612c2026c67f0f9a013202aca8d0f9e087433f804d8b1a1d4a004ca1b0011009e19f808100161fc45678277039e348468f86f303aa1be44a5896d03ce229c25288cf16a201540a483b507661a4c5688ad5009a002c0f3827716a21294013800b03ce09dc5a888a7002202ec1bf888f00d60282013c09b0172009c4d2409b8bb2113c25281e714a2223c2e7806b0c9207c424788410d3a251450483d514ba0d5a026c7790aca123c24a88e901620484006820701520f040268259013504861f9850b0c4a142432d8558814307c43214055894a02043e8836b014201540e5411381ea248a075c0a10fa102ce252833f06d502660f184a507ea0cfc246409581720322037c3bd05ed019e00880150002142400b873280030fcc21c800b000205fc4674001802e00541f9806f1506050440084b708c22b4447b827b02560044000809500ce1a5c56789950f9a131c33f840313b6026416587c70f0228bc5954099932a2a0c5d58a9f153205ac3388a2d02ba253c4b787aa812b0054064406f80de050404a8099154a0fcc21c84430512002c040827b022613d4098406f82820b241f984b708c22a9421c8443002e005456888f70512002c040827b025600444bc806f0bca2b2c0ed850d02262b3c075814d0262019c4ca817b0f0e02cc02c803502fe2a4202cc3b300b2048407440b3861a02ca037c14110020fcc25b801515a200044ca814312f22a9413e806f098e20ac271818304e9050e567819108be02f20a0c0170022005418b80c880df02d414b806f0e7504c600a80c882570f7c40e4113847a076c258858881ff1e9c52781790c7903ee0068015118103d62e985cf04c903ae2e9879904c9038e3e781970329034e2e985cf04c9032604b80bd0456038c56940a9812e002c4678181094a025c05e822b159e079c5698ad11076032434980d301d6091c2e081f3067e28cc34c897b015103ae05e8279016a03ec4c340a98e9a02a4247899b151a0d82069c1e7017a02d42bc40c9812e2b44505808104f202f405a8ad301d6050c2ab8801067e1f4204bc09715aa02f434885cf094a079c05a89fd053e08ac5678a330f8609ac5698ad1107607bc19f80a90e9a050424789a50226266c54680330a0e1afc50e867f079a05ac06981d0812f2b5405e800b114e09e404288cf094a2b4c0648033006a05fc28481ff0872025c3bc40c980161a440f3827916a2020405a89fd053e28cc135822b01ea2b3c3e181e70ba20cfc50e867f089e106422987910ac205ac12780d30c2d02f656a85d1004b09e40f3802515a625f405e80c900622a0c07f812b02a615341fb81308257079c0648ad312fa03fc012899515060db409580bd0d822b1c4368205098228645098681105605942a68883050a0fdc10083c104be164c4a38a99139a133c0e1817d15c607240a5416595a625f428e837111422b42098c52102620d2207fc7cf0f8a098a064c12b004a265456a827903ce2b4c5678551143a053406481530d82071433a817302ca0ea407f860e838b2b4c0f38279159e15440a68153025608140128acf15a628744ca882482a725f445c85010ba60992064cad3159e28742a88421019220ec568414d8f9e1f24131412b83ce03bc569854712fa1874095837110762b42077c5d30b9e21e2018c2790726201a014c2070d7e079c4be89bb0a1610a42e7891d12f62b4441d85fb067e031c33e8797153a17cc0cb82a113061034247402595aa009456980290aa2002c25281e715aa1f342e4833f143a1d344d281eb119e0fcc1fa8207040205244dd897b071d00960a6833f004900a601481e715aa0cfc3a683f307ea26ea014cd0d094a03bc19f847315aa002c25281e7134a081c3a6899b091e2a34054846715461e3454e879515a625f406f85cf1a8a322447280b70802168c18e8d59032e0db43bf84bb0cfa11d44c684bd038a39a40408279130e0844466829103f224ac49c803113362b4c25d867d046a39647638e890e8a35bc0d4831109e600a404540318c52133c363803102a623ec12687f5000a2b44409844314160d6a0fcc081040e173c4be83b70062164c10086bf0e1a1f42018c6290d8e16d4018819c838b25f440c86b50b32279c4f786670d8e284c0e2843e81df03bc569883b15a103be569897d0b9e250c349833f018e037c00584a503ce020413c87d1119a03bc1ff8ad083ef290443440fd806e03f2077c36b01de01544494087991210043bf88e5016e168c0d482e1136222ac04341f5906a07d45ab41d39a8a074a043cc89010d07d620e8b46836f1df41ae41b38b3206cc28c83e2824b06842e780c310aa06dc5468125083506ce2cc85190df9052e1d88ad082832634244849a826f1ff418c80f9944e0a9a070c14b01c21f6a053c6c1100a081433a85f6814b2b3c37380f9069d01ae04480a5014e2b82033c3eb026d019638c800b01021f1413c84a500d6019c034814104160194124887704ba06ca035c23903b60842033c06700d5077e2ca832f08b5074e3f881a2839b02dc2d18351116a189a0dcc00b03c6)))) (q (q (ReplayFast.packedGroup 6 0x23e0008410811b00044c6406580022ada028c0010e9100f600089a48077000435c40278002123200bc0d101ae04ea000c00115a900460f6822c80131f14100862110aa151c5624001811e002400584a50002005c040801115a6117c0328279067e2b4402e88cf1316261c1dd8149052202bc02880c1007a02340008027002e11d419f800900222b4c032800b094a023c0408ad10e321f1455289311cd239647118a830ba2262c30c82211c16356464488e502de351405b88ab0b9e09e402e80af00a2233c0a480c10076005c38c87c505762a942e7800b09c2079c13c852301c2179c3d087ad069226544fd85af12fe25bc51a8451026500ee63a816713fe193432984f30efe00f4270898705223b5422f83bb03ce3a2467c8995114e1f6c054863d09f23b1c10084e305c218fc556894114ea1a1451a8b57026600ec36087f70fb22d1a046c7190f8a0aec55285cf09c22a0c05888df0b2625143ab897f12de1ddc127808d0f3d02c63ba89fb0402138c3058aad0ea21d5c039824f033a071c3fa403d80a2005c0088ad300ba0cfc552827900ca020404784a5007a148c3374051894a023c040801115a6005c0328279067e2b4402e80af0012002c25280811316005c0088ad300ba000438c87c5154a0cfc0328ad10b9e2a0c27080510d3e1bfc350820911be164c0a789450eae0ba4126847f0a1222bc101405180222b4c0008027002e0024032800b094a023c0408ad115061c642e887c51316186411088ab00ba261c1488ed508be0eec0f3800f126239a47448e0b08ea09e47118e591a8a322447280b71ab205bc67c803d051a229c3ed823109f20ecc76389ff0efe193432984f30c7e1a1405487131a1a2d6c0e98b0314ea07d401d87f7168e085c2af8c7500a2141c59940af8d26256c33740a98412164c2f08757089a093c3fa40978792042a01ec001002e0cfc3e280090e3209e40088ad300ca117c040808f094a2a0c059807f109a020c01e837d0d6e20040018041006a013c0c78a27042a1b040a286810cfe06ba008c017012e0194040808f094a2a9413c8ad10022064a04bcad1015e025c0548027002e2a94005800115061c643e2897d013609e42a6854707822b440da812d12b2174426284c1100619f4102875909ae079c3b68b50815f025c013801700022a0c38c87c512fa026c0da883b12b21f1438c8a8310061ba41b840a980120004013801715061c643e2897d01362a944a287b305fe1324401899511da075c0cb84c104b6151c4418ac6813716343728756812f173c00b408f8a26005e0f384a5002e06e44dd40178012009c0f38879017202ec05e8509002e27aa046c2270fe9020e075836a80eb011448d80e700b609a2013c00b00ea009c3ef88a701cd01d6013800907e60bec473405f95a2282c03a4027817e0322004c27703ce1744069899500022b3c33f800b094a21d40a48b510f96229c54187cd0012009c05a80bb0172142c28480c90bc2046c2bd880113da274c4de8a3714ba21dc0a2876d02d9009e5678001098e09dc0f380d30cfe0cfc00584a510ea0524040808516a2229c1468a8302062b5c4fe8773004e144c2b080b10f7e02242cd824f15a210b4271805f06121784337844d0d260ecc037806b029e081c1c440758a6e101a02ac39d016500ee72c83cb15fe04a2012cc9f193a1ea431b80a680230174486400195a209e400581e700ea179400084c30022015420483f50a12142c0128987007602145a8821b0195015605c808e8023005400885fc800309e40f380f50bca07dc4988113159e099454c8a9f145e28fc0a684cb017602e428484f1144e00040058055119d00060ff85e1000101564bc8149027e1b644e289f913e627d40ad80cf00a901ee0578a0f040101d61f481e102b101564bc82ce80a7012c0e0403d8506051c223803d0d760632027c2830a1e18b201cc019003e008401c403f8f9e1f144da4027927a00fc3a8400f8fe22b3c3f0800b004e013c55281e700a602ec4c3800f094a020406a820f06e60154208400f80a61fc456785dd004e013c56a80bb001a003c00580970bc220a4025864103ce1e5c68f8ad104f21c6c41e87fb00f626dc230857b087628a44cd8177135e0d02029c027009e2a940f3800b00a601d43f88acf094a083c05c8015164a1f844b68d211a3e0d2c38f848f0aba067402a40538fe22b3c2ee800b15aa347c04b850909e205dc467404f894a014c0f38ad514a2013c05d850912cd014e3f88acf0bba2b54027800b1a3e23a404b8219119d013e00980fa804f2b54013804f15a6032400980fb15a220ec063404f83ce1fc456785dd04ee03d4029800b009e023401387d50fc2347c56885df078e25e416280830fc2252c4b685db16a206740264083840a002c19f88cf089e05d409b40538fe22b3c6908d1f0df21bcc013804f15a209dc07a85df12de25fc2e5404f804e02343f88acf001609dc68f88c7117e23244628343009e19fc02987f1159e130c33f84630f9e02340e78d211a3e07543f0896d004200142ae81450106127c4b3809b06e60132041c4630f9e130c16c898d001609dc0378565073e0e2c2cd8753033a2d42029c1cb15e61c7c4fb874d13360fd423b89db0bc2014c0bb843a809f11ac567898d08c61f3c0e78d211a3e07544a5842b091e266c1f983f5093e) (q (ReplayFast.packedGroup 6 0x2f423a8d5909e62b4470585a11076194c32683510b9e1f740d880ec8023382c0558cf900222b5400780c30fbe0114284811a818722b40058d45016e0c7468586270b4619343278e69191211145ad8e23110a29d423a82c30272107409d80bd1ab102ae7348e5908ea13cc19f84a515aa382c05587df008a142408240ab95aa002c05e8d5919f222b46a280b7063a32242e782310b461dfc326864f081603ec5ad80e51a15013e358804e800f3a2400382f502ca033a003c0ab0232001c008803704563222003ce0b000d00de56a83870b9e002c6a28cf9115a02dc141867f02d6168c58f81e7144203fc384819b1ab21dfc56881a90ffe254c6b68d6f03621f644d887771156061c63a83fd0896030c20f86d70e2625ec3db84ff029217a4098818b05522992008c00b1a8a33e445680b715aa342c01b8d0b0016351467c88ad016e003c51986271ab2168c3bf840b0ae6004463a4037991205ac5ad85a3029a003c4424007815604640038e23018e20ec5684007800e02ac56a8a75067e00dc64487df008a1424089403795aa002c05e8d5907960a3404084a502320a0c67c8e691a8a05ac5ad877f006e35144b687e115f204ec3fb8255024100de58180371442079c042810b021227f425e8089042628ac3fb813b036222ac0b18c75027e2b4202cc0c710762b4202bc00b010212943ef815a806f351411f87f702aa11640904011827e2b42003c0ab02320594685816118ea08ac64485cf15a2382c3ff895307b2388c53a80070156046468581610456382c56889530b9e0f647118a75191231d467c800b034e03fc05e8d5901e1001e00382ff00ae144446488c515aa0bec17e800b086a0bfc1418cf90cfe129405e88a7024623ac05a8d590bc2052454680f1137a03fc51380150336062401680370e2a0d72003cad50156342c22f811902c22b4451489530b9e0f64191811903ce0214085841915aa0a3405e808115a20e1c2e782830cfe059442a8007006e19fc56889530ffe1f0c07e85f109ce140c1178561028a0312003c4bd096a1ffc003832d00b1001e09e818f031205245138507137a001c5368a6911d6004443386d716ed03fe510888e81e304546a2877f079639a407f87f702aa04840d581a5083a03c20b0c11915a204fe1fe867f0186112c4bd871304021b5c09f85f2823333e456a800b1a8a396425280bd067e229c14683cb1ab204642e181611a162b44705895b02e2322407283d90462388c3bf81e714ea02d41398b57096a28844b88973055e223a0b0c00b017a35646a28cf9115a02dc0b98161191208c45ad85a302d905ce72c80bd1ab20cfc2528ad11c16256c0b987df008a1424082417399f2002c6a28c8907b208c45ad8e230efe098208ccad5001602f46ac8d4519f231d408a877f01f60a3419f84a51cb20a0c0b9800b017a35646a28cf918ea04543bf80fb1cb226c420e811916ad05ce705883503ce293c5a88153016a288425e888f023202241098b5682e32b4422f87df00920f1402285e101ce0c5c28482dd10020caa072c00b094a0cfc568895b08be02f46ac828d0102351467c88ad016e32241ec82310b461dfc58f81a914420e9c447811301aa069c0cd81df064610cc3dc80e5010505b63bf814c82c30cfc25287df008a14240824119867e0204252828300ba173c33781ad1c160a4a07dc00b1a8a33e445680b718ea04542d18283163e079c20581a91442054c2b981b10fb2223c68588ab02c2061a055c00b1a8a33e445680b70f862b4c50e81031cb2129405e833f079635640558ad3143a19fc40a889b03ce02d2055c16d015a02ac2eb86a5108a2b342a783c302322b440ab836501f631d41a88171035105b64bd816d0cfe1a8c4cc85f3029203d20b6c201041203220b5c935062608c20b2c0a915a9057e3fa823301650186686840119f201820aec8e5016e168c1a8817902cd01865678d0d0fe201820adc8a501cd03ae50e80ea8137026c102415992de24ca0a9c4a50d55014e1aa809f07a2014a01cc1e1007105467348a230c25053e100897b1145048e2528874821f043c09189e6829b3514205405d80ba0252081c1e7012a040c56980c710762b42018c97d0061052e7638345060e032a0a3c2f505da033a0a1c1e1045207c2067ced51d8e13e4067412194560482097ce5908ea04ba0a0c77f027504fe0a480f4827b12d40a8413b968e003c5814137894a020404140f381561cd4296859c807f011c02080f303fd00b6016803f0b3d04ce3ef84a50a120412098c28303762c82004c1310011033e34280ce82631f1404d85c70a41033e21e80ce81f706c43ec821e815f254c057401183b207f40084015817200540f240d588da0eea009c01301f5021613c800b0109032e06a80ca819f0354067412d800210c2071c29b01c504ae00083b88253000414540c584f223ea018c1db0061030e06180c48133000404c412185f20f2a08dc0010635044e000874c8217000423741098016262a082c1e70002123207ac00b119d03ae2a4885a809b0dcc02640d581aa0b9a070cd0d0016235a06bcd0d0016351416040d580020afa014c001005101b6000806c81a7000408440d18002057a045c0010115033e00082de8197000416840c1800204f205fc00105c902f60008414816b000424740b18002269a054c0011341) (ReplayFast.packedGroup 6 0x18fc01d8001159e004c56a8ad308be2b4417f883f00a500ee3a3811f18ea247c1bb83510efe2c7c5278a750fee2bfc090835905ea0d141798307019500de56a83e9094a0004567886f0162016c21a82c6802b0054568800b05060034040859900261f142e784a515aa2a2c2ec833f0106280c46a8143029e081c2a681331301005619f859900261f140008acf0b9e2b4c2488ad508be0034252801505fe027c1b7809d014500562cc80130f8a00042e78ad315a200340058081094a275404185d9151625e4011802101c2382c20287251c460a0c453801d075606ac72c8ad5004a3b1c06b8d451d1213dc32488d5028600b40a78d59015a081c01d80bf00b607fc1f48ed5006e0364134825309e618fc00882f50c262d5c53a8b1f0b460d44138801515f100de00985cf003a2c740d5800d1cb20094763800101ae34340058d451d120ddc2d1877f163e29d406987f7149e1e9c57c81990dfe2ab2014c001159e2b5422f834713d1005637f838c801b00545698013001a15d456840158026003400a8ad10052173c4bc88b109ce1f1454580cd008600dc0058001159e2b5400a845f05fe10ec26d817713bd010e0b4809a806f004c014800d12f2012c031403380160a0c0008acf03c2136c11d86b0805f0004567804915aa117c1f78b7080530004567822a802b004c006811715a100360098ad500022b3c0f3805d04f208ac384826f01de1f3c08d899b07e60fd456889530ffe00a40098ad502360fd41f98001159e0174017801300022b3c56a8ad112a6046c1f4899b03ce09e402e826f0f9e08ac077800d069600542cd803312fa24741ec895f153a224444481e701be038c4fe4033801a0d2c00580150b361c7c00080e11a8a035c686801315aa2b3c1158c890802168c705864d04f201743848d590efe003c0498cf916b6068c3278ad10ffe254c08d83e909f23b540f3826f0f9e03bc73480251d8e3a247118a7500660bfc219804f003a06ac1d2812b0fee050457c811f0c522814503897f02b100ce0058d450002035c686801315aa2b3c1158c890802168c13c805d0e1235643bf800f0346388c53a81e706960234006801501c21934327845f09f23b54137829d052239a40128ec71d1210ec2268449074601bc4c2812b0fee05040ef83290706042a017c5e103fe00cc4ce402995a60324081883b12fa0cfc48e8029002a2a743ca87970e5e166c363854d03ba17ec08686390b5a03e43e9401395aa004c0f388790176142408d402581522b52000c00115a100461ee802e80030094000800b15aa004452880130ba602ec4bc85090fd2177c01688a703fd00be1f480ce804b000401287950e7603d40a4800b03ce09e45a888a70002040456a8025111e00dc4bc878d0f2a2b4410d821d00f200ec06485e1040e00cc01785d9071e012c03d40379466000456a80250f1a1e541fc859b03ce002c2528081037a0324016815a804b000400584a501020424012810115aa223c4538ad112f2190c46888d50fd22a2c1f981b30996041c03a40258202223c0f38ad1043a0282000c0bd0001001e4b989710016023c5a881530aca090c07b400180022b54003802d01320092016c2fb00cd009656a800103ce001c01287950cfe00dc17e85e1062a005420c802c806f2b4456a800103ce001c23180250f2a2a8c54e844d006e079c20c40378ac2079c00b87ff0152002c141833f011e0a340918b51089e0524035876d0eee08945bb402595aa294405c80bb0a12046a00bc00b0506020419f808f16a20a3404684bd0112057a003c00700230254528400180022b5452880bb0086046a000c00115aa025c00340018002001e56980c9001a0d2c3ef83910029000600080070d361f0c0b286f503ce09e400580bd067e2d4407a8419089e0524008818513ee15544e14001800208ac6444001800e0cfc33f87c3000203ac50e85cf0aa2005c115844f026a225a000ce2315aa002c0038093017a356423a833f0102129472c81651d8e3a24000863f034219fc7348d4504f2079c106806916a202d40a48a8d15a2382c42a8a0b019e145427181b70dae0bd43f98247056e184c1a98c75004a08840ae816716ae1dfc53a805d035202bc5b04001806e029473480011cb211d4279800b017a356419f8081094a001c0d0867f02ca3514472816f00b20cfc00580bd010212940268006814b08ac64440599c462b4450582790a2a079c03480b5151a382c42a84e3036e1b5c3f9824706a631d4110815d0c9a194a026c1a10cfe1f0c0758a1d0b9e09e42a881e7035a08345a880b502922a3444d8855102a2204407820101e604d40534037867e02f4003816500160204252869b0cfe1f0c13c86f503ce08345a880b502922b445468a0b0a2a215436b82b7002301340534001800e2b54049800703422b4450589530ffe0f9411a87c30d36029433f81650b0a079c05e833f089e0004092400782ca3b1c74480070c7e030c055801100b2002c6a28cf9115a02dc18e8e0b006e2b540058d450c9a168c1158c8902d500de32780370456322202cc475002202ac56889531c1633e456a8e690016351405e88a700b235640b88e23191204fc0b5803718ea1dfc53a82c3027206ac0d2841d01b62d1a061c1651d8e3a24003863f19f222b40058d45016e0c743e18e6915a6388450e81031cb2))) (q (ReplayFast.packedGroup 6 0x3840058d4501ae09c42d1800303520ac42958e5919f235640108835025e18fc0078a8b0046388c001800b1a8a000406b82710b4606a453a8cf91a1a2b3c6ac8007003a1fda003c00b050600340098ad5051a229c0008acf15a6117c0078e59122e0e5c57f81a5004e0fcc219800716e2016c0f4804702d2173c2cc84af0ea9009e19f84a50209008e17a80ce8037008c56a800500022b3c027800b114e2b4c022830f00e20bec00d40239912008c07f81e7053a0a4410980d28047002c6a28001159e1fc46868cf916b62c0c0068e59004a3a24048840f072e0bd40674021800600046868acf0016351400ec13b16b608ac644401b878a00ba00bcad5086a0bf4028401180022b3c11580251d8e3a24006800101c2002c6a280d704e2168c00181a9056214ac7118e0b14ea396400d8b57025e18fc5698ad50ada35644538cf9094a34346448b5b02761fdc57f839705ea00440148104802b1a0400784a500262a2c21382cd0169000e002800d15aa000456783a715920074001801d0029000e0278283006a110c0fd801715a2004c0028ac9001e043c04080030fb206c4268883b01d21a4c409401795a6117c00b839a802b003c00980210baa23545688015001a020400282ef001e004c1d88a0300a900565698001159e0014564804115aa117c19f800f094a008c0008acf000a2b240098ad508be003419f82ef13ee003c4088a8b010235b46b782450abe1294015833b066e0ccc15a860711f202cc1da87f50aca005405a837500e60b32011c323086a02d41c283810641008600780210bb22b42010c0130342001417789b1074e0804040833f0042003c40884a500262b540008acf15a21fec1d881bf056a0f94569804b0662242422f832306f610d405a4021801e00342528911033e0dac34983e4803b289c0008005074e2b3c0278a0b15a1003e002800b094a00940008d0d1a8a02f419f8d5915a2007464488e5080207343bf80211416079c013899b001e06a4177881701e9003e0078ad5001a002c25280c1000203847058d0d017a35646a28005003a322447281cd0c9a11d47348e59004a3b1c744864f106a13cc1e58146801f0084006800f15a200046868005010a047400e8c89001635140098ad5017a3564200877f004a282c252833f03ce009c4cd80c101ea052415b82ef027615dc63a853901ba060423a8e691cb2038470588e5039a19340d4864f09e60ed41d9808d159e01744c382af052209e405a84bd09f23b5434980811d8e3a24094878907960bfc2f7874102ae200419c8a0106d1008656a800d00161294060800101c2382c68680bd1ab23514002801d191223940e6864d08021dfc23a8e691cb200947638acf1d1233e43f88b5b0346193c279863f00420f2c17a80ce80430004686800d15aa002c05e8d591a8a001400e8c8911ca0734200877f159e1fc467c8b5b03462c0c0078e0b076602042528e5902ae20d45a381e71ade0e9c2af8281009e0354283401d800208ac567401580022b3c25e82a48023004456a400f83ce003404084a5067e0dac03f800500262b540008acf016a0de4042809900ba15fc3eb803d019217844ce4005867e0014349800d026d00160078001159e004c0f384a501020174115810901de261c0028015006d00160058d450002035c686801315aa2b3c1158c890802168c4be80311ab20174214800d01ea05240f380ef0102007458e80050046129472c80251d8e03847448e6908ea0cfc3bc85d10236042c04188011daa266c5468ad11c1606b448e836d0c9a2a743768077032e31d44e180871416085c096401580261e5444e8648801f0004567801315aa00540f380210046007400684a515a6117c510800f05fe020456884e7107e210412b833f0ef2106404f80530ef600fa01bc0050026000456788b10b322a2c1b989cc801f00545698a21006e0004567801315aa117c00284a5010208ac084827908521c24007864911621664538837309222a2c2fc400f8002343400a8ad5159e08ac6448401001635145698a2104f21c246ac877f01ae168c0068e23001e06ac0108023003a129472c80251d8e03847448e6908ea0cfc35985d110022b44705864d0e4a13cc04583cb16ae29d40d481a315f22d6c088811e806f079c0774015803a2c740d58023001600342528e5915aa0094763800101c2035c6a28e89002a39a423a833f0e96382c202803b04e2168c58f864f09e618fc021800d001602f46ac8d45000200ec138877f067e1294568808101061a4c00e883b006e293c3d38af9033207cc63a404395a6388c02b8a7519122d5c03081510fee0bd457f834d06b20d1418380ca806f3a2400e80150046003472c833f0016382c6a2800101ae00ec13885a3163e20d40a882f5004a3b1c23a8e6901c2101432784f30c7e06ac067803700d900ee00080e1001a005419f800b094a1acc705840515a202040418693100202f46ac84751cd2007458e81ab000a008c72c80251d8e035c6868d451d12282c01d805f0aae247c63a835106ee2c7c3bf864f149e13cc41a863f02a20bd41a6814b06b22bfc3fb8e21006e033a01dc00d002a0cfc00584a50d66200404080830d262b4450583e5000203847058405002602f46ac84751cd2008458e81ab000a008c72c80251d8e035c6868d451d12388c39284f30342) (q (ReplayFast.packedGroup 4 0x2b3c569845f15a20c7c48a82ff10c10016007837b001a0cfc00184a515a2282c48a89ab06dd000e007800712ea0014252801315aa00045678ad11076000c358804f1516176440c8011001200041158ace8013018c19f854d12f60054230842f0bfe2ae403288a10cfa002200ac04b00260004567800f000a01cc01982d2802300140008acf0d62003c4ba8ad508ae0cfc00a800f002600040d788e3024d000e0058283000203846a280d704e2168c00181a90562382c327800719f2129401c8d590042005c00985cf191200947638e89001a3964705800101c2002c6a280d704e2168c158864f0ac6007c00c88a701022b442d08ad500223b5427c87df01a61fdc710837d0166039c01681ac802f002c00684a5050600e46ac8d4500022b3c3f88d0d16b62c0c0128ec71d123964705801915a21684007800500261f142cc801b03ce2d4455080171daa13e436380d114e2024200dc0130b9e0034252833f035a01f200bc4a5067e02c2008c4a501822b52003c00101c2002c6a280d704e2168c00181a9056214ac7118ad315aa2b3c67c800d1cb200947638e891c1629d414682830022001c00588a700022b4c56a8acf07d2005c26440079daa13e40038005001612940f082aa800f356401088350fee04bc31f801b004a3b1c744800d0002) (ReplayFast.packedGroup 2 0x180011a1a2b3c0058d45017a35643bf840104563222001c001159e08ac19f84a5001a003c00985cf067e000c0d0838506f60e04002893b000e0024568400d83ce02d2004c33f001e129404089090901001e00985cf001e25e42cc87c50c2a012c2528ad50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800000000800000800000000408000004a010000820240020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800000000800000800000000408000004a010000820240020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800000000800000800000000408000004a010000820240020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 42, 45, 53, 59, 76, 85, 87, 90, 115, 122, 159, 183, 219, 229, 231, 234] 0x4a00800000000800000800000000408000004a010000820240020000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
