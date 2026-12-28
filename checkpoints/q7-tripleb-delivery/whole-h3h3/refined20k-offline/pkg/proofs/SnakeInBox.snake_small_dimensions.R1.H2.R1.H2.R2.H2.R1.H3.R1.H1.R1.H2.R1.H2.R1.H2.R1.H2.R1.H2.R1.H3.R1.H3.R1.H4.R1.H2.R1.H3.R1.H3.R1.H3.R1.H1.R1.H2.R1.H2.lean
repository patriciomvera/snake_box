import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a3144684d)) (.fork (leaf 0xd619431823) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3945a8a5)) (leaf 0x1b62744d81b))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63dc798e3)) (.fork (leaf 0xf21d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe3dc037e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61bc3686b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x120890)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x18620c21803)) (.fork (leaf 0x15623c45883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea15429845) (leaf 0xff5f725e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1a233c48851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb956b236)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xf61cc3583b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf0dda256)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21bc2782f) (leaf 0x142854))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1a22c448889) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10a60d418)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ca1d434865) (leaf 0x138840))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb155b2b4)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe95cb252)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b435865) (leaf 0x140850))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd159b244)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e27c4888f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x131832)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e636c69853)) (.fork (leaf 0xd219c32829) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e88c)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x87)) (.fork (leaf 0x12622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf95eb25a)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021c434851) (leaf 0x146685508))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdedb624c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023c440871)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x110619268)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac31823) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be35c678c7)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc39867) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe6dc6250)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3746689d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xcd593242)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2744888d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1025fd260)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233448851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x128649276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11d80a)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdbdb035e)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xde1ac2784b)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613424)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1b432825) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x14227c4d81f))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43a869) (leaf 0x14a864))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xed5d3254)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d2394718c5)) (.fork (leaf 0xda1942682d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd4da2246)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xea1941a825)) (.fork (leaf 0x19e27c4780f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10760740c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63746d89b)) (.fork (leaf 0x1d21a433849) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x11f88e)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x19224444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x109151) (leaf 0xfc5f13e0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de33c5786f)) (.fork (leaf 0x1e61dc39853) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe0dba372)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de33c5788f)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x10218428821) (leaf 0x1358ba)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 24 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1c61ac33863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfa1d42a835) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1288a0)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61b43584b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x19222424809)) (.fork (leaf 0x15a2744688b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1005f93f0)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234466891)) (.fork (leaf 0xee1a433827) (leaf 0x126645274))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1021f43d86d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12c828)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1de1bc35867) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12581a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xbe15c27847)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10c611266)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1b432825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb355f2bc)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x106a0b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xeb5cf252)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1b43584d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd2d9e33a)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1422741081d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x105e04406)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21c434867) (leaf 0x13d84a))) (.fork (.fork (leaf 0x102139) (leaf 0xc3d802fe)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x6a054)) (.fork (leaf 0x18624c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfb5ef25c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61dc3a873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdfdb836e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3344e88d)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11161b268)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1b434865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee3cc6b8d3)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc33857) (leaf 0x148860))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe7dc8250)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcf597242)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xea1541a815)) (.fork (leaf 0x19a2744680d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1035ff260)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc05792f0)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c460881)) (.fork (leaf 0x2022043f861) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf75e725a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d239464869)) (.fork (leaf 0xfe1bc2782f) (leaf 0x145683504))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdcdb2362)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd219c32863)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10e615428)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c66891)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11b806)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xeedd63aa)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xe21bc35867) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd65a5348)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1622b41882d)) (.fork (leaf 0x14224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10960b414)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f636c6589b)) (.fork (leaf 0x1d21a432849) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc758730c)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x11e23445883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12f8ae)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xf21d439855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe2dbe37a)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c4e89b)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11462126a)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3344684d)) (.fork (leaf 0xd619c31843) (leaf 0x13683c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1622bc568ab)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21d42a835) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe45c1380)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61b435863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xca58d240)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1322240c809)) (.fork (leaf 0x15a2444688b) (leaf 0x151872))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xffdf825e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e2344668c9)) (.fork (leaf 0xd219c31827) (leaf 0x125643484))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xba56d236)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x102a03) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf1ddc256)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac3384f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd95ab248)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x12e25449883) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10ae0e41a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ca1a432845) (leaf 0x11de34270))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xb255d2b8)) (leaf 0x17a2744681d))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea5cd252)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xda1ac3282d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10813f) (leaf 0xd1d9c336)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x105603262)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433849) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc357f23c)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x5702e)) (.fork (leaf 0x18622c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e8ac)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3946686d)) (.fork (leaf 0x1021c428831) (leaf 0x1448d8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdf5b736c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f44087d)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x110e1a268)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca19431845) (leaf 0x1378be))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ba36c668cb)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xe75c7250)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xce595242)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xba1540e815)) (.fork (leaf 0x19a2b44888d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x102dfe260)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbf57723a)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023fc60881)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf5de4258)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x102145) (leaf 0xdc5b1360)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb215c2a853)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10de14426)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ca19422825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb6565234)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e434859) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xee5d5254)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da39471865)) (.fork (leaf 0x10616d) (leaf 0x141852))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd5da4246)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xde19c17827)) (.fork (leaf 0x14224447889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x108e0a264)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1d21c434865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc6d8623e)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x640a813024043084)) (.fork (leaf 0x19226444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfcdf23e2)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1e61cc31833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe25bd24e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1be35c4f897)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x113e2026a)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe619c31823) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc5d8b3)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ea1d432855) (leaf 0x14785e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe65c5250)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x121812)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1308b0)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e234466891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13b846))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbd5732e4)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde1ac2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdb5af24a)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2644a893) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10ce12422)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda19422825) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021e43b859) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12a8a4)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x123896)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xda19416825)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x106e06262)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21a433829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc4d82302)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x72064)) (.fork (leaf 0x13224444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfbdf025c)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1e61d439863) (leaf 0x14968b514))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe05b9370)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17e2bc4f88f)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x111e1c268)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be3446788f)) (.fork (leaf 0xda1a432825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3cc728e3)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xee1cc2b837) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x129822)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21b43584d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x122894)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e2444788b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x103e00260)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a433865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc157b2f4)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x85)) (.fork (leaf 0x2022043c841) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf85e925a)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021c436869) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdd5b3364)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xde1ac33863)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1348b8)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13a844))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb8569236)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3ec798db)) (.fork (leaf 0xfe1ec3983b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12b8a6)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3b472865)) (.fork (leaf 0xe21bc3582f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x124898)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x720dc1a833)) (.fork (leaf 0x16228448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x109e0c416)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc8589310)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12620c09803)) (.fork (leaf 0x15623445883) (leaf 0x150870))) (.fork (.fork (leaf 0xba15429845) (leaf 0xfedf625e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0xea1cc32835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe35bf37c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f636c5d89b)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x114e2226a)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3746684d)) (.fork (leaf 0xe61ac33863) (leaf 0x115623444))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17e2dc578a7)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63dc798d3)) (.fork (leaf 0xf21d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe45c124e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xde1b43584b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc9d8c240)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x12222408809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xff5f73ec)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x125643274))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb9d6c236)) (leaf 0x1be27c4781f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1f61ec3583b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf15db256)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc35867) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd8daa248)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20230440841)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b7))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ae0e264)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e32c4784f)) (.fork (leaf 0xd219422825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb1d5c2b6)) (leaf 0x1ba2744a81d))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23d4798b5)) (.fork (leaf 0xee19c2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe9dcc252)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be35c6789f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x10113f) (leaf 0xd1d9c244)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19e27c4888f) (leaf 0x15587a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1318b2)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21a433865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc2d7e23c)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5602c)) (.fork (leaf 0x14622c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12e82c)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da394668ad)) (.fork (leaf 0x1021c434831) (leaf 0x144858))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdf5b724c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e440879)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x110619430)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xca18c22825) (leaf 0x13783e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1a233c668cb)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc33857) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe6dc638a)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcdd94242)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xde13c1780f)) (.fork (leaf 0x19a2744888d) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1025fd3f8)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11d88a)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14c868))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf55e3258)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e23a472869)) (.fork (leaf 0xde19c2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xdc5b124a)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1a233c2884f)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10de14266)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d432825) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb5d64234)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43a859) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeddd4254)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239471865)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd55a3246)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x12223c46889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1328b4)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d21a433829) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc658523e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x15226444809) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfcdf225c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e61cc31853) (leaf 0x14585a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12781e)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x17e2dc4f897)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11361f26a)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 6 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe619c31843) (leaf 0x11762744c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63cc718b3)) (.fork (leaf 0xea1942a835) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe5dc4250)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61ac3184b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xcbd9031e)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xba1340e80d)) (.fork (leaf 0x19a2744688b) (leaf 0x152874))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x130830)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234466851)) (.fork (leaf 0xd219c23827) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1021f43a86d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1bc3582f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12589a)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x13a2644a893) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10ce12266)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 7 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1d436865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021e43b869) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12a824)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1b43582d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x123816)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14227c1081f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x185703604))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x106605262)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21a433849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc4581300)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x6d05a)) (.fork (leaf 0x18628c41803) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef3dc)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3345686d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe05b924c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3345688d)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11161b434)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(filled h 44 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1a432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f63cc6d8d3)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc33837) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe7dc838e)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b435865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x122814)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbe15c0f817)) (.fork (leaf 0x19a2b44680d) (leaf 0x154878))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1035ff3fc)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a433865) (leaf 0x13c848))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc0d7a2f2)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5)) (.fork (leaf 0x2022043e841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf7de825a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239454869)) (.fork (leaf 0x108a0f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdd5b324a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xda1ac32863)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x134838)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c66851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb7d68236)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x12b826)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xe21bc3584f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x124818)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x109e0c264)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21a432829) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc7d8830e)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11620c05803)) (.fork (leaf 0x13623445883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xfe5f525e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f63d4798b3)) (.fork (leaf 0xea1cc32855) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe35bf24e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be36c4f89b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x114621440)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd619c31823) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722dc5a8b3)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfa1d432855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x128820)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1ac3184b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcad8e240)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x15222414809)) (.fork (leaf 0x19a2444688b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xffdf83ee)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0xde1a433827) (leaf 0x125e44274))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021f43d875) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd9dac248)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea1942a845)) (.fork (leaf 0x1a625c49883) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x133836)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1a432825) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb2d5e2ba)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xeadce252)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1da1b435865) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd259d338)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e27c4788b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x105e04262)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21a433829) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc357f2fc)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x6704e)) (.fork (leaf 0x14624c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfadee25c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3945686d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148689288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdfdb824c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc4087f)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x110e1a432)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de344678c7)) (.fork (leaf 0x1ca19431825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1be36c678cb)) (leaf 0x1ba2844e895))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1dc39857) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10114b) (leaf 0xe75c738c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xced96242)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44e88d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x102dfe3fa)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbfd782ee)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023f460881)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12d82a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23a472869)) (.fork (leaf 0x1de1bc3382f) (leaf 0x145683286))) (.fork (.fork (leaf 0x109145) (leaf 0xdcdb224a)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x20238440861)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615266)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb6d66234)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e42c839) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xee5d53a8)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca38c62865)) (.fork (leaf 0x10a16d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd5da4346)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xee19c1b827)) (.fork (leaf 0x1a224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10960b264)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21e434865) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc758723e)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1922a444809) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12f82e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe2dbe24e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14227c4e89b)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x113e2043e)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da394668c5)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ea1d432835) (leaf 0x1478de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe65c5388)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x121892)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2344580d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x101dfc260)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbdd742e6)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021fc3d877) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf45e1258)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdbdb024a)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1ac2684b)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10d613266)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca1b432845) (leaf 0x139842))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x14227c4d88f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43b839) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xecdd2254)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21b42682d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd45a1246)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x15a29416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x107607262)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1d21e434867) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11f80e)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2102202402803004)) (.fork (leaf 0x15224444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xfbdf03de)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1e61dc39863) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe0dba24c)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be33c4f88f)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x111e1c436)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 24 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be3446784f)) (.fork (leaf 0x1ca1b434865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb0d5a2b2)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc33857) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1298a2)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd0d9a244)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee15c1b817)) (.fork (leaf 0x15e2444788b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x103e003fe)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32849) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11e80c)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7)) (.fork (leaf 0x20220430841) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf8dea25a)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021c436851) (leaf 0x146685286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12689c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf61cc35863)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10fe18268)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb8d6a236)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xf05d9256)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea39462865)) (.fork (leaf 0xe21bc3384f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd7da8248)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1a228448889) (leaf 0x2b3))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10a60d264)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x107169) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x120810)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x14620c11803)) (.fork (leaf 0x13623c45883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xfedf63ea)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xea1cc2a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe3dc024e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da394568a5)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x114e22442)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25a217dc4c505f50c064d981c085ff1d9c4bc42fd97222e9a12acbdb04aa2f7217dc2eb06a10be62eb874a85ef27bc32742f588060bce262848c85e3131c24642a192660a82177c48d13b6124215bc4c5056d0b766be816d1afd0afe4b5888d057d0b664df827e85af1f7c44142d599c60f1467242d3926624dc13c42d1997e333a160cd1902d6346a15ecd9705790afe4b585f70fbe220c50d42a38546368215ec2a31b3d0abe157896885730ae432542bb826604d440342b993da193215ac2d105690ade1fa848c856b1f044b642b38be21722157c395138e0e5a156cd5308c63552155cd8b0a1a3632154c8f109190a9e41889f1105d07ee0fd84f6854b202450988068547366c0b78d9c854324dc4bc429f8e361c640a342918e9e282c3a3427d8db6281436e4279906a20dc4bc42778f9220a213ac453139a1152139c85d028d053e0a7868512d909c614c828684df0c24182814084db054c12487c7105d09ae4b684390882019c22f815084870c34121426992721d12133c1f7050d09661e183bf02a106fe0df8964849b286c48b424b812203aa124c8391066054a123c59510722032122c3f709ed090e18581408483044c08a8150847736f46e641a7834e30ea11cc1a7187108ce0d38c368443069c61a417382e62d5210cc17316a5084e0b98b50840f05cc5a741f582e62d320bbc177168d07ce0bb8b4483db05dc5a141e982ee2d020f2c177167d05e60bc8b2883c705e459341dd82f22c920ecc179164507560bc8b2083a7002c58c41cf83262b120e5c193158507160c98ac08387064c55f41bd81a22a8a0c5c18b152506de0c58a90831f063c5424197831e2a0a0bdca75032e05ec53341b3832e298a0d8c9650dc627c437041af8cc619944bc41a7985e000461841918ea61d543ab875902a6061e424884d12f1060e0de896482fb0dcc1df82db077105e658e815d163d05de59d8b3d02cb1a3c0b2896482eb2cac4d78b2c82e72d240b48b4a81e72c2458389a915bd034e0798af28017002c5818af302e6002c0bf81931606034c55a8ac515ae002c0c980d11606034c5828aeb15da2b7c5698ac3034e2aca0b9cac9134e2b2a069caf315562674556400b835e034c0c98ac702fe2ae40c88aa903162a640bb817502f205f40c181730016372c6e48a288017002c51b417382e629120c1c183149d05f60be8a5c82f305e4536417582ea29f20bbc1871515034e0c9817f01a2062c0c78adb15ba2b2c5628ab5156e2ab45528a93150a06c40bd817714ca299c5308a5501a6294a0d8ca750c6e29c20d7c19302fe03445778af115be067456b8ac5156e069e5518a9b132e2a720cecadf1592268c5654197832e29440aa8a52832f05dc52a41939576059c55e417f81a2064455340d18326065c0bf817b02ee29dc53c8a7114ca299c5308a5501a2294a0cbc18f150d064e0c58a94832306440c78187151106460c58a96831f29fc0018a8083172a340ac8a8e830f05d40bf8a7a82eb05e40ba8a6a82f305f40bc8a5a82fb060c0be8a4c8307060c0c38dc91b8e289a0c3c00b1469060e0b98a4282ff05d40bd8a6882eb05e40ba8a5882f305f40bc8a4a82fb05f40bf8dc71b8a28920bfc00b146505f60b98a4082f705d40bb8a5682eb05e40ba8a4882f305e40bd8dc51b86288a0bdc00b146105e60b98a3e82ef05d4523817702f237046df8a1e82f3002c516417782e628ea0bac17502ee370c6e08a2082ef002c5174175947a05ce4af8a388017256c51540098012279c005417180122794005416f8012278c005416d80122784005416b8012275c00540078012270c0054005800a26240034169800a261c0034167800a26140034003800a260c003400180022604001415d800225fc0014159800225f40014155800225ec001415392c225744ba415192be256c4b9414792ba25844b8414192b6257c4b7413d8016255400441378fb6001a09ac7d9000d04ce3eb800682631f54003412f8fa6001a092c7d1000d047e3e78006823b1f34003410f8d42001a086c69d000d042634b8006820f1a5400341058d26001a081c5ef000d03ee2f4800681db171400140e18b82001a06fc5bf000d036e2dd800681b316dc00340d78b6a001a06ac5b3000d034e2bd800281a315e400140cf800e15d400240bb800e15cc00240b7800e15bc00240b5800615ac00040b38006159c00040b18006158c00040af8012156400540ad8aa60022055c533001102a62978008814f137400440a587da0022051c3eb001102861808004813f0bec002409985ee0012042c2ef000901fe160800080fb0afc000407b857a000203cc2b9000101de15b800080eb0ad4000407385660002038c2a9001101be153800880db05fc002406b82fa0012034c17b0009019e0bc800480cb05dc002406382ea0012030c1730009017e0b8800480bb05bc002405b82da001202cc1370001015e09a8000809b02dc002404b816a0012024c0af000901160548004808301ec000403f80e6000201cc069000900ae033800480530194002402780ba0012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x84c64341a79802069a205cc03034d10065ec8bec87ef2f5c5f643f397b22fba1f8cbaf1785002e0058b9e8433002c5ce41f395ee07920bdc1f302f62b420f9cacd15c9073e6d181ce83c7368c6d440c181822e1a0dbc0c11709002e060800b1711062e0db8b6c81830fc40f1821903e603040c58b3687e306dc5b84381836e2dba0e7cda7039d0a8e6cc82a285573624155436d9b0e0e0216ecd6b05b90d8e6b482dc86ab35941aa42399a1608e2119cd0904650b0668382c106c6344a160c2c11a3d084e6258212841f31241074207988e081a0f6cc4303d9069e60881a683d3303c0f441d9981a07620e1cc0903850da65e48367976a0d965d2835f971e0d765bd81f583aa2d9a0f2cb0d036507561ac835d03ea07945978b0b03a90d765ab8b5886b32bd41abcacd15c1065e53081968477297c0cb41cf8476073c1ae8db2839f073c6dd423b84760d5c1ae8db086af073c6dc42dd85ba35ec1af8d7285bb0b746c1435586aa35e41af8d7086ab0b746c0423984720d8c68b42398582348a119c23306c63452119c2c11a41088611083631a2108861608d1c8427084c110835718b108861b38c6684270d9463a420f841e084c1ab8c5684270d9c632420f86ca31ca103c207041e0d5c62a420f86ce318a103c36518e107b60f6820706ae314a103c36718c107b61b28c6e834f069c0f6820f183d07b61b48c2c83d308e40f4820f183907a61b48c2a83b308cc0ec820f183507661b48c28838708840e1820f1831070e1b48c26836f06dc10980c1166607b20dbcb5716b906ce0d9820703d2076459841b396ae2d6a0cbc1c306aa0d640db819703660db21f7cd75099235da1a3c94909210cfe0008346867b093c0a2833f06790fb60ac808706ee020209cc15d02be04e215dc159056504ce0998135031e0aea1f5c3b7139a0ee21a9c0c902b2026c1bb81ff06a50fa61dd899b076902e60b380b887230e444b443e780021ee20b6c16d11e50f96462896c82e305c42a642c380020b0a1f1c0030b850f760b588aa87b710e44b643d782ba04e21c7c38f12d10e4e1c98968872b0e544b44399873225a21cbc39712d10f3e0b486a28783056404043af82aa00b20e0c1c112c90eae441896a874f10ec4b643a3887e25b20c0c16903010e860b684e6834306844b1419b8336258a0cfc19f12c50ac60ae8672800f001c158439f918e25b21cec8c912d90e6e3638962871b232c4b6438b918225b21bfc1590b910026004855683bb1d54148418f942a203201ec03d0b36258a060c1dd01822c445898b09160e03cc08d8af315ee2b8c0c781c595922b2c307896a81830714579838b06fe03040c78ae5159a070c1aa8359036e065c1b681b314be2634530438b838a2bcc1bf8adf15c6063c060cac901822b2a0ccc19912c50e26187831102810e1e5c586ed17190e162008140870705543f085ab0b050db61b68a72838b071457d42ab855636421c0c2ab1b1d0dfe0e28afc86b30d6454f435586aa2aba1bec6dd12c90d6e650835b19450dee5ed875b17b90dc625284c907ea12521b7cbdb0ec22f721b5c811101e238c01e896284231bd40f78153000a0542107cc150f52304a0e9cbe917b627045ee41cb994220ec65141bd81ce2684072419d85d6115a0c9c407098e05fe24a89cf091905e64b682cf0a1610e20bbc0ef131603aa0bac5e304d105ce108820f0281053e2f18644829b05542c140d3829a053c4b1405980b201f40a040d187820ef44bb40cd99420dac651400b82ea0dbc0b9817703162ce40bc81cb037a002c068817f03262c645838b1b159206740698ac9160e033454d40d395462adc0698acb161218b455640d3958a2acc5618ad915d6034c57f41bd837a2b4c0e980f315cd072e0e980f303962bac580800b16350dbe5ab8b6082eb2dd45b9836f16c605d45b2436f83162cd40f9821903c72d5c5af418b83c60dbc0e28b010316072c576436f962e071457d8af3162a2c244d58b06838b062c5748ae7033a063e0bd8ace831705ec0de8ad482f707141b783710316063c1b6817a86e30d64550436f86aa2ac21b6ca6f0b6229c21b4cc21000e308a1b3cc5b000a31721b2c96b18d21fac63543639a1a229c687435f86be25b46b788e51ad90d7e6b684a71add0aae1558d8d1256362a155c2ab12d90d766d681711b5d073e6da80091b6d072e0de8ad9039e0d540bf8ab4837b072c1ae835903790d761aa8ab286b32a6c0498a9c86af313c1768c4c84d725b41fa826a84cb2f6c1328bdc86ab2aac2f28aac86a70224040434f8fca22342c58808869b2234152434b87fe0b242214349911a165c3f18808868f0b9418782c2823b25b4092811d11810d1640588110b2a04740a943438eae1d54124431f8bae191c081874a820b354c2348d5481c3259436f810501c2054a082c965063e041436f4341925625b219fc99904590cf61278145045d00de1208151006e03c2129c50504a608aa19dc96d094a0ffc21c433988be11840a84337818603140a043358822103c0a04333893e12ac4bb4331908e21440a940fb8c9203ec322432f89f60ff427b4327918625b2128c25102a10c9604880e6864325ac44189fc863f1b6c4b24317892a2744247431585c6117c189c457136a11420fdc51d03f50c1637e870112f109ce42f827286071f8c0a342ab8556)) (q (ReplayFast.packedGroup 6 0x7322d5c0cb075d11ee202847a8b13050419b83ae829b16ac3548589029917661a1850d02a511be237897687071aa41c145d58b4e34ea2e8c09112d1172e263844c8b9325a416685c792d20e644ca839287b712941ed45c392c612b42e145c58aae000c0a845c3807606622e0c15f089916fe0a182288b7b22b423f45bb827e08a223fc7e308fd153e4b6814708d6153a08bc88f0721001e08b80068b73072c65441ef894e12420f3cb8b171a079c0f781508b6f0664031819a8b6b19244f9864c8b0f08a4032822a88a30594228456d8b5a19222b5c117023225da23ec37305d211f20bcc96d094605e22a8c0f303ca1544579443792d210dc1c744ed92d202442c3850b086f27541c8418b8ad62de44b2896316ca149c0c58b8117290e062768436844315b42768220858313b416042b38ad60e020e1c4ef0385081e2778206832f15ac0cb82b317f5083e277820e881b13bc20641b78ad606da2d9c56b031505660cb856b02b103062b580c086cb15ac0cb836484df15ac0cb826e86af065c2b5835687e3065c2b582b317e907d62b5819703e907562b5819703a907962b5819703c903ce2b5819701e5082e2b5819704162f421f7c00b07e10d8e1f7836285570fbc155435587de0d5221dc56d087510e62b68438846713b4119423989da33fc11c45af8ada34aa2d3c56d1a590ad615a89688b3f045401a80ee8b3b05841eb4295852a099a015c1990056067a2cdc4cd0919163e01980e68b172f6c1318bdc8b0f25a4048850b071d1616584865b160d160e14982848b03354c2ab8d5485070a5405f82828aff065c2b581d505fa07d41c38b788afb12b42bdc48f13ba12422bcc03b07a20c9228ac50b0a2915de14982868aeb0d6c2b9cc9518ee31fa2b8cb8b0a4e1bf44b145698e8e281c3a242198c1e17dc074400b8ad608642b88b770ade15a40054571836e002a2b7c52716c515b669284091a4d15ae59580d3165913be27789688ad3062c06045678c0a17741bf4565817e0a6414045638c12169c2444561818a00c4073455f870e2d922aec2eb0ab71314226455992c600c4252814b0331011e023802f075d155e46d88d902a515561e683d312ed154e17183bf07d11546584811b160d1186230845f0672090401780e88a9f1ef4193454d8c0a18240a3454b80a2152601883ae8a8f223c1d540d78c96035c32244c18bae13022a2c5dd057514f614c8280894f2394253896c825f202c097880884fb09f44b24095867209d2041c095010514e632f865d12f114de252848e89b7092426d815283632594372868b036114d612481530f7e2042274c4e9102114ce264882a86c30d840a845318dca054a28ac0910a29077e5c581df171914be0ad846104e90d0e5ed876517b90be61c38b7905b906ce124834305f105ee2ee874481e705ec07981b2847700f42cb80e6832f08ec01e81968a5b31fc64a452b97161bec5c645299aa6236c6aa402981d600a40734527971607445c643c999c60f2467245219a6e351a28dcb8b0dea2e3228bcbb3177514560a582288a230a64140450f82da25e2286cbdb0ed22f72280c14b0745041e3a581070e8913f6147828089f307f40ff814089eb20ac508882c89e7168c41544f197161bc45c644ef987a0ad461f44ed9a020f5468144eb9272178c0ba81070e95137e3a984de89d327ac40744e796122c1c272c12302520542271c2b1028d0c4e174831289c31f1c43244df8eb225e21e0ccdb19d5020e04183c089bb09240a987c71061136e3df880c89af238c12344d5853625da268c6a50d52051a267cbbb179d132e263848c89831d5c3a544bb914612ea25fc001028d12ee2f185ad0c890436193810d0719043e34587550e99042608781090e99036e40480db102112de2528316896b133424643418a1e0d02259c74d0e961a2c2eb82488963179404d8644895f1324262882888d309243b18468825704b409589768933175c329865087cf1eec3e183e685130a4c14440e1905220ac08f80e0891316340a64485827e120e0af83d6890325b41c6839d0f7e1a040a9447f8f7a0f9a180c965060206fa1c2c3ff070911f616382c288f70ba416141cd85920b0a0e4c1c9039a054223cc96308ef04fc0cc447580660eba1eac3d512d111b64f4803d111e039c048896888d722b4457814688d309e43ae824888cf22b43e483e688bb1174289845681d303bc4ca80e888cb148c0b0844c88b7023407542219a523414110445599ce33d2225ccc519b111266628cd4888f329465c444598f632420f6cc7b192d070e0e181ec86d32f845fa436797c22fea1b2c20b17950d7e5db8bca86bb2edc5e841f583ea2e9a0acc15917050d665b48b8286af05645be42dd96d22df2159c26f06d22f8a137c20b06ce2f32105c20b06ca2ee2105c1f506be2ea20fac1d506ba2e4a0eac15903ea2dfa0acc1e503aa2daa016c00f001a0554028826f005902060ac80c3010e082c04042118de2079c10841f390b6173c0ac87110bbe0aca0bdc17b03e506ce0bd8af703660d6458741e582f607941ab8af885570b74155436386c60aaa220cd4f1ac110fe6a88d5e887b353c6af443b9a5e350221ccd2f1a7d10de67e8238886b337c678443399c233ba216ccdf19dd10a665f8cd0884732746584413993e32c2208cc9d1965103e64f8cb2881b) (ReplayFast.packedGroup 6 0x19c2223c44712d51b162048543092909ae010801d04d515162e7854485b70b1416d45fd8b621ea407c8648839b0dcc0e643ef96122c1c36284e683870fbc0e141d997ca0d9a0cbc19703b117e62fc85fd028d1b4617e835c8d9f045412c418b831619c2308c6110ce119d665586748d9b0dec5f244398aca10e2364c2490be50ece2d0864e809b01341d946c78b4a0f8a362c0050c2900fe01f80e68d87084c6a546c196ca258c4b28b790a4e1ab235fc33704fd16e633a85b88d7b325435746bb961204b458345ed8bda09545f246b996f206ec5bb46b797fa07a235acd530c423552359cb950ce11ac628d85d8842308445c646af995219d20cdc03b03351a865f286a08d5b0b7417e46ab8fd625aa351c7070acd0a5605f82948d4332545fc81d918fd1a7e17e8bbc8d3b0bf41af469b9902325234cccd70d2f32a433a8cc68cb319e400285d88bdb2ef45e385ed179e196234accd70b5d1a4e5fc81d88d230bf45de8bce8b27164c405465f9aa6197c6aa404f809e02f41fc468f80660eba1adc35b18ed1a2622283788d0f1c1438381468c97228c2f1864a85631a341584685851a0a1233ecb7712ca0d5c33e43c983ee160a1e3c3c902a2338c1e38ce48cfb0bf42af81c48cf71bc437a81528c2704fc309467997b6097c5ee463b827e0f5a021c16702a500be01780428bff0a2c14245458e0e15122bfc6f103350db61468280857b0db415e44478bee226c1d541c58c7607142ff44298c7607142bf437986f2111a0cbc1c50c76065a1f8c37908510b461bc82d082b307140ac4365838a18ec1b2426f838a18ec1374357838a0d5a1f7c1c50c760fc20fac1c50c7607d20eac1c503a903ce0e280f285fb18ec17e420b8c76071410542a38c760fba005c63b00162ebc5e2426384c60a8a15ec263057919d61bc8cba8ce718ec5d646718c762eaa337c37919790bde17b864a8087010c1d7466d84aa2f1a32fc62102ce155a32ec3410cae10da32ccbe717660d7a013c02706a1195e048896882c7148c0b14653928e25aa070c5ad01f6038212dc25b12ed19361c482b68c87147c18a436786ce0762320c1430c450ed617483b48c7f227c2b6400987be002231ec15f0711055e2ee836880d701ac03381a08277055c09d83d688ab322c22a42639b2614946ca41d397aa074a12fc26304be054231dcba104062e8a1ddc5d51a950da63f387e9028d02761b481c2810302741bb8080829b17f43f4814c87730ee44cf83ba859f0f44167463996122c1c335866912f10946253849083cb07140f282508b0b158c64c450192da129428041e58b0a07922a5c7e50a9518d625684908c5715ac0958648859f25a416784ec822b045431543eb8786025c1f5463383b22f945fc455386e605021d8c3b113aa0eca1dbc2590aa60edc04b815083b330140ec41c3980a070a0f4cc0503d1102e602840a834f30140d3462d85d60a9a299c4c50a650b6e1b982db058518ae01a80e88c53251c4b5462787ea129424945cb82ca1a342e589648c4b286c1d542bf92d6227c15f4089829613e404482288a2f2fa40e9837b0a2d188e28582288c4311c423981508c3b0f444b4461b895a123a2e2cb8b0dfe2e32271cca11082328a25dc47309c50d863d284ba819b328465180cd06c1156e002815289c711c42e244598ab61314030c06108ad02ce2628458816302c405986a50cf21a34271416382c6172a277c96b11320b5a198cca10662328a1e7c67d0eaa1b941e740c189de030430b8b80818303045cc461797162e345bc89bb16ed0de665b8cb506f225a2271c46b09c51856330866702a5184e0fc84070b3911b6406846d1021035e3d487a1050102862f180d6813f028404f839685cf0bb4173882887cb0f4401d81bc873b25b41f28a0f073918465b2832112c62e545cb852716ee0b7216cc2d90501183627c827e851307dc1444607866e09fa301c22d133208ba2decbdb04be2f721ccc969072e26641cc45a78a1205c2200c27f134a0a121f9c40107e62f6c5ee8bd313822f1a193c96d12520c9a21dc543128e09fa09cc143027110e657981c501e50e061c0843a847308e421d4207847210e20ecc1d9040d06de0db8b9889df03045cd443b8b4e10ea109c5a71a79083e10784ef042632222b8c20f1909158e1078c8285cb0e240a0838505c9152e3548562892f02f42a5447591e20fd424b446790b2119a1fcc30d08e907361fc82e9039911f6185840508f911be42e85bc870716341c141059aa63554082846e867f0ffc1b982c9067d120e203848286b315c45c6432185660d62119c405080e0502063c3ab0642031c14040cb99f208ca029c053075d032606480cb028118061c084388bff07540fa82fd0a4e2dda2d7cce9058316bc67b82c08bf7234c6aa430597160c145c641e1971607845c645318dd214c22fac021003e139a22acca113a6328a1c7c88f18ee0cb41c7422188aa0882181c7e5060517ce44f85ad105517c644f86448bdf1d2c5018748809308a4024822c8bdb2f1c1bd85eb979e2f922a8c50b012208c2128cadf0aa1093e12782508bd302fc12544f789fe13da134c5e10e3609a22f3cbdb17ba0dbc3b589788bbf02fc07f80e88a3b003418680330b1109ae4b6850b059a09aa0e9cbeb03a62f1c5e7432f86ea1474197425383ee094a172c2e506e6))) (q (q (ReplayFast.packedGroup 6 0xdd40cf47b783fe07f419b8141071200c402947b58b420f8a38fc9390e3d12663d284988f6707fc1c444998b5a227c24c479792ca2ddc1c387b08b9b1d0435b44b98972130c4bb422d90be1732032c963028a0194116442988520d7a209c07b00ea045a207c40f0826115464c446992d20b143cb42ff899a1e3a16ec1e505b904f641b8835027a0bfc2344343911a1f7c1a1850d0b25044608980970221164e12485930a691e5e011801d0cda25a21b5c79706d50e363de838c8333086c0cc47b197021aca1c6c38d12d91ebe4b480d10b8d1eb6264848c852f1dcc075428b85160a5c4bb47ab83ca1e9e15f8ade8e2f080c38b82848ddb0f4432e41f183e21bb44b1479f8c26050237bc7a50bc615a2379cbd317d10f3e34583ce8d7b322c0e586bc829f1e940a7463597162e3437986f712f10cd61ec83bd0771010e2e2804283f70cd40fd41d785ba075a2e7c5cf0acd065e5bc896512c62d940cb44f7899a0c1c31a43df87be25da0cfc51909ed01960328069033d134e4b5888d09dd060e4b2805512ca057c26981828df704a407241d183a21bec4b1418d96c606345b2438d871a28041cf41978a4e065a015c14b0055091627d82448f3b050c2ce47998f46182c37f4797941e202a3cacadf057d037e07d864901be054a158c4d10561169e1e985a689b7198433384da84ef1f9c13b42cf859e25a2122c51904890e661cc89628f271f7c4b5479182be09d225ac38909691e3e1c4848c8f1b03140198052808714ac02181de8f171ea43cf82808f13129c26484948f0f129c18b478585c60ec23b0c0910ec11e0e305896a8f03238c3a7477f9016283c407477d894a1caa279c83909e518b6176862c812b0fd404a46458f52178c322474f8e9e25b23adc2c10e930b54674459b8622166a373c4070919174e120874902a117362e685d306fd19f617584648853079433e41c5885207144b140cf819e02ec36e41b7836e2e2c06085b316ca2d8c4dc8b8c89130c0c24446cd8dce065a18ec9cf063907d60fa86cc8e7707d43ad47238e4618421cac39512d104f609e873a8e530234394456790be159a12fc76904bd125e1888496813302643084019803a00640ef44798046007c0ef4399807611e2165c96905960efc1cc47678946124a163c2c712d11c8e15980990e461d9c5b18b8116ee133431a467d8cfa1ab219dc96d0a1625b4164833a8ef7115c4db84528b4f12ac2d3444390720f8a17ec3f502a20ce4166844283af2b7c57982fd08522e2c5c6852b03ae0fba163c2c70721116e089845a8eef13e41424395811e0f0c1ca47738c8a046c328419b92c612b40cd47718e4618423b7c929122d1db64b48373058e0e5a19ec1f706791d9e35983870c211b263ef86c88d5b2ddc4b2896316c60e1c356406180c211323b1c4b9098615aa3b0c20109fe161a2b3c71b0acd0b8617081508ebb0bac22c475b8d9a1a4a3a8c58b03bd09de44c82768e9f1a0c1934749811a03aa398c3890e6112c60b28748867725b40a5833a832312c442181908e8b02341e6812101c91c8e159896516f22e04391474197762f5428b41d78dda075c4b24489828e153424443e986e60ba41f447298786025c08980b88a07140c39446cd83ca0acc5c086b3177a082c366819682c70ba420281628e7f12f424842f1880a0bc2373c26f0dcd1cf620483fd122d14064b683f50672140239dc75f08d11cae1fa84c70929079e63b870e83bf2e2c5c681e712c60e1c4b281df0e5519b612c85c68c4b07fc13f45ed840609fa1b3c96b0c490a0e0fb8282832f07941598b810d660b7417e85ed176609bc0cb866d06cd1ce62de83ee8963137c422819085c30ce41708456817b02f41d743ed89620fb2399c2d108591cc624b81408e5f14ac2e2815289ab0a3426a472d961219a4583472b83ae0542093c12702a1019e03382268e53089c392c26104ba0542391c0990ade1aca1aacd6306a9071e0ad81c68bf717ec6a945eb811603ba271cbbb05f317ac349409986421acc17c8670810b021404c83508823322c21184111942328c2718c99107e158c2ec872197ca07a212fc7650ab6097a33dc5630cf51c7e2f1874a8e3b32b41f84715813a0dec0e1436583860d941bd809c8e1b258c252870d12c5066e0cd89628e2702fc140470f9916072c344470d8296067a385c50d0b160842066c0cd02ce0cc2383c963094a052c0cc461b8486186a370c8e10dc11c1627c86068e0713e420046ff8b5a17c20f1c1e312d5110e252814b0a16110a1bcc379088a027437ec5d9000619e237cc5d70e9d1bc630780bf06c11b9e1bd83668dcb16b407d46e38ae23262370c8dd054111de12484dd0b4a13d218ec96304860c7423b41fb89fe0dd40fd41e38c1e227c1d541cf83c6073a0abc1570be11b7e34581528dbb2c2430a8b068db703cc16e467b993219be656867282572c240958b068bdb2ecc5dd835d0bd9147666e8cea83d72e2c0f58b8c83872ecc137809d0cda070a12dcbdb17ba099412d421184222e2a25dcd530976355205acb8b0cf62e32044c015001a0222058c0b50e3202c209cc3fb03fa04e2205c011001e1472107c40b041d069e0d3820e881b102c2064263834e10320f1c26303c50fc633783f08da719bc66646738cde332a0dbc1b70ce50306060867283d32ffc0f44671972e) (ReplayFast.packedGroup 6 0xaf66c282bc860312044b6424f8036093a0dfc301037d082e159820a843714ec10d40478622011a0e2c2b30389088e388822283f30fec0fc44f389fe1eaa159c1e50565020e041814082b3056435942d185a210ca26ec4f309b9164e204848c8ad331fc35e8cc68a0f22342c941bf838206fc0b287a90ad10fb61f68968897b126c25e849484371284283817187a605c2088c3e100aa04420b9c17304351f4e3e483ee8f3b17ec2e781af0f3919ee63b8c8b039619ea3e8cd531aaa14a423983ee8ab714ac2e2855a8f57322c37187aa8f230fec3c847cd979e0acc06c869e8b73320464a85b88f932f743b28bda8f57072c337467d82da234433e455b8ab6077a3cecd531aaa17ec2c088d70a711be63ab86f88f1b0f9c0a940d988f20fba06ac0d901a912062ab8480888f258c5b1852b088d1b5e2d881650dae07023c0c6d10da51dc62228cc68c3b2e0430e47678a561a423a7c6af09ed13fe37184fe85cb31fc17247238d3e1b4217ccbbb05f10b9624c82e48deb238c2d546718ca62fc2233c7dd08cd15662ac81408aeb2ddc4b2832f06ae19c227fc66f0aea13fa369c2550c6517ae5d9864485831bd41604113822617aa1c2c013001e0e1204ac4c701291b363e58bb30e811b16266848c86eb31fc1ba46c1917a22fc40841ed990207b2356cbcf03be1a7a06ac0d51019154e1bb85528d271024263817e80cf01b40334511817e1442233c7bd08cd19f646781528b9f354c46b8d548b3307943cb8b64888f1b6c34e432f96ee1662172c66f09fe115464a423f8612027211bc199028100ae0158962811725a411b82eb07ea173c0458339098a19f419f8081066e011c1724237898a0fd433e8389010225a2118c88d088d00e635b8584804f00e4013408b8a461a4c17583f50b9e107420c855d046e08fc045823085eb0c4417a420d841a0cba349c3f5098a19f42498389010225a2343c3f5098a0c1c3b34673811a10da338c69f0abe0aca0f2c1e50d6619c430b82dc8c8b1b44319835f04aa16ea30ec6b30ade03ca308c69d0ade0c222e7c4c50ef5170e0cd80630b85173616e869c88ef226423b45bb978e1a722d5c597111a202a17ccbcf0e41010634f82f8807f010401f40f381e61acc33886170db516663e78b810ce21e5c5b286da8ae30acc34f8b65070e1f245b14563854616aa28bc31b06420fcc3e585cc82b31f3c0ac44ff995e19ca27bccaf0da50fc665783f0881f15c420744998ae2326a21cc563081d0dd62b18c9a83d32f9c0f4435f97ce1a4a0dbc1b7177d0d760db8bc0801706dc00540c181822efa190c0c117810c6e060800a838b07141ae4309838a0d7a159c1c5177907960f283208563079415940f381e60c82122c687056107d60fa86cc845b17dc24c42238c0a08b20fcc1f90f39086e1ba824483af1e044b641a3853219120ccc3090f19062e20484ca813302644b58946813302640c587710f55062e04c896503162fc45bc81b70b762f040d386b70f961f341498267052a030c06282bf033219dc5b1419995be07940eb418b96f206dc0c58bc10b762fc40d386b70f9a1f2c36080f3052a2bca04cc96b03322bcc07982b301820c6c27f8bc701320c6c0cc8af301e60acc06084ff178e086c0d1831b03322bcc07982b3018213fc5e3894717e2069c35b85170f2e13dc2a1421b8c22145c10786b717e2251a04ccb63128e02645f882228347066457980f30566030418d84ff178e16b444f821b128e2fc40d386b70a2e02643cb8b63007612b44a481a308721ffc401859909920dc4362874e8347252421d81a30501086e0cc8af301e60acc060831b09fe2f1c3088517041e1adc5f886528347086c0d681a28b570fcc2d5431b8a8625ac2e7896b0636227c2d680c5018610e42cc84c9046605fa2e7c2d9128d10e63ef81e314350c6e0cc8af301e60acc06083070e4616ec3298bf1034e1adc3e6857d03ee0a542c18af301e61ab20ccc54312d60c6c0cc8409098e05fa0ccc1990872251c256831b081202fc140810b08161834185848e88732d8c2d98797128e10e218dc1990a86173c21c831b017e0a64140431b8f2e06642e7896b06360aca21cc43917e216ec5e081a70d6e0a0c3e545cf92d6251a2e6c6b7034d16ae2e681a686371c2405f85cf0a960ac40008949050209fc07f810b043a13e401985ab063603c2111c1a70a2e1ada0ccc7d112c600ec05f84ad0b860664111828701fe187407847d192d6251a2e7c1e50b9e2b7a3e7c0f305651f365e08bbd03a51f2e5e3837b0de51c56089808d01e116ee0058bc107e5145e5e08bd30a2d13fe5e3800b07ee0fcc1bd8bb3177d09be137871487ab0f540754205812213fc10285ba8e9302442dd466d92d624f22a8c96906ea19b2127c149049e154237accc312d2112c3a4453d817e14f223bc7df08ed197e6a98d5511b211c45c58b8d0032010c32f89630dea1f262938964865f1504197479f8a4a146448b467782c61e7a311c0910c4519d64a3894907910ac60a3867705611116357867508aa11123e3c09d0f8b00642e286588f871e9434681748f8318142ee86fe829f226c0a742d792d6227c16b4439818206dc159843916ed16663f787fb1055163e04883d10b1d100e2018541033d0e161c284b6869b16641a6419f8402067a3ddc2330ab91ee60e78542833f)) (q (ReplayFast.packedGroup 6 0x1adc28b8d3105aa0dec5e38cf31a861cfc21c86250c0e0a04119821d051a014c1e983cd01ba038c0828b0715be036a0d7c4d50501036e3b882ae81ab215419185430812132a053c1c907121fcc18881c904660e240af855d098e0bac2298307061e1aac06889630a86131c24a80a70e7e15940ae896d0d06238c49e87091252149412688ad0a9a144c28f8629012213e414284830d0a1ea41128555098210dc15a838b1286235c4698557035e036c06a886d0b69033666987cf0636098c21c87330eb618cc1ba82af0a52197c06683650f99111e4b688e30162152c2a741898f9e0c6c131843901e634c44b68cf3099e18cc0c441c9818618a42a1862483130abc6a98d550a5211cc0668cd301e6133c31983750f9e0c6c1318439085a34c44b68cf3055e16bc29481ed07de072201fc0c304fe0a0401f87a90346062436b817486ef2bcc5b186db088e0362157ccd30e660b943dc41c9813a0afc0e4412b89ce190c09540d181a20fd419f85430b3613e2068c543098e0bac1fa845d043618a41428495097a0a3414d855501a21e440438377055d1e463c08791083a120a222c1ed0889031e2a18a1b018d1c2e1ba870b0b5d1f360f685ae860b09641da42fb860a0bea308caf301e61f3206ccaf30d3a0364308481f8cf6207a298cc8b090206dc67982d519a631dc0e583c304c6108c3d887330e82180435b82ab0cf61c720d9c6f70b5a1e9436c868b03650f8e298859507c5159631485650a850c8e49c8322902f0b943198816903f14b42c28814903b24e442a85430d260c8a40bc7e1099d1a866798c8b18ee072c3f08585099e1a842d7415b8a9a0b5a02bc55d092e0f840ad8057076d205615986010d2e191415545d58a5a16ba155c3bb0baa0aaa2d7c2d519a61d3c3f680cb04721a5c2d7480981961a5c40a47b98c021ee23ebc66f0f7310f43f68363019620243dc45af99ae16bc407854285571a7c15587d6902b335c2d78239101f1b0c2208363039e0af42f3c69f06aa179c290480d8196202640182bc8f8b18cc3e28722900b032c401c3bb0d3d12060db848090030d7424047fd8b9e0d723dac61d06b91c8e39185bb8da616ec1af45918b221ed23fcc1cb08591fde5e384ce8ee31d6c319465583da1dc22dccc8b0b710ece32a83b28edf072c34b42b385aa0aca0e1c96516f2149c0e1430590ce0c1238ec7ed0195060e0c189648b9f0ac42e785988c3b0cbc3e7861c86ab35741aa42ab9ab60aaa34fcd5b06a91266640849886c7358c1b144358e3a10d2216c71d08590fc61f8842c88671c7421942b387e210ca0e9c2b303a513de34f81d2888b111427b46af888a33222b8c6af1991129625b84a48abf15c42af45eb8ae217aa0cbc19712c502e600d80b8849f008c12746118c2210a22b8c1590ae115be0ac8b7906ae15c42b789648e5f083c2b446d18ac615a22b7c6d10ade0712016c35308fa00b2191c7090edd0bee18288690e5d00ae015896282b305642cc40c9880a132a016c307098a0f84373849101920504028802d06460bea3fac01f0036056c04a43b78aa60eda3f9c40702be07f431d421d843e087421b44a5894a125426484770efa25923f2c4f10fc91fc6494846b0499141e3ef850685c3025c17047ef8a861f0a122c47f04891fa618887e907111fb666982d507811fa602b87ba8bd717ac293855a8e231d0438847c7827a1c7a2d5c23309950d9e44687df0b56207c1b3434991c61ef41a447c387ea12da3adc2b3179d1d5e2918311071205843dd4231846225aa2edc5db0eae17ba2bacbcf177605642ba46458886032a2f3c2ad1a61168e2ec88430bcd112e225875a88870b5428e419796ca0acc5d9855f032d08f65d98b63178e0c244b187c70385050e0a181fd07ad08d611a823d0c050f2e2d18442838f17d40e240b9803e008c0e3408f811e09841e580b88ab72ecc5b181e51776258c0e281d50c66162c5d986450c6614342ad476b899a1e020c3cbdb17ba0dbc2ec876b030d096e5d980f3177607540e286450c66078412d47b58caa1ba43da4627898a189a3c0c38905dd1a9e35382808e1702740f646b38e321f0a2e6cb770b9a2592251cbb30b322eec5bb896512c62d9416e870a88eb128c23a45cd92c62d8c1c385cc8b7316e466340659a721aca024c33309721252015c50b094a01940a5802b00920bf22afc70b0fd21e042af81c481c3259407047eb9a8611023f4c6d30e151f9e364868b04f91f9611686c88e172f1c5e786330e1619122ccc2b10b310ed60a0855307691f863d381e48fbb330433d47db8f4e0b721e1c7a7056102364b4808d07860e5a26ec8a309b91f6616684ec8faf0af43dc41838532060a3eac7a50dfd1e6e44f896a8e7f100c4b4449d893a1cfa26cc31100a5028644d80a08013136414d80088d7b25a40688555072d17ee0d781528b9f1af40f24589871216222e5c5cb0a9913d62fd85cf0f3a25e43cd82f6836706cc27a45a9914618242d481a283932b7c18441c78392071c0a847118d6e19ea35ec56f0f610566079856f02b113fe69b84fe8ad3322c0e58422887f31dc2b44213842610fa359c2131a9917562ea843e89ff17546a6443599b610d21fbccdb19d90c6e18d83f68017002c1fb42a385460fda1f9c31b07e5120600583f287f70a8c1f943639b0a0d8a155cd850555) (q (ReplayFast.packedGroup 6 0x5ec049800912ca05ec4b580d5127a238c2a181f90dd21654384892911c6152c10483f5098a0bac18b841f08ae09d42928165026a1fc2104c6c90fbe091c1e588ed116e199433182a10499024e004896512521a0c4b584470f4a16842a285670bba181404987df01ba227c2a380bf052d07e61fa85950006146427d87df0492091c2d2880b056a21b42a8862d0a6601820bdc96b01aa00244b280b10e1224a450d88e30d06054c3df817b12d603546a182d519a60cc463b800916ee0dec5e3800b128e2fc4131892911c61a0c4b283870a8633cc09281f901aa238c1fa854312d61f7c29a888f09da10bc18b41f999160f0c211879719860d7436687330d6e16142d7852d0c661a443ed8b6306e21b220bdc32707162404099858d0a9e1e9435185dd0e4e1d2a09ac7a502f504a60ff81fd0f0104960a987bf0a86243409488cd026a04943ef853510da0a9a0d8c9650f4a06c20f9c6450129056e0ad896a83af0dc40b082d9017e183c3ea85d70d9105ce0b98598839302fc27e41bf99a61d3c21a809501961fb41fb8cc10d3106ce5bb89650b321ec43f28ade81ab25ac4a3896b12da25a406a85431436045a0d7ccd305aa1a5208bc50b03ee02443ef818d05b20b241b9811703c5067e4b5823103e60c0a0c6c1f90c0d058625b838505b20ffc19b40b387ea020429182eb0c9a0c5c10481610b3a1074059417384622b7a06ac54301aa25b41fe819f12d104ae5bb896512c62d8c1c387db0d3904a619f82f502e50356004837b12d6251c5f88943127a150c4b48d3312da0b5406a8d43055a04a41b881cb18ee2ddc1bd8bc70016098c645842312d61f7c3848cc312d233cc4b287a5057e17cc56f81910b321ff438f86cd19a61adc399867b0e3a0252094c1cb18ee2ddc5e3800b04c6322c21183c3198625a4679896512c62d8c1c387970fb60c8436686910d6e18cc40f40db865e2ddc4b2896316c60e1c36d869081ab25b463b800912d6251c2a18cf312ca1fbc4b18b63070e350c0048b7706f62f1c0058bf104c616cc3d883210d9a1adc21c84c512da0ab41fa8969067e0b546618d3312ca0adc24a831101aa18cc157893901b6059437b40db8aba09d41d683a5083610642e340d58b661ec434886db09f2100457940a78196025630082aa801325a44b58675001100fe3e88158807308fc0f64009857e025401f8407080a0cdc004857918ed002639f8709014e24a401f8409049a24e406d80950a4e002415f8adf19160b546798cc3007100fe06d80a7012a149c00482bf15be322c16a8cf30252036c69880a7012a149c00481cb0aca1cfc15f87df113e322c1bd8af30f9e2f1c18d870919e6131c6a1862917e2215449c85e30366150c40e80d508ce0c8c5bc849518ee24f44a188af0f6a1874131854d0f96108c16b8547007e1adc4448cc30b0a19ec27a88150a5a18cc34886db01221fcc0c68561037e05042d88075034608741424129998600e463b83d108fa00ec09440d986ae0362094c7f3066e0c9201cc1cb06f6159457987cf178e0c6c3148bf104c6108c6698d310e7e24a46a187330c0200e45b2868301ba2de43da861d0f961adc2c285af0a5a18cc34883570fa21f5a06ec7a50f82111a01ccbc70f9e03cc06e83210d9a00e206dc0950efa150a053c09512da1df42a14095898e18a404a8c7707a211f4053809518ee11f4314830d01b6122c2038233066e189206dc09518ee131c0bf8542814f150c2bd86e706560874303409586f6159457987cf178e0c6c3148bf116c603cc19086cd0d6e0024397873f057e2b7c0e58c8b05aa1c246798d430b0a025420483f512da34c44948cc3049a19bc49c82d101b902560538d31012a18a45f8856515e61f3c5b180f306421b3435b8009191616141bd8bc706361cbc39f82bf15be072c16a8cf31a8604a4698862917e2159457987cf16c603cc19086cd0d6e322c2c2837b178e0c6c397873f12c624f415f8adf03961f7c3848cf31a86215449c85e3064606cc23388af16f2250c2a686db05ae330c444866f09ea205429680db0c6504a6669842d19860376300866f0b5e1fb429680cb0c660aac3ad8d531aaa14a446c86dc81b71d9c30840a78a86086c04a873f0c522fc42b28af30f9e2d8c07983210d9a1adc0048c8b0b0a0dec5e3831b0e5e0afc56f81cb05aa33cc2638d430e5612f4053842f08561f7c44f873f10aa0c8c23388af0a9a151c0488436814f334c053842d0eb618cc2968cc30b5d029e29780a6812b18a45f8856515e61f3c5b180f306421b3435b800919160dec5e3831b0e5e0afc56f81cb19e6131c4b68d330a5e330c04a40a789ce04ac171845c812b0ab43148bf10aca2bcc3e780f306421b3435b858505aa1cfc384837b178e350c33782d1102a180429682ab0c66032c3ad87ed16122c1c2fa83ef1272178c09480950eaa12c2004c0a7080e101419b80090f6e10ea020c7cf0636098c21c80f30db6010405540a7814e1b142a140d181221ebc28286bc801300242a140ab99e60abc29483ef019a1e52043c633055d0026068896d12c6029c5b1873f01aa24a438484c70c52132c2bd86e70812101419b824d03ae149415a800901b631dc1e8849d033208dc2548553010e0e441cb80ab077a06ba06dccc30996101426386e7066e18a45f8856515e61f3c07983210d9a) (ReplayFast.packedGroup 6 0x25ac04082d51a86251c50d8bf105b2098c05f80c515e608cc36d811d09ee322c35b81cb084616142168cc30cf61fb40658403012a045c698406192d2000c4b1800b16ca03542a18c7712d600245bb89650102251c50d8bf105b202fc30780c515e60cbc40082630466047464581cb0846018405587a903ee0a12030c96b01020b640628233023a1f7c0f180bf057e2b7c447889f0a46350c57987b517e21b2412484c9055218b4030846507de0cdc2a981d300ea1adc04684bb04221cec0fd809a8157227c372409b98ee25ac16a8cf3013634c466182ae813705841b886c88017002c4b440418a86080c3ba827e8017000c4b1800916ee0dec5e3800b16ca03542a18c7719e625ac4b28403128e286c3848d4317e2098c0208c8b03961f7c3f087db08460d7436686b70b0a026c49c85db0646119c44c80ed08ee102425284c913e21e24698849504da043c28384ab0a3602fc27e8713053a330c348867b0c6614b440a84bb020a0f3422d409b8082322c63b896b0806251c5f8800916ee000c5b287e106ba1b3435b858503960dec5e3800b04c6108c3ed8d4319e6259466982d5085a026c27886910c6614b466185ae8137026c2a1800312d6100c4a384010082072c63b800916ee0dec5e3800b17e2098c645842319a62d943f0835d0d9a1adc2c282d5085a1f6c06a8d4319e6330c055867b0b5e003400780110fda14b42ac80cb0c6634c4348865f012902ae6458c770b0a1f840e58bf106f62f1c6798cc30b5e14b43818217043e18cc1b984690e521ab204dc041039631dc0048b7706f62f1c005896b0806251c5f882631916108c669800316ca1f841ae86cd0d6e161416a842d0fb6350c67982bf15be1844319852d198616ba020c96b0806251c0048a1b0082150c06a84c50646102424686ab06220c3c4b2893d12861c2449c80ed115a22bc3c387030e1224e42ed896b021e1e9444d86f70e3e15342d086d50d9605943a9875903220eac0a982751112236428740418006258c2a1896b01aa100c3e18d31128e2fc46a1870912520dec5e38b650b6631dc0048b7712ca0b54175809b02d213c4340868b01da1ec4292890106ba1b341ce86b711b602dc2038405066e1e2c0ee85e507620f845798cc30081026e4b580d505d61c244948a1b0006258c0668409080e10143cf80ab07c21cc404d83b0815725ac0668947080a150c20386bf098a02ac09a8251062213e209ac96b044600244b2800312c6150c06a8405080e0cdc3c587090df21a341758929143610243cf84c502ca113c0b389470d7e1f0c27c8155008e051c310838c815700245bb837b178e25ac201894717e22bcc3da832f0d9a1adc0018b650db6258c06a85430f8634c46a182bf15be18443198cc318ee002c131843905aa33cc15780ab003e12ea066c96b01aa100c17582d50006258c2a187c31a6213144a38bf11a861c244948a1b06f62f1c5b28c7700122ddc4b28787019a150c4b584c5091a0c3c18889470e050336579813701aa100c48085430006258c4b584c5091a0c3c188878705aa1f0c6988c7700122ddc1bd8bc7128e2fc46a1870916ca33cc4b28af30f4a130419787b50d9a1adc27c86bf027618ec1f78165026a11ac66180cd00822b7c05a87bf069d04de3d2832f0f6a1e7c366806108ae113435b81650df20c0428d8cc3008104ce29681be821f053c359854c81db00244b287a5021d02ee4b2859903662b7c3c4822d0a0d024e0f68655056607ca001c00301aa1a0c4b5800912ca251c494809312d225ac0018a1b128e150c08b896a812725ac14a80dc80070024001896b01aa24a450d89650d0602ec00489290e1225941e7896b07ea22cc3cf809281771a2c3d2844703ba03b435140b7898a0672049c965016202dc05d83cf0aae1a2c2a587a503ba1774181824505da115c26484c50be609f440c4003812625ac06a892900061a0c004813712c9024e4b58a1b12d2251c0498543022d0496262878e8007000c04980d5125225ac4a386830a8600244b282d9017e037208ec75705e502ce21c82ae800725a44b5800912ca150c08e80d501260fd447180b308ee1f7c44c8249099227c4153862d04da0d143bd8003111e10942108673067104764b482d501260834669833112d6251c5f880d511c600244b283870a8631dc6798b771a86022c64583c303ae141c3cb8cc316c62b7c1ae88010fb6098c27b84230d6e1ccc2c285af0a5a1b4c14a81f7049e2bcc1f7820a8127024c4b5800912ca03543418929026e03544b5800912ca0fd4099409392d6035450d896901260474092800912ca02c4494868312d6111c44d87a50bc6067c2d08605012202843b980bf01d6151c3c941378446111a099c0b10e1224a447186830a961e9411181470df21304235846f0f7a149417688cd08c61142092c00912ca1ba42ca89390e1224a44a1893d1436238c34185430e7a12941cd86a9024a238c4b4800903f22592092c3230fe222dc2f085ef0322063c403411d92d603544718a1b125200244b280b112d2024c49c8709128624f434181530f7e047406a896b143624a4004896512d2024c341813311c60492099c323115a25ac50d870901aa00244b280b10a961e942f1854d028e1c7c393837e823b04741c58133119e04dc2c6854f0bc217bc432889309bd024e4b58a1b01aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0420684390e66149400480b71a62072c67981571a86009c00485250116030c06282330f76057c17f854281170afc004896b00062ecc045893905d625ac3ef800912d20244292829907c20ec444f80f707aa031a045c12916f2022c1498bc7099e02044a38bf08117000c5d9808b17e2099c3fb808081731fcc2638091017e0a6402a83e1092e167c05c83b6808f238c4b583490bf20d9a013c375055e16bc0f682eb0012131c4b485251aa63554239847111b2139c37e80270012149406180c504661eec0af82ff0a85009e09c829906a60f84120811102a20afc02380e90f7618f40134139801225ac0018bb315e604a45bc835702ee2fc404e817b0d3902de263800301220fd409c850b016e107c21384930f6608a20bdcbc703ee15da0bbc94712d504a647187df01621e942a587c104e611ac0a3847f0f7a206c236408b92d6251a040caf317661c8c319835700771f2439c402d8f92143432c82490b2a1ba4363400992ca16b43d2896b113e000c5d98b77036e0e1c4b4809119e6055c49c8d4303960f0c3ef82bf0a961e5c00482cf08fa25b447180b104e6022c0168adf16ee024449b893305ba2d8c1f28af306ae19b40e9402d80761314183802d04e6238c1e887df0c1e18142a6823b08d611fc3de881b102621c2016c3ab0ffe150c47a89010dce00b408683370f8216d40bb814707ce185201dcbf100062ecc39187410d6e0b3c698896d0b5a1e9444f896901220b546618cd319161b4439987ab0dc60f042d780cb0d3602546a98d550a5211c446c86fd013a1a745e38743052a1f54323860f0c2a05da004c2bf15be0f0c3cb8965070e2ddc661896919e625ac0018bb302ae350c49c85250012000c5d98b77036e0f0c3cb8741090231dc20682bf15be25ac0e589650b5a1e941c3893912d20b546618cf302ae334c6a18937126600ec329860f017e2fc42f8866d15e6073c3a1873703a60d5c21c8bc717ba1c8c34e87330e1500ee4b2896b00062ecc5bb81b707861e5c3a0848118ee103415f87df039616b43d2893912d20b546618cf302ae334c49b89330a4a150c4a3893d17e2074c0eb86b7178e10e4267873301022f743e4850d06de1cd409e817b04fa1efc47685d900760f8a040cbf115be000c4b4809105aa330c5d98cd31a8618cc1ba82e50b5e0f040f6852d013a322c21485cd15e6100424b859f01020f840fe855307d500264b68d33055a00242988bf1128d022e4b589468013000c4b4809112da07741fa82ad1a662ecc5bb81b70e82120463b840d05aa330c6698d43098a022c05b875d067e2f1c22f8337099e139c0f981ff025213e43f4827b008e189c5f8867916c61adc16e800883e7000c4b4809103ba2ecc5bb8481081a0b5466185150c462d8c2e6841d03d2124c21c8389055e0d4c57981f483bb07f432041d78a86259414a87430faa183c16c41d392ca2c2458380cf0f4a16b431c866711da1bac0e9883d0dbe09f20e9c8ed11be19f20e7caf30f9e03044b2832f0e821adc5f887990e861cdc5e38bdd05f1071e1cc82428367079426780031765067e18d83f306f62ecc060419d806a1bea06dcc770846036a0c8c2d519a60ac40ac832107e6098c211873316ca07540e986b70b0a16bc2968003032d00264b682ad1a66350c63b84390e66180421e836302160af434f83bb01960f0433d82e5011600220c7c96d0a161402040cd43010234c435a8207087a0d8c0858cf3101905ee16988e308d905a63d582e5060e31da04dcb650136258a0aec96d12c60cec2ac4157880625a209bc4f308aa19ba099c7ed12d1042e0e78542800f0a3c00340ed8caa0d6c34b40dd8a9a1f5206dc52d03961ccc33d83c1101102664b285ad0f4a1f9a001c00312d6251a01dc5390bf500260998632800702640018969001200b42a140098076258c00180990d0e25b43418929001225944b580dc813325ac04c80bf113e00244b285ad018a183c061803b12c625a400187a5046611f419b815d02ae150c0bf84c9095e04dc29940998132100c4b4409986f603b44b4800308fa00245bb803b16c616cc4b28963070e1ec41ae8bf102d2026416c854281332f1c3e586b70a86026431980db15e609fc27c82810216102a04cc003013215a4004896512c6350c66182d519a6322c37187f912da1a0c4948d310f4a25ac44f85ad19e61eac3f6893d088e032c2ee8605012a19444a1879c82d30b3c00141618ec603aa076c0ed00060b3c4b640ed81da1504100827e81db00244b2896b10aa0c8c20487090a8624e40b082d901da0aa42ed847682c3000c186830b09f210ec4b5413b9a86205201dc543000612b401d896b0012259409d80bf0186183c06285ad113e1f7c119817f099214cc257811f12ca1e9406f868b04fa15fc1be413b800615f4186830b0c1904de13e811f0d16037a046cd43011904d6028840a813718cc0e386330e46026c0e24133978e1a4208bc5810bae03ec32788a10f3903561aa8d430a41033636d87228157334c2c282d50a5a0fc40e585ae8137033c108408d92da34cc156809481030fd41f082eb098a116417083b080c302c42688488801731dc64581cb0265000e00489650006002c2a1896b128e0b6405f860f06c1000e4b4800916ee000c5b285b312ca018427887b110020d7406a852919a6002c2a18c7719e6) (ReplayFast.packedGroup 6 0x25ac44f87df00ae150c063860d0062177a013c93905aa00ac15f8adf004e25ac63b800916ca16cc0018bb301820fcc3f08741081a2ddc3ed81cb19e6055c6698d4315e6073c21c805717e200e400e801909ce1c8c137837503da10b466185ae807300ac4b58055111e015c5f880031766009c0e782bf15be25942d687a5113e00245b28b770fb61f843ef81cb18ee258c67981571272350c12c8543127a240c0f183ab087607f40ff80390012057402b896305b225ac3ef8939126e149401e803106d6183411983b5027a000417485e50b960a4201cc219198600e202bc96b128d01560018bb3004e25ac0e7809100560afc56f89650b5a1e9444f800916ca2ddc3ed87e1039631dc4b18cf302ae24e46a1856100aa00d412c805701d6021c3058bf1198600e2043c02b057e00244b180030122009c4b287a50b5a2ecc4b581cf0ac2015401a825900ae03ac01e889f0fbe19b42da81230cd219ac0c786e105a60a8426d88ed0dde23440b640398b66000c5d980c107e61d04206843905aa1e9466987330072048c0c782d500062ecc330812305fa12ec1088d31010d00e65798bb31612191c2af87430e6e0dd45e38bdd007216ba043c723055d015e63b800916ca16cc0018bb301820fcc3f08741081a10e4579809112720b544b5815719a6350c292860f0186194c2f88bf1198617943a187370e660ed45e38bdd03ba06243504055805631dc0048b650b66000c5d980c107e61f843a0840d004e25ac0e78439012224e416a82bf15be25942d687a5113e33cc0ab8d43126e1c1c19280e512da34c430786530ee619b42da8bf119861d0c3ce84a3055d00ae01389650a8600244b184ad0afa071c186830b018607fc306878b12d6227c2d6860b07d9009e0018bb300122d942d980c112c633cc4b581571272350c3f9802703fe07dc5e387e10e82133c2a18947008e2fc457986b7057e174456f802b080a08cc19b87b7006215841b682810da203bc0528055063a15f202ac29b1916258c3be8d3116ca31dc2c280550b4e25a202ac003020a002c0598632805724e40ab896b0012009c0018047057e2b7c5d98b650fc216cc060894717e2158c4b185430efa25b457981f7178e133c3a081cb03fe1fcc2638cf31a8605fc0928c77082225a46458cc318ee000c5d98b650b66030401f87d30321009e4b4896b128e01540048003005634c44b58027113e2bcc4b187f316ca055c49c8d430a4a2fc40e587df057e2b7c02b860f0186031419b86770aa611f41898bc718ee027c481854680af2b7c0018bb30b660304079874117e21adc2b1808b01220b54679857918ee330c21c80570d760f340ea824b005217ac090808680af000c5d985b3018203cc3a08bf10d6e158c21c8287051a09fc29f82d500ad027e0018bb316ca16cc0608af301e61d0435b8563087234c44b6809105aa33cc661809f09ce07540c885eb19160abc0c48d5511b21bf202bc105055e015c059c7d304b5022e29d85a680ab00244b187f3080a0cdc02a40878d6a0aba02ac96b0875009e4b58046801325ac004804712d2009c23e800912d6227c02a405785aa2fc42bb86b7178e10e4267808680ab0f440488543128e064c303833709f2035c20580330b1e16c407885f70cb61922013c009127225a416a8cc319e625ac0018bb302ae350c2928c77078603041f980550012009c02b896b128d015e288854280ab25b469982ad07ea1fd418a84e700aa2bcc15f8adf02b21d042068543128e1df45f8855b0d6e02ca02ac96b008f150c4a3853c804f009c64583c300062ecc06083f312d61f7c0e58c77001224e467981571a86149457982bf15be194c5f8804704c62de421180b10a961e9413987c1028e11ac00083e708fe1ef417684d70bb2015c02a83f502f600fa02ac057098e11340da82810a85011e4b4865317e20afc56f8af3004e322c1e18003176603041f981cb18ee002449c82d5198633cc0ab8cd31a8618743a0840d08461ccc0458cc31272334c4b482d5004e322c0e58c770786000c5d980c107e610342118733057e2b7c57988e312d61f7c0048cf302ae350c2928b8b171a006423c85270a56171432f83590e022d8c1f78659008e071429a872102ce19ec0ef83c10196025402a8d3081171adc2c285af0a5a020439184cf05ba2f1c5b181f702c6184c19b8576807f34c46618cd312d20b543998c8b18ee000c5d986f30d6e19ec05583c10c66032c267803f0129015e26380c3018a0cdc11985c080ab0fd418a402792d61f7c0048969127214940138b8b171a006423c838706b21c0412c804700ae0bac263835300aa0f840c1808b071200f41a8883b06d5022e1a9805503060fa42c440578f4e009c2e288e30a5625ac3ef800906b22e2c5c68701008e14d40678c770786000c5d980c107e6149c5b187e10e82103430b87db0032196432f83870a4a24e44b480b71a620b546618cf302ae350c579856f0e4210e415787c50ce1011e44588890541009e0018bb3078603044b58027078600244b4896b127214943d887e116f22d8c05887f3008e022c0588047001225a4048896b127214943078783025209c41a984970b3e08cc02b408b870602e409487d5066e177425f40278e82009c35b8bf1128d009e01382bf15bd009e661893919a625a416a8c770786000c5d980c107e6)) (q (ReplayFast.packedGroup 6 0xc5d981b70032149c4b185c50cb21bcc35b806318ee2bcc30e84cf16c61b6c3e283750902098c2078b8d03a211e41f780ab096a322c67981cb057e14b456f874f078e08f421981e70d5e1474065823912d2330c2258d43101d01c62a1807312da197c698853d15e60f245f880b3171a2e2c0e8847907de149c0318c770006185c67982bf15be08f40384073814e150c382854300e60a6c5c581ab171a076c0f08495091a128403a807b018d01ce2a1896b014601cc4b4888f059213b2053c543171607f40a181a50509018e2a180a700c60e1c0c98964814f25ac4a380ab0a86090c05780a70b55031e0688968815f150c4b283870afa258a055c54300260032053c5431716031434781a905010226048800312c625b419d850b03ba02242ac40a38c1e182c140408798ee2fc435b881719e6021a04cc7d912d1021e21c808280ef0f641ef407394360b5a038c0030ab62ecc3e780c10c3a1d0435b84990ac6103c4b48cc31a86024a025cd43012500fe0018bb315e61874267808106be149c1bb4029804a0afc073401580121824302846b049a25a416a8cc30bee2b7c001860f01ae2bcc3e78bc7033e227c6698bb3191631dc0e58263002a16b4317863716f22c2408380a5014e15bc1af8d4301b50056661896905aa334c64581cb15e61f3c5e3819f18ee098c21187331242000c5d980c100120c7c00a883304f2061c09e83590e5a1bcc25981590d6e2de42b785850102350c2ea4015998625a45d987cf01821b046a18d31007e1f242c585bd07de12ec0ac87110105002e4b482bf128e150c0258017002a123c008800b032a017c014400b928e150c00b80150096186c5f8807315be01c404382c5091a33cc0888d31002201dc63b8bc715be0ac40cf826300062ecc06080910d760f340638745037a006c2de876115e61ad437981590d6e133c21c863306ea13146a1800a80ef017c4a38543002e0054025861b18ee2fc40398bc70562067c131800317660304038848d19e6022c0888d3112da000464580b30052072c21180770a1a175c37986b70b0a0bc426189650b3202c42678d4301ba072408280490016099431940778992131c04c407380e2021c0398077128e150c025848f093e022c001809102020f3419a83bd00520ee415f819501460392038c543002e0054008805f128e000c2a180910096123c24f808b0156040405783c912ca226c01482bf0b5a065403840c7879a1d1409380e48157150c025848d0992250c49e84c505e225943ef86f10be61e9402087c6810f150c025848d0992005c00887df113e0bc44b285ad05ce154c1614071800602442a1825303ee17fc2aa80b7015218ac072404b802200541194029802e1f7c059889f018e150c00b80150c3612340018bb316ca16cc50d8bf105b20a045e386b905b6015c35b82d9178e322c63b8bf116ca16cc0018bb301820fcc13181cb084602cc0008cf3057e1f8401487db15be133c2a68cc30096128c29385ba80970bc44b286b31a8602aa014c00312c602cc15f857918ee322c5f88bb316ca16cc06087e10e821adc2c282d9178e133c3688adf0fbe072c679879b0502022c0488547075600a412580cd198603fc0388d310cf62bcc07b852d080a021c661809100ea01ec1cb804b0d6a04ea043c2f1091a25942618361010e350c0df4115827a12ca088c3ff0a6d031e04d860f018d03ce64580030122150c4b18bb316ca16cc0608bf10e0a1c0c3bb860d09f2018c102813f03ba2bcc3d4823512d633cc05b8c7712da34c40798bc703960afc49e89430e821b442678adf0d6e03dc2c2852d0fe6259431f86f10f3a350c0df410184a607dc145828481ef0d7c319803b0611003600680150e0903665e3865909c5026e001809112c6150c19b80cd1a62030c0ae8bb3111a2b7c15880c1017e2bcc5b280f30e82251c5f886b719e6330c64586d103960b5404d80c3018a08ca04dc61b18ee19ec2c282d10c02350c06c80f70fa22054296809b0a4e1c8c36d86f116f103de00180bf15e62d944a38bf10a86258c67981d5032e14b434b84430196203c22586890de2070a06cccf3017e2bcc04187d1032103361ff89690a16104c29b40c794360eaa05cc60f0c1609fa05bc60f0ef209fa059c40312d102b63d487a1050902a63d487a30509029e579861d099e1f3c06087410e4207a42de83ef014b2bcc06c409b96ee2d9436d832f12ca2ecc25182550135027e34587650e9901be03780a9015a25da049c4450125021e35a81210209020e66987ed05aa1ccc053406392c612b41cc405f8466049202dc05f00b6089a01cc063007101b627c85bf028101ae05f827e80d303cc4b28b77070e0332026c4070c0d0116022804c80bb22341ea405781821d0437987510f61015600181fd0e91009e27c80828013055c49c852500122d9401381cb0fc225a400189630b8631dc5b285b3176603041f98741081a05142de801f0036350c048833d178e1ad4267872108720154698805705d613143ae840500ba00c427c822f00be01b4227405d80d6068402e844e80af0b5463b8cf319a6322c2c2842d012a032c1e08cc30cf501564b181450a161c3401cc069044d00ae08c83cd01e1009e4b482bf0012258c4b589390a4a024401380bf0d9e0fa40158115111e0f542e980f702021e12015c0bf057e) (q (ReplayFast.packedGroup 6 0x486679808a823f000c5d980c118ee2ddc05d86b7022219ec3988b62815f25a44b5894717e200dc63b800317660fec1318b7712ca0b54002801d0122330c0078bc7078602ec3d886b7099e10e405780190c661f6c0898b6482372f1c0018bb312c62d8c2d98797099e18cc63b865502560272089c0bf0f92143432c802d0492165408d805d0efd04465e380031766003c2d987b1099e25ac4a38bf105ca1f143ed410b8b6603044b5894717e210e435b87e10e8103d6645809d0d361a24032403792d6042c01b896907a202fc165837309f210ea01bc0bf12d202441e8803701ea0cb44b58729086e085421d40fd92d6005c2698467008e17e4058896481eb047c088829912ca25a41e88091017e03c407a80fd0e2a00dc0de810b12d6005c089812100020c2c00584d312c602c42fc412192d6042c2a1894709f201aa08fc2cf12d9044e4b580bf02fa13e421d411192d20f4404880bf0e2a00dc085896b128e0a1c27c83bf0ed9042e4b5894712d20f4404880bf081600cc07880f9020b0a042a14103817e14fc14e8280804f00c401a802702a104064b5894717e2000c5d98481034e003c20780ff857e2b7c04040f3887e06ba038c60100e100ee04e803b06c901b60488353059201b203ac96d02960f6a038c0cb01a1019603a82c10892084c110806500e103b60d780d081cf150c4a3828281c71dbc24c8137018d020e3a780a680df01bc041408d80de0232049c06f01250256037809481bf01bc0df40dd80de16ba06dc06f122d036636184410bce01c204dc379058100665d984cf01361c8c5ed8bdd0032146c12f40d5861e002a068c4ff0fd60354038406580ca1a7a066c02501cd031e221896881871f3c06087410de600ec0ac408780062ecc04340b7978e2ecc1bb80b680d301a44b140bb978e2ddc4b286cd0de61ac43d840b795e6027401d823c816b07dc2a18582816700f42cb8112815f0b9416840ab81220f440784089811225a2045c0cb070234cc4b68d43055a022a053ccc312d20b54168408796c6258c0f282dd010d026e0ec800f0d3901f6272861f01c9005600a81330c0201f2045c43d011501f621e807c8117200c0384087899e1f1203ec80500e10136337806f1029004e03e848b00990036009800c80e301c403783628103173c040406d800601b2013c337004d01fe4e781c680f7150c05b40798006077203bc003045501d607685b880e7000c19e406996c601a2038c10b00de0af2031c5d700c61d2a037c40312d1018e08182f6809f25942d687a50f8209f43468368809713240bf40458c1e17dc2c740438b5a227c2f98829023e037a020c0f10cb6039a014c1ff03fa25a404883d104860b1c27c8337009e1a3c2c780330b62227c2fb80f10cb616d200bc96b143500560e58c8b18ee334c2c2842d086a0b543ee400f92d6251c0318003002a25941c3896303d62e345c581f10a8624f44a180ab12d20244044808b0166005c2048043001e00a4203801680531afc1c483370e621c140208017008610244b480b3002a25941c38089128624f419b80291242225c31a4041840607dc2a48281005216c43d4834111ea248418f8635016a08440b587bf108627742bd82eb04a20614236822710f201bc130814f00ee0112007c0170086330c0318bf100062ecc30b81b7002a25941c38b650fc21d0435b867b18ee322c2c28cf30902098c0e5842312d202cc044865f0156146c2a18019001e156435f8d3103ee2f1c32c84cf0c6614b40204043802a25941c3896300fa002a020cd431029005e0318c770c2e000c5d9848117e2098c02081cb1916108c4b480b3002a25941c38cc314362d9428d81b70a8600646a1804b002e33cc3f087410d6e161433d80710a5a010c16c80d880e300544b283870112197c4b184f10a8611e400c82b3102a16bc69884a502ce0bf2025c01512ca0e1c4b480891a86018c63b861700062ecc2408bf104c601040e58c8b084602cc32f8cc301562d942d984f10a3606dc2a18019001e1afc2ac81f71a622f1c05d86590de6133c35b86330b0a19ec2968cf31029010e3ef801512ca0e1c04d81e2801f00544b28387001e03ca020cb8b002a25941c389630a860c5c0c284b71a62018c4b480890166197c66180ab18ee185c0018bb309022fc41318b650a3606dc00c8125001e005c0fe83d70c261ddc3018165178e1ea432c800904be1bcc3a385e31a86021a014c0410012093200ac06312d6011c29389630a8601cc1448b8d171633cc4b4809100e21c040ed81e106b2251c49e8943143610ec5f880ab050217b410081fd053601d402586ab090e0e24012889f057e00a42a380ef111e15540b7897904f219ac27483dd02620bec021801504d5012e03a854300e60a24004896b087608040388409128e17b412683410032149c4b185c50cb2000c5d98617036e011c579861d0e822f1c267872100c631dc5f8863306ea2e2c14081ab0352250c49e8481081a10e45c681d108f20fbc67989690122330c380835903de0bbc1d7896d1a6200f432f892112f2222415282b5086e038c56f823d009501d62a18073001225ac21d820100e210244a385ed049a0d044b4809108f2006427c807f00f209641c9407380e20314061823280e301c44a3896a80e3150c1e48071001e00443038201171614f45f88bc70c2e) (ReplayFast.packedGroup 6 0xac019847d09f1007605f801d040610ea00ec00b0b86251c00389690a1625b400e89650a1214141e88091068202fc00b80090a86036c204846b02fe05340b04007928e2fc4001800b0b7a2f1c5d98021003a2ddc0db86f30d6e0a8c107800f12d202442c381ff03fa001c0918b630b661ec42678633081e34c40338d531986008c005800312d202442c38007026a0f4427c8373058d008e63b837519e604ac04e8d430125001e003800b000625a404889470b0e150c05f802307a20a0423e843709f20ca420580f90155008e4a380030016008400e8969012234c40338023128e2fc4001800b0b7a2f1c5d98021003a2ddc0db86f30d6e0a8c10785691986322c63b85850fbe072c4b48091002e34c40338d5319e605cc26786330241008e5f88003001616f45e38bb316ee06dc37986b70546083c2b48cc30cf6354c4b48cf31a8601ba003c00b000625a40488039000e251c010801d17e2150c69880671aa6330c0b8802304ba089c0a28027004a002c00189690122161c0fe81ff0a86090c2bd402792d2002c00180910b0e07f40ff8389098a0d1a012c003001616f45e38bb316ee06dc37986b7001e2d8c2d987b1099e18cc63b837519e60a8c107840f1916072c2968d430099001e12b80068047009c005800312d202442c3854303fe07f4017811900460e242bd40238016000c4b480910b0e150c0ff81fd004615ec3558243004a00b427c402f897215ec24a80250465009e00189690122002c010896d0b0e150c0ff803900ce25a404880bf005612e4005894702060a042db84950af625dc11986ab061a0e8441d86f50bbd0086005800312d2024401c805b00ce161c011801b017e052410d85030302095c2a183f5004e002c0018969012200844a3810300ce00e402d81490302095c00d80230a0610bc24d8555086d009e1a5848f092a13e425c802500550086001800b0122019c01c805b0292060412b801b0046140c1fa821b0122251c05f817907460e9c253849b056a040c2b5855501e203ac1a6401d817e0a64082401183fa09fa005c54312d202fc00e82410132002c2a98011004a0afc074401192d202fc4b5894700160a04147806b040614f44b2878b020602642a98091003a090402e8037001200bc0a881670e52025c047809f0af61f7c12484a7101600f4059802b0666258a005c96906a6026401b801d0482002c3558389005a25a404c896b128e1c140128026801725a4008800b039a34c2005c969039a00044b4896b128e2fc401b8003176614f45bb8965003a09046618bc712da002c4b18b63016216cc02b86b7006a17e40104035817e25ac4b6800b12c6238c048805d01de00f423d82b5054900464b4801107a60f3405f809912d6251c29e8965003a00dc004870500d60a043c5802f04060a3c0a8825902ce1ca4392809f042a171c15a84b90fbe0924128846c805b00044b480bf12d6024402e8017005a1c640ad402d998625a405f896b128e2fc4001853d16ee2ecc5e383c300ae1adc33d800f0f62133c048805d00a200b406382bf087e2b7c3198087006a19e2028c969017e0afc074402d92d225ac4a1893d0396251c5f88c7700062ecc29e8b770902098c645842305aa330c5e383c300ae1adc33d82d10b0a003c3d884cf19e6032c046803d0396322c4b28c7700120dac41c8837027a168c2f786330a5a350c2f180dc804f02fc15f80e880230074036801100a234c44b48011005a00044b480bf12d6251c5f8803700062ecc29e8b77178e007404c8241012203c4038800b004d01c65b185b300ae1adc4b185e912ca330c4b680b10bf20082036c09912d202fc4b589470e0a01ac01781510e5208541ca405192d200b6285806d09d900864b188e3128e2fc463b800317662ddc240826308722d8c67982d5002e134c1a1811b02221fb40d782d100e100762a180990042007435a896912d6251c5f8803718ee000c5d9804716ee120413181b712ca0d4c0e580051986003c5e38cf3017633cc2a180990042007401686b512d225ac4a38bf1006e31dc0018bb3008e2ddc240826312ca250c49e81cb000a02446618bc700a225a44b58047128e2fc41df8353000a00dc0488cc30a1601e42e4837307ea01d408f83c280eb150c4b480bf12d6251c1df80030a161724023896506a61e2c6798021003a00b435a8bb316ee06dc5f882d5039600dc63b809119862f1c1e187df02261e5c05784cf0c6601d404880790aa6055405880bf01fa119c1d683a908c2051c228826880eb334c3f680cb0472000c048807919e62ecc5e382fd0c9a04ac07a40519a6201d435b843907861f7c0898797099e18cc1ba810b098a0b7c1f080bf12d61f7c2a18353002e00241c4843b0406017c092805108120d4404280bd01b620ec01e865d111e1dfa085cc8b0a5a350c02640bb92c62d942d9810b01761ec435b81231916049c4b483bf0a1617241b98558824f161469887db00320482091c0d50e61048663b8c8b0a5a350c026409992d6251c0fe806a80eb000c5d98b77036e25945e387410de6166432c81870b222b7a016c96912d6251c5f8803718ee000c5d9804716ee120413181b712ca0efc1a982d5000a00740488cc3002e25b4044850b00f2026416685c9111e0dcc1e180bb023e1adc21c82d107ea01d409087ed018e13bc08d86310059)))) (q (q (ReplayFast.packedGroup 6 0x150c00781ff03fa25ac3b58d31128e2fc40018bb3178e001c57985f715be030c35b87cf033e083c0088b79007e103c101838918ee0dd46618137014e18044b4896d0c3a133c30780d710e221e449e89430f6e05045b1837700a6007c01e836b018e04f4065871f01d90066645852d0e9e029c00d896b128e2fc40018bb3178e001c57985f715be030c35b800f007e31dc1ba87cf033e083c20781cb191614b43a780a70c1e035c304860519e6005c004846b01b625a4661843f003234c4360813d0e3e350c06e401999e625ac4a38bf100062ecc5e3800715e617dc56f80c30d6e003c01f8375039614b43a780c701961f3c0cf820f081e029c11c8cc312d2183c06b80d1035e13ac6a18019009a1f44052401b92da022c4b5894717e2000c5d98bc7000e2bcc2fb8adf01861adc007803f18ee0dd40e58c8b0a5a1d3c063857103ce1df405b40158192003a008c543000e25ac00780a30376183c06b81ff03fa080c5e38af30f9e067c0018bb30bee2b7c061894717e21adc1078cf30b5a00440078543000e25ac05181ad178e2bcc3e7819f00062ecc2fb8adf0186251c5f886b7041e33cc4b48cc3002a003c2a1896b014606e430780d710e221e449e894303fe07f4101800901621534000814107f2238c3de801a802b258c5b2819b0e1a06cc07b8c771a62103c0e5802306ea0b9466987ed086a032c11c80d1035e10fc06a87b6802325b4699876b05de322c2b4824318ee072c2c280110a861df4007401196c606cc07b852d0e9e0ab46a1801502ea043c36c8276801f25ac4b2800f0a8600442be8963005625b4058801d0a9a008400084f9008a25a2010c01d00f625aa00ec02b1a6225b40138021191625ac4a38bf100062ecc0038af30f9e030419786cd0d6e003c2a18025002215f403486e312c606c46a1889f12ca16b449e894316ee2f1c26781010f4a33cc00b80fb0b6a0d841d583310c3e1e7456f801d01bd00ae167800e804f25ac0078543000e00442be896312ca1e943e08369009e02c423a896c802325ac4a3800f0616150c18684f90c0e25ac4a38021000e0094007830b061a13e400986ab113e150c4b287a50022183c02580e0804b001c4b280210b5a25ac2a1800f0f4a251c00680270d56090c03f81fd080e01ec0258024804f25ac00389650f4a00843e085ad0a86003c4a3857d12c61a9426883690002009c4b2896b000e1e943e0800f0a8615f44b184d10002227c0fe84f9066e00cc205865712d21a9c1e880ab008a01042fe402780f6181c20387ad004b09f43458042804325a4007896b060e00841018543128e1314373847d0c0d00860078307098a25ac0078543068e002c19586ec803333cc04186010e9e350c4b5894717e21a5c02680c71aa63554065847111b2026c06c400f800e2bcc197896500062f1c4b5894717e22ddc0108b650db6006463b800f0a5a2ecc3e780c10d9a1adc1ba84cf020233cc0e5808312d2330c04480231a860372007c96b128e2fc40018bb3000e2bcc3e780c1065e1b3435b8c7712ca2f1c5bb802116ca1b6c00c8375001e1a744b184cf020233cc6458455057e2b7c01d81ed010625a4661808901c619540658239004606bc0688d310fdd008e00385ad12d6119c0874021800e25ac4b2854b18ee2ddc5e3800317662bcc19784cf128e2fc43e780c10d9a1adc0808cf312d2330c01180a7004a009c010829f06922b7c015850d019e10a404e8655018e032c11c8d4301b206bc233402b92ca150c4b4802511c60084101890b11f625ac2a5829f00021ef4016809112d6251c08680790c0d00864b5894717e2000c5d9800715e61f3c060832f0d9a1adc63b8025004e259405888e316ee2f1c26781011986008c05389690122150c2a587a519e6005c00482bf15be00ac45687bd01b60d0401785e319a61fb416a80cb047200d43e48109013e14a433f8227073e052c20b8431016e008418b870f00c900d601785d712d600944b2854b016200ac016402f804a005c004896512d6152c4a1893d12d202c401588ad01b624841a087bd0fc6000447180910f4a1d2c083802d0ed21d7c03b81fd066e11b413c402d8f7a22b44b587e3002e135c3c6402b800e1e944b581470f81009e4b280b111c6001c4b5854b178e000c5d98af3065e133c3d28b77128e2fc400b800f0c66020456f83490b2e22342fb829f028e177415d83b30c32176415c8875025d00960128adf057d0096003896b000625b45bb8bc717662bcc19784cf128e2fc43e780c10d9a1adc0808cc30046029c679808b001e001c5e3800317662bcc19784cf16ee25ac4a38bf10102330c0118c77018e195421f87ef016d008e63b896b128e2fc40018bb3000e2bcc3e780c1065e1b3435b8bc7099e2ddc00780ff05c9007e0038af30006003c5e380810076195200ec0b70d35006e08a88108017005c004859301b5001e4b580bf08762f1c0018bb3001616f4151894717e2007463b8263000e007c00d800f008e2ddc0db86f30d6e10e40118c8b0396161467983c30f62133c319852d12d2142c69886b51a86330c02640238012005c00383410406036c204854303fe07f40924021978e000c5d9896316c616cc3cb84cf0c6607b4095809c803b001c1a08947017e005c0048969012214142848105051e007438d854301b610ec204817f0972) (ReplayFast.packedGroup 5 0x1f3c0cf820f0ad224f44a182d71112178c27a8467000a003c013896a800b1f7c44f85470016174467980090f52068c03180a10c9605d427585b102a613740b2800509c213240e083c50072350c03e804d071e14b200cc281050a031427c8413019100563f68437019603440798319065615ea000c007057e2b7c4b58011002e1f7c44f85470ba2003c4a38bf1178e005401f8b6316ca2de42b080550f4a16b43e0814100020182005c96b127a250c2a1801d1a62004c00185d1001e00444a38bf1178e001c57987cf033e005c5d98341113e072c3ef82bf05ae151c6618adf1112030c35b820f004a150c1a0800b001e13345e3800715e61f3c0cf800317660afc56f80c312d6251c5f886b7041e330c006893d12860074698801319e608cc02f817f03fa120c2428c77015a034c4b184390032029c300802912d6251c5f8800317662f1c0038af3057e2b7c06186b706ea1f3c0cf820f0872005c00882d71112330c67985e306c213d45bc80b7004100a63f680cb01a206bc32a80b716f21f042234025991615a405380290bc60d8423384f516f200fc3718027004900a66798d310c0225ac4a38bf100062ecc5e3800715e62b7c06186b70f9e067c10785690a1214141a08543001e005c00487ed019603440d780290406085406d8bdb0d26350c21f806f0c661f442ba4029801e131c56f896b128e150c006801117e2001c5e3843b0d0a02b414280c5053608cc0bf8495087e005401f8b6316ca2de402481950c7e04b407240278e2e16a414f4025801e33cc00b800901b6350c3498573009900866a180928017003c266896b128e031418885ed001500764b585d1003a004400b8543057e0b5c4b4888f09da25ac4a38415059210bc247801f8e0a0cdc066401d80f225a200dc00f018a00c426c401392d6000c2e8800f0022251c5f8800715e6005c5d98bc70fbe0afc16b8cc315be223c2a180c3001a1adc0098019001e13344b5894717e2000c5d98bc7000e2bcc15f8adf01861adc2a1800d0396330c337837502d231dc24681990465004e33d87ab0ff600fc00a8b7916c617cc25685610992012c24880590025006600b801112d6150c16b888f057e2b7c2e8800f128e00545b180d50ac21edc382813f090500564b5894717e2001c579800317662f1c0d980f6802325ac4a3860f002209fc2a1401183fe07f4101896b0bee183c00780170012150c00882430316036c1a089690052163c2a9401192d6251c5f8800317662f1c0038af30bee2b7c06186b70f9e067c107800f00222de401f840f0a8621c443c893d1286080c6798c7703960dd400c854303fe07f41c4801519e6)) (q (ReplayFast.packedGroup 4 0x259407380a9113e02e42b6861f0dfe179449e894312da1e744478d310002330c4b489470a8607dc13f80c5000633cc0068bf1176602d45bb81b701ce2bcc30e87410d6e350c2918233000a047403486d10f5601ba003c001128e02d44b2854303ee039c05c8360800b000404880730c2606741824001801e004400b800112da0afc16b89690a8602442858079000a25ac44789470826007a002c4c705dd00064b4800b12d6003c2a185d10022005c44f87df0a8e00142668001060e124419584368003002c002800919e600746988017000e0044009896b128e2fc40018bb3178e2bcc15f8adf01861adc3e7819f041e150c0068001081e029c30082d71112330c49e894318ee005400382bf15be330c4b587df128e2fc40018963016e2de43d285ad0f82018401187bd002233cc4b5800709ae045c6a1806e802b195406380cb01a206bc2f184f51a860252004c96b128e150c006801b01aa01540a0400599e600746988017000e0044009896b128e2fc40018bb3178e2bcc15f8adf01861adc3e7819f041e150c006800b0002103c053860119861f7c44f85470ba200544b58947002e004416b800b0a8617440078019003a34c42a1896b1916251c5f8800317662f1c0038af3057e2b7c06186b7001e00441b08b79007e1b8c0e580171986) (q (ReplayFast.packedGroup 1 0x1aac0018947012201e42858a1b0a8607dc13f86070826078a002c0010006150c4a381f7039a0632001c7df0002286c4a3854303ee09fc0f18007016a) (ReplayFast.packedGroup 0 0x25ac4b48001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80804400010a000008000008000000000000880048000001820040020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80804400010a000008000008000000000000880048000001820040020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80804400010a000008000008000000000000880048000001820040020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 42, 53, 59, 60, 87, 90, 103, 107, 159, 183, 205, 207, 212, 230, 234, 243, 251] 0x80804400010a000008000008000000000000880048000001820040020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j15.mp hpred)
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
