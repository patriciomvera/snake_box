import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14c69128a)) (leaf 0x1622b45282d)) (.fork (leaf 0x1a61cc2a853) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x18ff1862e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee19c31827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1181df)) (.fork (leaf 0x1b62744d88b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x165ec4586)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21742a84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be35c4b857)) (.fork (leaf 0x11518f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437869) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f891) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x159eac556)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xae14c23817) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e635469893)) (.fork (leaf 0x1962ac45883) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023045c8a1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f897) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x176ee65ca)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619431823) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3446684d)) (.fork (leaf 0x1ea1d432855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 44 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 41 [42, 57, 105] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 48 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15269d28e)) (leaf 0x1de2c45782f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e2344668c9)) (.fork (leaf 0x18624c41803) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a432849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ba2744d895) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x14f86e)) (leaf 0x1ea2d452895)) (.fork (leaf 0xfe17c2b81f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23646a859)) (.fork (leaf 0x13625c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x160eba296)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1aa3144a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a31461845)) (.fork (leaf 0xe21bc2782f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4781f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1816fb2a8)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xda19422825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e42c839) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 46 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 50 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 59 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14ee9628c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xea15429815) (leaf 0x5602c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1a233c66891)) (.fork (leaf 0x2022043e879) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x63e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21a433865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1696cb29a)) (leaf 0x1722d452895)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16228448889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d234464889)) (.fork (leaf 0x1e61d439853) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844e821) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x15deb4294)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e636c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be27c4d897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x153876)) (leaf 0x1f22e45b899)) (.fork (leaf 0xda1a432863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ee1dc39857) (leaf 0x12781e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a453889) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(finish h)⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1566a5290)) (leaf 0x15e29c4782f)) (.fork (leaf 0xbe1642b817) (leaf 0x12222408809))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae354698c3)) (.fork (leaf 0x19226444809) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf61bc35863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1726dd2a0)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619c32863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f636c6589b)) (.fork (leaf 0x1aa25449815) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c868)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21842c857) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be3646b897)) (.fork (leaf 0x19e27c4780f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x15687c)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be35c6789f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 47 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 55 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14d69328a)) (leaf 0x1da2b45282d)) (.fork (leaf 0xba15429845) (leaf 0x85))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc3783f) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2b9)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4d893) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1686c929a)) (leaf 0x17a2d459835)) (.fork (leaf 0xba1542681d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a224447889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14a8e4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xbe15c23817) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2744688b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19631461883)) (.fork (leaf 0xfa1b435865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1111e9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1528f4)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31823) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc2b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 44 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(start h 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1546a128e)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e234466891)) (.fork (leaf 0x13224444809) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d21a432829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e895) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842e851) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1aa2644a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a23346588d)) (.fork (leaf 0xf21d439855) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x161ebc296)) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x184f022aa)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de37c678cb)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 46 7 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x15069928c)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1aa1742a845) (leaf 0x7506a))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a433865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1422744d895) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x16b6cf29c)) (leaf 0x1722d44a835)) (.fork (leaf 0xc217c2781f) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c23646a899)) (.fork (leaf 0x12e25449883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1121a1) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15eeb6294)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19a2b44680d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1942682d) (leaf 0x120810))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e6f52a6)) (leaf 0x1822e45a899)) (.fork (leaf 0xea19431845) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3344e85d)) (.fork (leaf 0x110197) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722c454889) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 45 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(filled h 52 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 53 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x149862)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13623c45883) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x151872)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da374688cd)) (.fork (leaf 0xf21d42a835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x164ec2582)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21e42c857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ae34c63897)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13e2744d81b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021f43d83d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 51 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14ce9228a)) (leaf 0x17a2c45682d)) (.fork (leaf 0xe615c29813) (leaf 0x116201))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2b5)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14d8ea)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14224447889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b232463889)) (.fork (leaf 0x1021c434831) (leaf 0x123816))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15aeae292)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xee15c29817) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1776e75cc)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 44 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(bitC h 63 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(start h 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 48 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15369f28e)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c234466891)) (.fork (leaf 0x112a23) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21e434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c63867)) (.fork (leaf 0x13a26c4681d) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x16eed629e)) (leaf 0x1ea2d452835)) (.fork (leaf 0x10aa13) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1662ac51883) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1616bb296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0xda19416825))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a32462845)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15587a)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644a889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 46 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 54 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14f69752c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xea1642a815) (leaf 0x6704e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c2344678c9)) (.fork (leaf 0x2022043c861) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c32849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14e86c)) (leaf 0x1722d452835)) (.fork (leaf 0xc217c2b84f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23646b899)) (.fork (leaf 0x1a22c448889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc39833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a1) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15e6b5294)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c632c61883)) (.fork (leaf 0xe21b43282d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1121ed)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17d6f32a6)) (leaf 0x1f22e45b839)) (.fork (leaf 0xd219431845) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1722a452889) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 58 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1576a7290)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1ae1642b847) (leaf 0x15222414809))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ae35469893)) (.fork (leaf 0x11e23445883) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf61ac3184b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431823) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d432855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1646c1580)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642b849) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b235c4b857)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e891) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1887092ac)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xde1a433827) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x17627c4e89b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19e31c4784f)) (.fork (leaf 0x104a07) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae15429843) (leaf 0x110a1f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 47 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 51 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14685c)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xaa14c22815) (leaf 0x87))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c2344678cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2bd)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce19c23827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x168eca29a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16224446889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d232462889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15d6b3294)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44688b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3282d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a6ed2a4)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac31823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1cc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(start h 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1488e0)) (leaf 0x1de2bc5582f)) (.fork (leaf 0xbe1642b853) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1a233448851)) (.fork (leaf 0x19224444809) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf61b435863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x150870)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1aa2744a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da334658c5)) (.fork (leaf 0xea1cc32855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1626bd296)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b849) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x109147) (leaf 0x114a27)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1857032aa)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22844c889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de33c6588f)) (.fork (leaf 0xf61cc3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14785e)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1aa15422815) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x104131) (leaf 0x1a233c48851)) (.fork (leaf 0x18622c41803) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a432829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744d81d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x16c6d129c)) (leaf 0x17a2d452835)) (.fork (leaf 0xbe15c2781f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16625449883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1e634c59873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14b866)) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba3544a855)) (.fork (leaf 0x15e2444788b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1548f8)) (leaf 0x1722d454839)) (.fork (leaf 0xea1b434865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be3446784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1596ab292)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xbe15c29817) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b635469853)) (.fork (leaf 0x19623c45883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x118a2f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d81f) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1766e55c8)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac32863) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1d432835) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1656c3584)) (leaf 0x1762dc59833)) (.fork (leaf 0xc21642a819) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be35c63897)) (.fork (leaf 0x11218f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce35c678c7)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844f899) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x18bf102ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1bc33863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1141df)) (.fork (leaf 0x1b62744d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021f43685d) (leaf 0x129822))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 48 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 56 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14c691520)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xe615c29843) (leaf 0x4004047f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3d877) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2b3)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14d86a)) (leaf 0x1e62dc59833)) (.fork (leaf 0xc21742a81d) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ae31c4b857)) (.fork (leaf 0x12223c46889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a232463889)) (.fork (leaf 0x1021c437831) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15a6ad292)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae15c29847) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b635c698c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x202304588a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4b81f) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1776e72a2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a23344684d)) (.fork (leaf 0x1ea1d432835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 44 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(low h 128 [127, 126, 124, 120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 48 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x152e9e28e)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233464851)) (.fork (leaf 0x18628c41803) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xf21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14f8ee)) (leaf 0x16a2944a835)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b23544c859)) (.fork (leaf 0x16626c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x160eba572)) (leaf 0x1e22c456831)) (.fork (leaf 0xc21642b855) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e27c4888f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x181efc2a8)) (leaf 0x1111b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22644b889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c4784f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 46 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 50 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 59 7 (by decide))⟩,(bitC h 27 1 2 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14f69728c)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x5702e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1a233c66851)) (.fork (leaf 0x2022043c871) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433865) (leaf 0x11b806))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1696cb594)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x10815d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1b235c64859)) (.fork (leaf 0x1a228448889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d236464889)) (.fork (leaf 0x1e61dc39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc71873)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15deb4566)) (leaf 0x1822c457831)) (.fork (leaf 0x1ae15c23817) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e636c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10e1ed)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1538f6)) (leaf 0x1722dc4c839)) (.fork (leaf 0xea1a432863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4b817) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1dc33857) (leaf 0x12789e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x112a23)) (.fork (leaf 0x1622a452889) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x156ea6290)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xb215c23817) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xf61bc3584b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x172ede2a0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xce19431843) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da344668c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2a452825) (leaf 0x13ee764ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14c8e8)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b849) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3646b857)) (.fork (leaf 0x19e2bc4780f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1de1bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e899) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1568fc)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1a433847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2744d893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c6384f)) (.fork (leaf 0x102a03) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x104151) (leaf 0x10ea1b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 47 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14d693524)) (leaf 0x1da2f45682d)) (.fork (leaf 0xba15429815) (leaf 0x7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2bb)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d88b) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1686c9590)) (leaf 0x16a2cc52895)) (.fork (leaf 0xfa1742a81d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224446889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b232462889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15ceb2294)) (leaf 0x1622bc56891)) (.fork (leaf 0xee17c2b817) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e635c698c3)) (.fork (leaf 0x13a2344580d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x179eec2a4)) (leaf 0x1822e45b839)) (.fork (leaf 0xe61ac31843) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16e27c4b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1dc39857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 44 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(start h 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 52 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 49 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 57 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x148860)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e234466851)) (.fork (leaf 0x15224444809) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf61bc3686b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2844e895) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1706d929e)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1021842e821) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c698cb)) (.fork (leaf 0x16a2744a893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1d439855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x161ebc576)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10e1c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x184f02602)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6785f)) (.fork (leaf 0x1722844c889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(prev h 60 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x150e9a28c)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xea1742a815) (leaf 0x79072))) (.fork (.fork (leaf 0x102131) (leaf 0x1e234467891)) (.fork (leaf 0x14622c41803) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a432849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2844e89b) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x16bed029c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xfe17c2b84f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23646a859)) (.fork (leaf 0x13625449883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1e638c69873)) (.fork (leaf 0x1151a1) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15eeb656a)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235462895)) (.fork (leaf 0x13e2444788b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x154878)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x117197) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b839) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 45 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1498e2)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b635469893)) (.fork (leaf 0x15623c45883) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1171bf)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e23a473869)) (.fork (leaf 0x14227c4d897) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1518f2)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619431823) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1aa2744a815) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1d432855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1656c3298)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642b819) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ae34c4b857)) (.fork (leaf 0x10d18f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10116f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e821) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1578fe)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce1a433827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1101df)) (.fork (leaf 0x1762744d893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021f43a85d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b45582d) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14ce92522)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1a61cc2b853) (leaf 0x5))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3785f) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2b7)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023846f8a1)) (.fork (leaf 0x17627c4d893) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x167ec829a)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfa1742a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16224447889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d232463889)) (.fork (leaf 0x1021c428831) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15b6af292)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae15c29817) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43582d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1be2844f88f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x152874)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc33857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 44 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(start h 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 52 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x153ea028e)) (leaf 0x1de2fc578ab)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c234466851)) (.fork (leaf 0x116a2b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a432849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16f6d729e)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1021842e859) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1111d9)) (.fork (leaf 0x13a2644a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da344668cb)) (.fork (leaf 0xf21d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1616bb574)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15e27c4788b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1aa33462845)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1558fa)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 46 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(conC h 10 (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14fe9828c)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xba15422815) (leaf 0x6a054))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1e2344678c9)) (.fork (leaf 0x20220430841) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c32829) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14e8ec)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xc217c2b81f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1b235c4c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1101a1) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15e6b5568)) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1111d3)) (.fork (leaf 0x19a2744680d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b43282d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17def42a6)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xd219431825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x10d197) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1a233c6384f)) (.fork (leaf 0xee19c2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d22a452889) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 45 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x157ea8290)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xee1642b817) (leaf 0x19222424809))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b6354698c3)) (.fork (leaf 0x13623445883) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x173ee02a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac32863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a23346284d)) (.fork (leaf 0xf21d432835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x164ec2298)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf21642b819) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee35c698c7)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122894))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f89d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x188f0a2ac)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43d85d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2b45582d) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 47 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1468dc)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429845) (leaf 0x4f01e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e2344678cd)) (.fork (leaf 0x2022043f879) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2bf)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb6565234))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x168eca592)) (leaf 0x17a2e45a835)) (.fork (leaf 0xfa1742681d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1c23646b899)) (.fork (leaf 0x1a224446889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b234464889)) (.fork (leaf 0x1e61d439863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e821) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x15d6b3564)) (leaf 0x1622bc56831)) (.fork (leaf 0xee15c23817) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e636c698c3)) (.fork (leaf 0x15a2744888d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19631c61883)) (.fork (leaf 0x1da1b435865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3345686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17aeee2a4)) (leaf 0x1722dc54839)) (.fork (leaf 0x1c61cc35863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1cc2b837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(start h 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 49 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x155ea4290)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xee17c2c857) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf61b43584b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1508f0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619c32863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3346584d)) (.fork (leaf 0xea1cc32835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1626bd578)) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b819) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15e27c4780f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xce595242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1161ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x185703604)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x19e32c4784f)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 47 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1478de)) (leaf 0x17e2c45782f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x107131) (leaf 0x1c2344668c9)) (.fork (leaf 0x14624c41803) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21c434865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2744d895) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x16ced229c)) (leaf 0x1ea2f45a895)) (.fork (leaf 0x1be17c2b84f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1606b9296)) (leaf 0x1822c456831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea35462895)) (.fork (leaf 0x19e2444788b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x180efa2a8)) (leaf 0x1722d44c839)) (.fork (leaf 0xda1a432825) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1422644b889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de3446788f)) (.fork (leaf 0x1021e434839) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 50 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 59 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x159eac292)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae17c2b853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6354698c3)) (.fork (leaf 0x15626c45883) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023045f8a1)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x176ee62a2)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619431843) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10f195) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3446688d)) (.fork (leaf 0xea1942a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x165ec4298)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be35c63857)) (.fork (leaf 0x11318f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ce33c63847)) (.fork (leaf 0x1021c43786d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1822844f891) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x116a2b)) (.fork (leaf 0x1762744d88b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021f42e83d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 48 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ba14ac7e105290bde5f08bb3169a2fe2166c00917ce2d745df8bfe8597306c5d78bbb057d0b065008ce514090afe60d8ba719ea2e8a15ecb0f162206b215dca11141606c2153c4b10b490a8656d8ae3184d0a665438a8903610a5e1c581aa852b1f0c58887aa8527210c667883c852304fc0a081ae851f101420181aa8333305c533819914d50a361ff83fd03550a26880911083d707ac791428783d63c82142c1eb1e3d09fe0f58f1c84fb07ac78d41cd839a38da13dc1cd1c6909b60e68e3284d30734718425f839a38ba0e8c1d11c5109760e88e2684b70744712425983a2388a12bc1d11c41074e0e98e0884ab074c703425383a63812127c1d31c0509360e98e008497002c6fc424783d2368a11ec1e91b4108ee0f48d9e843f07a46ce421d819e35f20f1c1e31ad9086e0f18d6a83cb07946af41f183ca35720eacd4f03e207546a0421983e234f210bcc090d79085655a8ced157108465da86b91151083e5e1897d1651082e60780bd041312740984207870e1502102ca4515c22aca101c843196e2102100c7bd108107fe42387b1102907f63bf8781184d07ee09a8c0e83f33cec79e897e83d73c5c0008f1883cf22f445f88c1118606c40efca251452309a0eec3130f8e22c2018cc0f026200c409b41d79aea35dc055c6bb0156305a0e9cdfd036e37fa0e8ce1d0f92387a0e7ce0b18ce38320e6ce2b037e38b208dcde91bce317c6de40d19ba2046c6e9400b8016378c6e88dd3024a002c0ed81e91bc603446c98da31b6a002c0f480cf1bc603446f28dc91b9636f46d88da103f2363a092cda718ba36a2068cdd31ba236146288d86801707ec06881e91b4a076c6cb81e71b06078c6b98125039e07440e981d7039a002c887910d1a05002e0058d10839b073468f41d783ba34a20e9c1d71a6d07460e98d46839f073c6ab412583be3592068c1e903b6033c0f181e51b7236ec6d38da91b46364c6ca8d851b0e35fc6b68d5f024a07540e88d3f1a8234ec69780d11a5904966a78d491a9604940f541fb83d2076c0678dcd1b9e36f40fa8db51b4636540fccd7d1aea31246bb41f59b7a369c62c8da883e307c469581b31a5907c60e88d2e83d71d3c60741e99b3206e46cd41db819e079c6c040cf83d207ac0ed81d503a235446a98d4b1a7e350469d8d2f019e34b20f5c1e51ac107a60f18d6e83cf079c0f281df1ac5079e0f18d7083cb35640018d5a83c7359c0da8d6883bf073c0ed8d54839f074c0e78d4483a7075c0e98d3483af07740eb8d2683bb07740ef910d221634020efc00b1a1d07760e68d1c83b7073c0ea8d42839f074c0e78d3283a7075c0e98d2483af075c0ed910b221233fa0edc00b1a19075e0e68d1a83ab073c0e88d30839f074c0e78d2283a7074c0ea9109220e33f20eac00b1a15074e0e68d1883a3073c69081d103a644148818cf883a7002c68341d1839a34520e7c1cf03a2441c8828cfa83a3002c68441cf9a2e07366058d128017301c6824009801232ac00541c7801232a400541c58012329c00541c38012329400541c18012326c0054007801232040054005800a30dc00341bf800a30d400341b9800a30cc0034003800a30c40034001800230bc00141b7800230b400141b5800230ac00141b3800230a400141b1981a302461141af9816301c61041ad9812303460f41ab980e302c60e41a78016300400441a597b2002a0d1cbd5001506864c98006833f2644003419d931e001a0cdc98d000d06664c58006832f26240034195930e001a0c9c985000d06464c18006831f2604003418d92a6000a0c1c94d000506064a5800282ff251c00141719286002a0b3c9410015058e49f800a82c31f74003415f8fb6001a0aec7d9000d05663eb800682af1f5400341478fa6001a097c7d1000d04ae3e7800682531f3400341218f96001a08ec79f00050456377800682271bb400341118dd6001a087c6e9000d04363738006820f1b9400341058dc6001a081c6e1000d040636f800681ff1b7400340fd8d42000a07dc695000d03e6349800681ef1a4400340f58d1e001a079c68d000d03c6345800681cf1a2400340d78d0e001a06ac685000d034e341800681a318dc00140cf8c6a000a066c0070c620012065c0070c5e0012064c0070c5a0012063c0070c560012062c0070c520012061c0030c460002060c0030c42000205bc0030c3e0002057c0030c3a0002056c0030c360002054c0030c32000204cc60b0011025e30180088127177400440918b020022047c37b000902361bb800481170cec000408986620002043c32f00010216193800881030c84004407f834e001203ec1a5000901ee0d1800480f306840024077833e001203ac19d000901ce0cd800480e30664002406f832a0012036c15f000101ae06b800480d3034c002405f81a2001202ac0cf0009014e066800480a30324002404f818e0012026c0c50009012e0478000809301f4002404780f60012022c0790009010e03b8004806301c4002402f80de0012016c031000100ae0178000805300b4000402780560002012c0290001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xec44e48a0d057610dc2428103020203fc39689071222243c16d83a5045e1f1c45b44858366009c01a803b007200dc23b8acb1332272450683b10052003423e8485120e244448783a505b608bc45a88d1184e2d9c229448587a23064088839f08361f040d6817f095e0f6c1b443a5977a0e9223ec6a706990446088810d0e5910de565843688ef2b2c1be87c7178a040c08080ff116e1cb41b1888312220b6a239c5251849114e4cc83fd08a511b65e282bd08ab2cb46728b3088a70dfc4e44451981e0c2c09d444f983214dc64f853a882730642b28412889b14dc60c444b97860af45964443a15a070c857443b804e02fc0218025070a2bdc200cacb08750ea663c82da870b303c182813a86d70dac60c435d88020c8e4cc8aba86133f8c2358fe4851741c48398b43168a06c208ec13b181d02fe05f80370086009c01280350076111c0968039000600a40d9811d004e0094021812d048619b4223828b088e02f457483a88517105c626830915d20eba08ec11d0892306460d836b07e60df208ec4471596047420b892f02ae305c4cc835d159626644e48a0d0762047420b892f088e0a2c4838911121e0b6c11781a30f760aec086832311690a2e223811d082e24bc565899905161f1c1cf435d98360e14145822d0b660d721f9c92b125e07ea1aecc1b0f8e22c45e783f70b3d0c8e5de8bc106fd055e1e886b50d5a0c9c4b18157036206b442387e110250a2e086835c82af0f4435a81568487303c626813482af1ab41938963035a1eb40d8411d959624043f1814707e502fe0138025005200d401d8043025a0c8c5658443051624bc22381b3017e3064121836b06fa306a05fc027004a00d401d8043025a0c8c497844b0086009c0128035007604b42218acb06460a2c49780bf023a24441c282db183608bc1d9411d804e009401a803b008600e401b812d064602fc56584430516000c0d9811d004e009401a803b008600e401b812d06460dcc565872d017e110c145892f000626644e48a0b02ae1f1c1cf411d823a3062225cc0f0da619b457483ae8893090c60c437d8f8e0df2223c0bf0da6303a1bccfb51f95047639786fd13321cb449787c702390a2e626828b181e0de416d4445a05607048164431a1ae10c2221c03500760d8a21fcc0f061604d221ec4b70b3510ee37b8999157610e667a839c886f1c0c5f68999156d10ce1e690e288630f3487043f187e2305a217c7e10f860c5a1fecbe717fd04b61fe812c880f16b42d1412d8da604b4203442d8336067c4e2441b903a208c408441785ba31d416c4415831e06444e244079256101a209c4af0a6d10462058b29167e2efc61341479022051c407440d92e6066c205cb2b19ee2cba203caf70cda0eba201c6f30d490ffe2d6859c8743057c0ac880c86ef2b2c1d0838506ed0ff66278c0e87e71c0c4cc87311392041c15d43f1884a321c21343ef908e1eb440b43ed909221021f2c1c307c90fa6838851920e50f962a285110ab616221eed0c70b8243221edcb690a6d0f665038cb714090f5e4ea89e513910f4e11385a487a3271c67489c4879f2a5461343cda1b6071486e43cb90761fbc41c43c98f8e2ca21e2c92b07650ebe1d78c0e877b17c456583b993320e721d4cc0f0cda0ea21dbc887110a06b21dac2bd173d0ece5e287c7115d0cd652683348763283c5a589c8875f1d9466287668753303c49186f50ec9068e1cf88af03460e965e08c268747220443f81ac8743240437a872e86f71bf4397433d93920cf44ec89db0fe21ff441e437193320d0a19cc7c103590cde11c82d886472b2c1bd890106450cd652581ac866700e45658043007600940138999073a04d4497830b06660cec4e483370fe21ff41014333873e06cc1be8039133200d456580370076000c014872d02220d745a58b4d064215a419987f306e10cce565872d073e059c088899903660cd419989cd15ba2b9c19c8c2712b623340d8435d93920d741b9439f91723374458439d8dee0e3e5748ab6870b244411682da84872d3c25b8538823b306c4e48373141612dc0ab88b91162090c08e8bcf0b3206b41fb8327182d055e088815703610e0641c8cd310750cc6198883886ff28345078c2686fb2f145b088af110221fc15e81ad12f22ca21bdc2dd03f60de648883778e5e33143964113822606c21bac3730f5e1ec40d681b1133a256c4e34373901e334c40643718ffe080a1b7c97713f90db62748c8709d50dae5a78321194214e21b4c9ff19d227f21b1c90106450d760ab82ba86432d3c1904357857a083a19ecc1b0f76271c4e48a0d141e0aec19e8907121e060c38d8c27177a23440d2cba9034a1bc21a6ca5111021bf43524343948a2b8455e433d901e2064406433b8fea200c10143398e5e1cb437e81ad10fe22e445781670346309a19bc33313b20cd2199c1b3001e2adc55e86fd149e06b443f87e106650cd60d9800f066220e44ed8ab7157a1bf452781ad10fe0cce4578b8b0f550cc63f08cd31076276c55b8abd0dfa0cbe52781ac865707142f1432986160b8a193c997064b257c4e3432395961c0c3974321895e14f218fc389070a06aa18ec1b1057625c4502431b89ca13b403c8515035d0a5e1c6829686332f1c4574317836e21cc3d787aa861f0bb411682de860f1f0c41c42fb84420b8a17cc46908ca) (ReplayFast.packedGroup 6 0x76c0f48df91bce37ec6d381f501a236a46f487191aed03466be8d9501a236a46d38de91bce36146c381190e76303a068cda31b1e36846db8dc901a2377a10ec21d1b62092c08d8dc4847b092c08d823d1b9237840058dfa8a5738e472141cf9cb2395c2958e45039d14ae0f18e1704ba09ec12ace391c81078e12a852b047637840f1823d1b9514ae6fb823b1bb637446e98df51bd231846f3423b83c6371c6e281f503cb07546d641e383aa08746d941d5847614ac29681e303ca147c0ea452d83ae35ea295c4d91b15147e6a486731a95142e78480071e1514067a480051e9513f67ab89a51eb113ce2798c0f203e128c80e44f3a03a2bdc80f44f1a12a05cc84b43dd87ba43242d890c687bb0f7460d44dfa1e2071c8794247a1f2002487d423d843a36dc12384d903b6364a10ec23d09be075c10e44df89b2363a26ec037035a268455944db895e0c6a15ccec105723b0a26ccd85088e361a26acde71bd21e343c381b089a7027c04a44d1933e2b2c32489c6899f305c1d683ab0851132632a84c795960f42255c1b9035d12a625c834b09dd129e1b08391067d12963278816893f258c4e7449b918222fc15d44938d6622a2248d0710a3e41ca07dc83d092203ec0d84491907204a441e40b5816a06ba229cfe31fca0c245508c1687ff306c5cf8cf1174d081e60c8565040d0fbe111822503550f4e2a684b909c90f2e28a8517035d0e7e07180e503550e5626684cb03550cf62a3855118490ce6607876902021d92199ca67182d0cbe2d684b70b49069615281ae83472a7c55181b083072aec6658abc830309cc622827682e7153c60c416782e60db209ac3950a7904b660c853f192214e2075cc0f017203ac09b40bf87ee0ffa04ccadd15ce309a022c5cf07a500ee25e853880731e3c3c88c26806f29441974025804a306c02285ed183100d64ce81ac804f293c01340298132009e4ce8ab4804b30640128045077900960968045006e010c0138025006a00ec01c80470006006401481b3181e04d409c8c4d088e0fcc21f818116962d3460c85ed0be226641be8acb0642114c5b48499017e241c19d87f510061eec3e0883d035a293c1988215157a1c7c38d8add15ce276c1d28c27139a23440c181a4817f2664565849903662d345a5833315ba059c5738add159626645a68b4b0f8e02fc1cf84910661059e19c83a3073e068c424816704061cc43f0849286672b2c55e848d07de0cba0c0c027004a010c0968037008a04e41f9843f088e00e401d80190366003460c85ed0be22b2c4cc89c903020ccc57389d913b60f2c3dd87c1057611f40d68a4f042a1c7c19e4333830201146078027004a010c0968139026a313460c803913322b2c2f88447007606cc55e848d156e026438f81ad0f820cca24cc6fd14a22ad2249c6fd03590f7686390c907ba2edc60b4491919a231c6134331857606c44ad89cc8303009401c8045025a009c02183f3183217c401d843f03022b2c2f881b3133227244ec89db0f8e0cc20c0c035006e009c0128043025a04e46078135189a0fcc2238039008e00ec00180290366114c5658999157a12341f7818088a70df41c2c56508a504b60228c19025a0ef20abc841196620fa096c0370072055c60c812d008a00d4021803b0006009401381b3181e04ec2288385062617c42518acb093a266455e848d149e06b43e0833b07df1f043f083ef017e0aec0d889cd031e0f620abc15715ee1002203ca97152606c21bbc5bf08410d764688c2682af06cc01d8039006e011460c815708ee17c45658aeb13322af4246818082af00e40d98027004a00ec0218035008a04b42288c0f0276055c0138025008604b41c24157925e2b2c5758bef13320ec44e48abd091a283415d8099035a0e8c3f087c10406212405f890f03460e9465e88b6817f04441cf80ff02021cb2022c037007200d4021803b000600a40128027036602fc0228139080e306c224837718362b2c5748157182e16cc11686f7183212dc1ae859a890b39d474542a99d820aa476143078fc20c1a229c36707a9101e0138025008a010c05f813915d2101a21dc6c51169101e0138025008602fc0228401027304e46074045808a306c60c85af045a12dc2d08c990b350f9660c84c30aca11321edca6f182d0e865b2844e86d725f45b08368831b12c42034181835a02660c0818d138d011605f80370072010c02380450076006c0148025004e06cc21d809906d62bdc200436b8f76211c60784510276128424b84a3125e2b2c4cc82030fc2306417f848506d60f4424681ad149e0c9c4b083a1159626641b589c9141a0f4460c83b1149e0c9c4b08abd182e2f8425783e5074a14e4483854906e630943d985130b6a139a1d0cabd182e0e845f084af07ca0f6c29c8549184a071428985b508a6139c46387b30fbd121642387bb18322f145b0883b09222d3c29c84bd16622ca40b08979090912465e283a107ae102a247c92b0d9622041d9448d8dfa294455d4485874622da23bc8470fc21eb440943a1874205844808911116e220c16d409981322bdc2004099887602fc021803b006a000c0148025004e06cc607813b125e02645a7836b183214e429d8b650f8e2f1425e8b311652065423b81b0813310ec0218027004a00d401d80bf181e04ec4978099007212742518acb1332))) (q (ReplayFast.packedGroup 6 0x86c12c827d1e5907e60fc8f6a8437178410d85f71de517862ef85f51db9177e2ee85f31d91177618f85e91d650c7e18f85e51d3d0c7e18f85e31d190c860008979140e26cc4ac431f84be178473b425f849a097c731424d84ae09347264033801e00340d98063063e00ca109c32118310836428820d042511f60da86c308f9137e5fa879683ab075430b41f183aa375c0f885df1bdd095e0ea825709be37622b9c5dd0ae518462ee86108c1b1834308463fa0da420231ed06f20fd18ee836907e8c73411c82d4637a08e416231ad009050d18ce7ef8ff68c633f847fa462f9fbe3fd2316cfb51f9918ae7c58fa08c533e347d046279f1a3e8a312c26d1ee907ae77381ea8c473ba40f546219d7e3b4a30fcebd1da5187675f8ed48c373a54754400b80163a0a30cc00b1d01185e6eb825683ab185c0ea8dae8c2f36ac6e14613a1ce184a13dd0e50c25097687390ec84ab439487640e181c239aa10cc0e11cd1002e070800b1cd9078e10c8e4e81c3185c12a827b04ba03840f18e188c2f086472a461584323942309d0e9048d10ce86c84328ae743142b94611a18615ca2b8d0c10ae1183e85f85708bbb424c2ee460da122177228fd08f0a3d182e846851e89b3422c26c4609a1121362303d04b09e7181481e4287a0360a1a142d0190509111680b844509e64092222c445206518163018605202213cc8104605888a40ba301cffb0c033f9c2ffcfd10bfb3ef42fdcfa90bf33e4c296cf7d0a0307e47b3426d9e6e09b2134cf3304d1096e797825a89fb3cac12c41f984fa13f42808f2903f23cfa280c5011e9913f627e8f5a83d73be40f5424f9dee093a10fcef5043d142e778821a84fb17dc13e850b1dde14b477f450b8a163c322fbced90beb3b142f9ceaf0bd33a6c2f2ce890bc739cc2f0ce5f04bf093472442579bda07c2126c5df0bc2097c12b8e0f1bd609322f0ce391c75177e6ea84df9b5636fa0ebcd3b03ad0a2669c81d6848f0a2412384df21ed091e12390fe85130a242ef84df21e9177e12390fc8bbb177485584f1213d177622190b68a3f147c85484f12139147e22190b489b3136485384f12135136622190b2850f0a1c2799028850f111481b4285850a13cc8134285888a40d213fc27f09e6408a13fc445206109b6136827f03f23d1a13fc5011ea909b627e8f6284d309a413681f91e8909b62808f5284d313f47b0425b84b609a40fc8f4284d314047a8425b89fa3d7a12cc25904b607e47a0425b8a023d3a12cc4fd1eb907ae0f582590a5a3c1a12cc50b1e29093e143824f0a5a3c12127c50b1e25087e142821f0a5a3c0a10fc50b1e21086e13f821b0a5a3c0210dc50b1e1d086610c826d01c2384c12d42199c7238fa0f8c1f104d209641278e1083e338e471e41d7843e13640eb821b03e2086428f45a3a1422d8c85144a395ee128c6074165836e06140b2447f9fc63f94229847e894f00044d0897912b112960da86a90d4910b600084a68807212c25240bf98360fdc2d680bf18fa168a0b3c51702cd061e0db818702c90ff60da8402869b06d41a6400980120ff20eec30503b90a5617682fa83cb06dc14a419f8336067c0f2842c86270c4c60c45db88ba323422f44d381d206d405c83f90456134a2ecc461189e116a2e8c73119761cda2e4cab519922af2121c243027110be588842e81b306e406c45a18b42306a210c421182d170600089588387070c5bd45b9838a2f7a2d8c1c70c0116ae5368c16859b2b9c166433f80020cfa2d4ca6b182d167e00186968b3b06dc0b2441f883e305a211c423182d10962128c16885310a460b44ad838212b2213c427182d166e0df87de812b06d404a4599836600ca1c1c005070506a60df81a88107000c041453f8a7e306229cc539183114f629e8c188a7714ec60c4593836e1eaa196c007065915062a08c188b232e8c60d458f973e306a2c6cba91835162e5d28c1a8b132e8460d41338266303a098c131181d161e2cd8c1a8ad306d435242538eca303a11dc769181d079667589ca81c3094c0708df10236379c6f48df30ef6303c6e98dd71b8207946d380ef1b5104966d387131b5103862b4823b1ba63744092823b1ba215a407081e51b8636ac10f84d903ae086c0f8851f043234e461d8d3a824b36f46e0812503c903866d380e11b5116161108583860a0b92203cfe3080e3f922c0cac70e0608522bfc391072606aa2becc0f062a0184098457b9cde213c7384579897606aa2bbc0090bd6183209bc137181d15d60d9899b0cd6190a100c8470401147e28f8d4c847708ec6ed457387ba433a2b8c3dd219915a611d8ddc83af075c6bc44d989b236222aac27518d209e21efcf8f07be3e422a8cec1118a3b0a2a7cfe315163f922a3cec111963b0a29bcacb004e2ad44cf81ac8a67269455a421390aa084c0d88005035d14b677e821d1df514ae7678ec118fe3b0a24fcf8f14263e4223fca9b184d119e15d849f0361118e5d98baf184d0c4e29f8c8f0a6d092e1a985bf09c909061a7851509d108fe17582e0847b19344e3421d862624cc60741f585e20b6a0f4c241047e06aa0edc7c71071074e23f8a8b182d07460d98642839f1efc45f88b2839b28ec51b81ac8277303c0fd8c4f0275034623384631849033e55b8cef1565002e0e7852b039a07440f18e1b03a608f410e800b019e) (q (ReplayFast.packedGroup 6 0x6c23f9cbc50b1d1fc6607813f016604da34cc5450d311fbe24e87eb817a115a3efc99915962ada03bc27100ee09d23eec143028a30921a3c3f506ca0d1a21ecc1b0b5a10f23edc54b04951f66034805304dd0ed660d8bc50769108638587e90cd219e220fcc170842107a3d6cc17014e1eb42df8421992a10823ebcae90e1e2aca3eac1bf03611db660b8bb50ed91f4e1aa877f0b8113ce3c886ed03ae1bac14484f28c6b1e4431a427f8dda1e4413f46098b46182213ec2890dda1e440eb86eb04fa419a222c79108891856144861489fb1bac27e425b8dd6096a134c6eb04d11896375862484330a2410c41e38512078a126c1d705120932070c28901c107e60eb82890dd607e218fc28903ae0c7a2eec28903ae177210dc1d70dd60a2410d45e183ae0a242f045df83ae0a242ef8eda84bf0a240eb825e84af0a240eb825682370a240eb811a8c37002c30d460d8b4618322b9c5a30ae518462d186108a3f168c28f460b8b46182a31cc6ed0c7118de3768636850b1e4414242878f22402c14347d18dda410a3e7c6ed20890d564b38355182d06260c4859c852b0c1414a47cd982e06b43e6895f06651c6e4bc871a8f9b28fc52081ac8f9730642b7844c8ed72b1c3b547c98cda2d844fe47b39d820adc76147ad982e029c2df841e8f570bb416d47a9978a1f1c45b47a79bd21dec6f3443b982e3eec184843a86070c0c17047a5860a037c16f47a383ae0a2412f84850af51e865638701156914ee2a98539194214ea3cfcae1157d1e764cf879b95862ad2394c5bf0e511e6618182e28f2f0f7c7c18f651ed91e564588cd7115d1dfe4cb899b0359186636288b280170a2430c87951cb607dc3bf800a8f2b086400541f783ee3912376cc19207212f481d42899c1605e470641d783ae195c14446eb8dd61bb460b4791a01e2b64806477f83c60382384c7090d9615a22a1c5650a851c3638686670cf1016602c80250b31063660d85cd03191df6241848b18491de656685c88d071d2434181ae8bb30d7c23285d88eef256c4b785c0832b0654598477580c2303c57447738e121c340d6477180c600f42cc476f99721cc23b6cc1712ce1dae35c833287fb1b2c1fe476992fa2cd23b3c30b082d065e4e48197138d1d9632b85988da301042cc43af981e1b441d74763908e1ef441d4195832a2ca22d3c5c50b4e16923b0c2f105b9171e60c854d0a710cae2e3832a8407211c3dd82028dcf0aec373475f978a1a1a372c6e5139d1d7650886ee83ff211c3d881ff1962205a3adc54518491d6618182d88eab211c0d84753a0f641f41f4905d20c91ca6053872889373b044678ec288773f0c7eb8fec83e30aec24d843a83ab1b2c457411b83aa046c0f847519eda3e0a3a7c7b10e9724241084749982e028c23483f083ef39bc0fb8e7088f73f8c23d8fe48e8f41448324745981e02f4098474391a606c239fc25504f5035e0ed87c701ad1cee73788551ce11cde74c8ea08e571eec45b815d10811ca60bb82708e433b044698ec283473f8c0d18fe48e3f05dc275410f87b6043c199471b92be170238cc235046e06aa37dc2ff05b91bce114822b03551bc65008ce314051bbe3298b4f0d7504ae095816108151bb679283551e4d1bae79289671e4d1b4e28986d28dd31eb42c940d781ae2102370c8bd0dc11b9e0d8846712c61b9665889cc8dc719b46074687917e1a1a370c8c3184d1b7e7ed8ff08dbb3fc480246db8d9e06b236cc30b05b10cde18283368daf024461246d5857606c44b88a0683a7074c0d746d38a223092366c8c103611b1e1868c248d870c1460746c18fc21f940d646bd9d423ad235dc9c919c2272a35bcc190ace1132358c66d06d51a9e46086c911691a9632889c90d1a03e465c87348d471aac2b446458c8a0742350c7bb117e22da34fc161025e22da07ac9c701ea273a34ecc190a9a04b234dcc1b045a16cc2c346938d26306234cc55d0a851a5e56986550d2b1ae4484872e8d2715bc22646918f8e1b445e688ae8d1f2404342468d81f203d4398468b91fa19ec47c468981ee2032343c7bf116d1a163f188f88d07305c1a884650851185e15d88cd0c2d1a0636287730ee119fe5b081da8cfb19240e841918fda1fac0d640fb93fa28040c880fa8cf71fa43f381ac8cf319340e84677896a12cc0d5467583620aec4b98a068ce31b1446088b919a222d2337c95f094d15e625c85788cbf05dc2ac8353049632742714347868e0cfa0c6c18d183507ce1a5833e830b06142ce41ef83de07cc0d7465b814e1082325c5ad0b49190e2a5803a8c8300fc2cc461786fe231c15d46079fe23fcc1848fd71f723f0a302cc1715860cca17bc2b704dd081e2a58c19095e081a0e3cac9038e242c17b46038a960e1c29e4601a09a419a2ffd04d20c109fe81f901304fd17f67f48ffc8bf73efc7ec45f99f7e3f4a2fbcf951f5507e60fc8f7e8beb3da47bf450b9ed23e1227ec50b09f917ce7638eda863f0c7c75845e99d3a3ac22f2ce9d1d6d09361268e668bc7392c73345e1849a3982296ce4b1cc1140627990750c0e417a279c27d0c0e418a13ec4f304fa181482044f389e6413a13ec27d04fe180c80a427d84b218047ff4259843617fc7f5421b843617f47ea421b843617ec7e0421b843617e47d6421b843614b47cb421b83f214047c041f983f2) (ReplayFast.packedGroup 6 0x11d454f87d4904319cc09c431b835e0d4418d47eb8bae1faa1c1c82105f20e0c0d747ef86ce175c3f7499388d202cc2ed438387960e0a4c8c0bd1311263e10f8ecb1dbd26361fa81aa9317234482849899312115a2ecc1670bb1262664a845885f70bac17d458d8b1a163a4c3c43b11a1176617c85d908ba02cc0d7476b8ed6305a4c2c16d09c9087e3e7821e89fb1f3c27e424f8f9e093a311c7cf0c4507ae3e781ea83f31f3c0fc498380620be24c0c5bf02ee138c64e84e48b1b33642c647d58faa06ba4bac359067d03ee57480fa92e308b4176891e8eb317b43ac496f92561f1c362879486c325fc1b087c892db303c05e889087f70fec51e8c1692d7306425789698a9a14f2287c18b0a1d259e0b981970ca9259601b81b70e35258616086650ce9257655b895b99ea2aea200cae90801256656986550e5d255e1fd821492ab05dc17586f3013e09c24a9c1750a2e13aa39bc54f1f9d0ea6767852b0aa21cda196c2dd07520cb24a8c2bb08ce194c35d494f8b7e09c24a6c17309ca12f625e8c1891bb199446e45539832154c29c47598606315c3ac494b934619ac4fe4183958626640c1494989ee41722ffd079209217fa37fd07120e62d1437f4947843a0c6240ac817196220524a2cac3128121363e1835690931994425883c8543212442682a0928701e4276494195c20c8a2cdc7b1117e211c2cd493f8f8a164a49ec6c305b11e2660d83af0b1d1e0e3c1878905151f3e77689111dd503863e780e112763992070c0e11cf924ee7378e7118e2396a49ccfa71f4a0fec51e8c168dff41c440290728cfb1bfc33e470b81ee06c2383cb6308990216138808504e51916639826e8ad3267c322405f8e0e1c2c0d640538d5a15a2026c1af034a0294029805f009a036225fc1e9097e16721d4c3a905b9210e0e68842926f0bac37982da926b2f3c2e68b2892672f1443586870d9a22da498c713006e2aca497c6f511f124a646889279fda3fbc2a78fcf0bf12496176839f05b50f3e54783ce875f0fec51c8c1684f3303c57883ae84ef09dc625827892433b041598ec2884f305c2138c4b0851247e16d8c5b05c1188660d85af0b411876310861d1d823b0c75c8c7f1d59246e3fe82d8922f1cc4083872e922b0bb411682e4860f2d8418346399836162466e858c8c6f18dc2f88c188c6f2fb416d418782de061a31ac6350c710a1e143863884b70a1c31b421f843e096a10cc2191cf91f3e0708e7e8c731f3c31c44458f9e415a136c4451fd2400a134c2690dd609b47bb485f84d23dca3e8c2691ee1111622287d0850b401c14246f981de1be4607471381de1c4c607471181de1c4460743b799be0eda3f9cc1b045e1fca3b8c2ed0de60b7a38dc57f035615e442f46038c06306232dcc170b7e196a386c7e50e1919be06e87708c9b265c38d453b8a763062320ca370cdd13161c68640896712cc1b281f2868f0e2c26283468aeb19342ba48058a522012216c4b907ea0d2c216486d90da1ebc3f38592840f081c60c42178156085a2f1c6150bc52436356834d8d9e0d32485c58b120b17c460c4903981e02c409b48fb843a0c143ca48f397861632477cc0f0272316c09948ed8caa0dcc0b98579025906460c888f88ca319444e648eb8e0623a648e887b0d1d1c1655d81830e0a0b72473cc19052e23962a5853891c7401414248e180ca166246fc2ef05ce309246ec84b107d236e03181388f6b1ed437444bf897e13040d54451981e018422848d981d203b40d548d7981e04dc61f813891ab18d431b4275958e2ae208ecc0f026e310408e404d809a014413a48d39fda23463e89001088910fe0a5877b181d01a66078067087d017e02f806b04e9014e029806904e9232e3998cad0e691d564258754918b37a46f3814b0f4e303a36ec6dd050922d67c78c931f2117f62fe827e916328f41fb8c1691571ffc01ac99f0069168660d85871932168244fcae90cda2802129cc0f15d2094a44ec0ef0ecd225645a8ccd116522466078305026d21e637e86ab10d221e2447c8b3197e22da445cae9181d1ff638287fc840b0814663834291132af46638ab28ed72ed43b541a585460692441c5b30b490c663678881063121f65218a47035921e652386cf0ad121de7608ec30a8e23546134859801a0e3401f885890df16fc1a884da8eb715243ad452b9da214ac7568eb490c70fdc2e7832e90c30b8462b82d890bf0d841fa81f290bb2424428485b81da16623cdca390f3521660d5839f0b31215e33587e50c8e074242ac4a315d200c2429c49b0e4206c22bac7e50ae9214656586550e61211651c8843958e2ad241ac0e9106920de16b8ed688e741c4839849108e520d605c809481b7036c06e81aa900b149c0d78b43100920ce3e79054876f009c55a899f076d20c664184248c0715bc301482f8a4e06ba416cc1706a2208a414c13118aa04ca22dc45d1912116a411cc170852311c211408d811a0f9c0d7482186a206ba40fcb33199e2cb240ec54d09c920660018475035d201e0b7827089eb05bc2ce84f509d5201600181b08b8325ec2e0480395c20daa3ffc7030ffb2b2c55a47f782de13921f5c3eb184900be017813a841f2d8410747f5835a0af44bd899d0b810cb610e88b68287050c19643638caa0d8a027c1fb009e04c20cec49f1f3103d64e780f5033a)))) (q (q (ReplayFast.packedGroup 6 0x2aae3de8b2a8b0723642c143338d5a0cca350c8b919861a82554c11b0a592a9e7c38aa59f3a27aa13ccc0f0cda24ac13c4aa1a0a6419483e860b0ae609743098a4b0c120fa483b4a9d9eca2742455c6ad115524a62fd892894bf19cc41d49d59fba3fc24e8c50b14d2127a218d077086113f674c85dd132a275427e44bf9d823b0c15c89d0841b08347374017802e004c25f4955802a00344aa48598152297a0c3c4b50452061a311c011001e2162134c62304d107ae0f582688c4b188c31249e783d6189212ec43304b9095621982548c5b279c3164a9b93ce3f224f5c9e71f8d086610c89ea81c303844f5424f9dca093a4f4ce7b13d11b5e66c86d6953326643fe4a178e26285a4b3c54b12cd21be010801d10dd1f4e06080c30fa51abe51d86ae89ff13fc82e403381ba00ca3dac7e10f6910864cd842089670fd425948d791ae10ea54bc5210a460a424ffc9ff20e52a5602e815103f5177e2d7858689fb177c27e4a938a4614840d74a5594aa41c2548cb3b20e502c6607843f01611b767ee86dc951f1bf438081ac8b4316b42d04a0985d608b417045e5942219945044485890a179239fc60b0c121cfa23fc60b0861001e238800708fd27b67cd89ec913f0aec44f45719bd205446f344318ae61824219857104ba10c43094457893a115a52fc0b714bd2a362768c6509cd2a2e332859e92c7258c50589cc9457379c0a98a2a950f41c48398b4509a929fe33886870361073e65f81ce81ab03dc06a883a94cf299c60745f38be613f2255d07120e60a2c2948527095529f622290688be729342f94805968a00644024a7b92f21f22078c0f10e5d29e64bf8988833b27b40ce4a779f0629a253acc0f14e70c1417d455782ee155c2de84e49437286c6074a71983612c44dec9bd183529be771824e94db17bc116891e89ff252427f89b494d739e44f44a598e76214a0b5c6f302d5115e2028456841b083473846af8d5e2962534cf9913d9299e18a820a94cb306c5e283a307fd20862238820843f3b2c10f445b80a201ac22d4a639586172252fc6fd1085296e7e18fd694b321a4384429581be0a5252bcaa30dfd115e05c8456843f3e0c76f821f1ed92956493907294a712147514a4d890a17a205ac2f901691f567f18fe508f61f523dfc7bf168a1152525c571086129267b78f828fab2a8c3ea4a479fae290e7cc89ed1f8528de4f2800510a528d600284d488c3414422ecfd711a502d6230845d06b602d2519cedf043d28b62428ea31d6928ae0aa8c2493e302f42be49278a4e14a40d748d79f8a3f5c49389f11fd9131605988d683a3018406e84c480bf017c0d6866903a100ce01f80328cbb19cc09d458581be0bb42c245698cba15a23fbc5af0fed28a6223813687bf0f7c7b245f78bea17da513c95f0b81219e4338869035920a64148c0e81030b6404082da84b3096410d8fcf0a9e17f23f9c22d0fe50c1e3368306944b05bc2ce446f8166052423780d883bb04040ee45938f82164a511c2fd05ce0b8250ec0991575286e3ee813a9433212c3278810942f1c0c37b8337181d281672d8a048e672ba455d40f181e21cca50acac70e5d28162f08a048e7f15cc2b8873e88eb11ec0d78fe308ea3f92502c4850af5043e08782ba90333f8c7f2847b1032068a1fec6ad07f9279676089c11d8505ae0b5859c90eb05dc13f47cd95a61f32439c9e503611b5e43988750f99009601286d683f307e42fb44719fc611c47f24a0181aa1cb24ffcb3b1682309a4fec7010c921cba4b0c2bb12c127de5a181b08df728bc5708aba85d30ba437d49f186123ee239fc43308621cfa079c0f3107517fe82e90650bfd183e307843084ff170c2724259927203bc4db87cf04fe1bac0eb828904b23ff23d1c9b701de1e8a279c9b701de24e43e784f289b324e44db80ef0f9e168c14486ed0f221bac0eb850109b109f649c89b701de1f3c13e45f7927217da316c9390c590de649c8378849b03bc12641f981de26dc0fc431f81de26dc18f45dd81de26dc2ee421b927226dc07787cf0435178607785e08bbf03bc4db85de84bf03bc12f411b81de046a242c9b70909186e4db861a801726dc0058e951d5510ce4e184328863270c21849ed92723eba4f5c9b71d2127a64db8e8e93cf24e47d849e592e619d465a8a0293bf1f1459446d780ae1662366c8bf0d9902c6058813289d305b42ce44ad82fa1672049c4e90dae139404984e8808f011c02184ac93ab0aa47564007800e30924e8c2af1849273e60c857f0825060e5748182939705bc4a740fb867203ea4e2c177129d22d67bc88b4938743445e790d28a573aec29549c1856e0acc0d749bd845a18824ddc16d030926de742822f1d0d26d62768c6909d126c60a88792935f054409949a3906641a24d0c9a1134606b24d6c2f90845241e4838850932b17cc27e481f86a6207a42bc30511b20b62150c2a1102d207e2d684ec84af1c044d188568343117c62984608327064c0d0881e833712244ca412781da15e208cc0ef024e04646e98de704bd05960b78164824b095c077cda71b5204940778c0e831f063c0cd881e93571f447c3471f8a9a1c7a4d4c4b70c411e9e0ba827284af095c08d87a71ba51c364cf870c8d2324ac34849a785d608b416d499786aa0d4c3b54995982e0d4c3d64241869e090463484ec8fab) (q (ReplayFast.packedGroup 6 0x212c1494aab968a2aaa544cc190afe1a4a542c6c915122a12439c6710d0e07c44394b71983215fc2264b6f979a25f45954a9781ca00fc4704407952e1f72179c2f30b61074e203800303a50b7610e891d05b92db60b98b630a7d1e565e787c70f291a9e35382ba935b01dc4d64b6b80b604ea250c4a10aed2da62a68b0c96cf157c2b68c2496cb284416044e9835615e427443d386960f4a2cbc22f0b2d23ce5e188f319b2163a5aec2ed0de60b8a5adca4516b50f3e36483cf15092d6e565870112812d4625e869c8b2f165c2c749bf835e0f2c4df4b21852e16021d5c657075627324decc1b096e17b44de4b1d8f0627fa385c67b101d17462e889170e151f2e60c83930f952b9633b8a2482cf15340b34729806e306a2e2c2f50e51056e2e2815a954316fc5a84a3f92a6321428b45df8bbe306a361c6730cda1b0c0984a318bda0cba4b4cb21181d086610c8e6f01c2078c7228c6f1ce1232601a8b1c81631dec05845838442160a455c0ad115522e65618ae4818f031c45c45c1818217020d3c1a711911fb65f6879a8deb25a460c45b3825e16ca347c6f50d1d005e00780168cfb1fb433e447f954211fa513ca31144d036605180d88e132944384416589760592326ca3f0c9919be1c9866e83a7074c7f143a9814a0ea2479c8f3183511662eb84588d47294435149f193e2303a5aac1770ab2092a4bac97518352d4e2a5853c92eb0e8c1da45898b12306a1bbcc1706a60dda1a0c34112e90b7e488890105bd2a361aa83d0943f16fc1a58a1e937f0d4454649b9937e0aec4dc89168c8b05dc2df8645138913be25781af07960d4427741d39fca11ec0e9465b982e0d4c32d4b51814a09ca5a7c34b09cd2d2632a890f0e61033e57480ce8faf11a421246d983d2236436c45819832152c25b8538884f0ebc51c842689bb2fb42c0405f8dea017c32384dc80bf1f5c4d08a4f00bd2d1e607849d02652cf60d5806503d92ce60b98538830b08840b78184966f128c55b489f9332227a24dc57f07c90c7e18f849b13291c264408708965f1c3421781ac857f306c4358bc5057d2cb605580a706c52c9e297859886df2b841b74b259fde23423ebc9a10fad2c860d7829100ae04ea58ac9170ea9044e51c8c1706a22c5206dcc0f01b6044a58fca131391044e0d58061027503c607881128317062c18a829e959f0af40d68037094d160651c85808feb29143fa42b98afe0ae23b5cc1714721daa4c2c54d13092886607813f159d25a62b78968943f05dc1e9447fa0ba414c83285ff20fa11fa418c99912a1079e5108a1f03cd0ea660b8831084501ae7508ebb07510156035805508452c760d687730cf1036623480b3027e0362129cc0f12561bdc3368252963717b4485417b8b6e05ea003c0071fc519465088650898b303c09f84c493ff27fc8384b19897a12dc2c843ef8af20fba464c8c90c2d2c3660c84af0ace14fa252c10109492b8e7b28ae28d6b1ad45864b17813e025258ac3af08ca208a575c22b0f55256e2a68c1891772f1436288ba8b732bac60c426384c6094448f446388c616e2369c95b0fbd0c0660783cb0da6016c180814d03f52c4e60d85ed0d351e9617682210f4928863708a2103cd2c3656986550e59145e0ba851709cd2c2e35689588d1f248c347407382ea01cc27143e1897e0f841574b0598360af4582469f8fd21f9c0e6869e9287051c0d8452182de06aa28dc51b0a421f7249fc94309c901ce03e807303d922ae15e893e856705d4159826e8d3f22ac1b142f781ba1662050c0a105ed0fae1bc862e87cf1ab446541ef83de07b215cc66f03550abe7608ec30572279415783e707d516ce0b085b30d3d1b1e17e86c6902727944ca41218242204a584c9590caa214435a814710222c1e0cb870a95f32ed42c440b1981e02c457c4b0597860ffa0b2c22302c90fbe0d583ef02c924be480892e847b267c11e4b0380f209ba0bdc2b104dd005e0b4817b002d16e62dc8c2696031ae41b142b582e614f2158c2b5056206ba57fd0850c15056e2e58c248107056c04145c1857a170248ac5ed01be24523dcc7b90dd12a465489070922b0c2c48a464d961e19322c4c58b19ee162257ececb049d2a4e6f48de702a223145498a2a95f7265457d8aee954f1f445534afb857228aa57cc151035d2bde36482ba95eb21dc4c74af39f3a18b2578cfb90bf12bbe4ca855109f90c7e27e831f0aa22652576c5ed1472306a575c4b711cd2b9648882f10d7227f206bc7c701ae06564578195116d1d8606f876095c73de424f85f688f32f143e383b30f52035c0cac1030329083639087b30419001e7f28479000d2b7e10e8416832b2cc40ca869f03612b66379892495af0bac56ac6f3123d1b8e37182529117037c44544ef8a9a05dc2df84ee95a3214c00189e48bb702e42ed425d84ba184a302c95f0c092b3e05981389593173c14785a4958b2b1c39948b9857622e2560c9a50a7128ae5158de88d632bc4358467d8cd619f255cc2bb0cea198c16042859fda0a1224dc49b09a903ee607892315d203ea559c85f1f0d22e63328a028d431eec45f86a08dab0aec36a86650de116ce66188b8807337a401c8de6808b16cc1fb804491171c4c4454a09934e316c50447338dee1cca558c71311b2222e4458aba8b070bac2c14aad8f8e065212ac25504f5) (ReplayFast.packedGroup 6 0x23c67cf89ea91cb3e7c54d462d9f3e18b242fcf9d15350d7642f835c91bb217c7c447d18fa20d72458c7d11f11093e766824e90cf3b34519421984323a923d1c2191d4d002e10c800a81c3038475245e981c2002a2f1c7a30bd1049609285e28c2b049430a411b8236178a3e1c7c318310ea61d48c168307060c60d47d790ce1f5a3bfc77f183122ae5908c18914b004c572449b89363062443cbed11d5112e588844a9107152c44143178fc20c5a234c6f708d1117e522845e87f729141fd4019803e0062111cbb516ed06261118188887b0fdc21e44a1862212823cac9a918350e261c48a968b9f173c3ca486590fe22aa063c0c5018d170605785c08b1b163460d467d81da0e3401243fd94820ff22cbc4bd0b2d18164cd867c81f703ec60741cd982e1c340e6860503591e7e4cc879e8d4b1874352476f914a0dca352c6a503d5017e34787e315d21dbc443805e9093046c30a482f9d5a154422447f797da057e47e88650e06057a279cc190b4e13ca2a0c55b0a8117762ee8aee8ba32b4c2e847c3895e14f427b89b488971f0c10740d381a62802121c44b105e139a0fdc243128e07ea100cb61109208040d844c189821fda44cc7b90575060603f81808eb71d6c60b48858eee1b32441c1730caa0f423adc465105913ce5b3875b0a7d09f613e84f320f121f6607806714cd023e04784e48d370dfc04c8a06851b306c146869a8b83030c19a85c090db20440bc817309c90ede47883b690c7037c3b3484d93321b5240bc4bd0625203e32a89168fdf17b44314043814e253a017c043005d1fa645887e7875e306a3efc7130e060b623ebc1ad0f5e164a2d2cc190bda1132261c5ed098616922faca6913da22d42fa465b982e122432d43fd91020ff22dacad30ca10cae2da832a8ceb0aec1608b610cca19d2191cae906451f4e26185ed06491dfe2bc869c8caf0af460d44c78cae131a3b7c885124624ba192c22d06491cd63b787348e63212466688dc8e2309542f8825c862f1f0418b432587ee0c92340c34f035d189e01b83b488d324ac34043fb87f628e431381a088bf0fec51c845f08d2305a21cc4390e651a063368ae90d011c2e72d857b0b351a960358a6e8d3f2c54408468b85d60b6a342c84d159d156e2ad8563184919e656584988757128c5748828809b0d541d540198032008402643a985f20ea40d74629940a17a2313c465182d185e4be8b61129514b652283af0fdd0d763138629116a3e1a0c8cacb0e062fb401384990321069e092852c822b283c50681a706ba185a07ac11501e9198e43e82d28b4328840d7459b9cca29aa2a1cc1701a2208a1f3cac70dfa0f9a235cb630899057e48e8684825304a40af845488c710046e94241848206921edcc17145e0f6a05fcc1b0b9a12c405f43b9870e0ee2224ceb91d9d10862b88a36874b1eec2cd4253888e094a1cdcf79093e29da0c6cc1b07ee063219cc713145e251213aca3904e90c962e6888285af198c5b242d395962502162cae1086d00a60148c19096e12e425d88d9181e306c20040fb8cda03ea083cad3064900b658789790fa500a601489a50a861ff416982d70b42305c224887b05a60b5c2d08c170892293c52883fb0a8600a438882c5005a2b2c19c402d805a1f7c2008add020e27145964107981e305c2df82d30e220b141b1890110a219ec32a8b2d020e085c47c894f13961afc0b1817911b2137c40b808901ee26c44d6402d8a861c4406f8c0f15d20e3c56680df181e038c16982d70b42305c2248543005200b44d287ad069606ac0db893108410ce616982d70b42305c2248a4f14a20fec2a18029134a1c4455b838f15ce2b7460780df11fe0e6c2df869f0c9227f439880ab114622641d287110a860e3c60782d305ae168460b84491832293c5288a1f06710e96385867b0d16071c33c8b4b02c6276c1d2809908c60e641bb4463939a0d544da8423168211ac231469f8b42305c16b82d30892294401b82bd0f8a21b2310cb630a7d0e6e4ad839a80b7303c02d89ae8b43150c01489a505ae0b4c388879b0c41150e16b82d317da1882224c5a118350e6e56589010caa245c4d2839b02e6272415d8621028e2fb43f387e9006e1ffa21ec5ad054d0ee62a58542867323640db833883070af4479402988920b5c2ef85c7167230640c18c1705a61c44565802901be303c1dc8bed18360fdc21e40299596195447e885106c6245c355869f133a00a40cb86a511ea250a34fcacb0caa23f4385867b0f621ebc4088035160d112616b8b390306305c1698711058a16fc596844904e10e3e4cc838e889305e42e389010caa2b2c224880f0fce1fa401b86208893171c0bc880f11ea08520c1c2d705a61c4416281830efe2ce42e389011602256432a80ab0b5e09c40bc844911ea203a224c9010d3e112432a880e8eff306c26e45df91ca30620c1c2d705a6037c6078183147a28e42ef44ad814e272c38d416982d212b20c4c16f03111b8e22380bd181e248c38786e2867306b43bf867c85630ac419c82b105562d9a19ccb67055a06ba11dcc170b5a1a0a051cc1701461f5a07cc339047603e40d845938d82164a5bbcc170b860d4c20f419b8336305a153c5cd054d28262f68a088da30e343684b75916e040c457450d8a1a41725b9c17902ee0dca073c1b10eaa039c41f42938cc2))) (q (q (ReplayFast.packedGroup 6 0x30642f68861043a0b340e3823910d62f1417e830d182e0fdc4e184b70b5a0bcc2d384a109e603443be854303820fc41aa86e1015622dc38487c5159d1a4e60c85ed045a0e52310cc19096e13ca1cac395099613341cf87aa872b305c1fb8b1318310e2628a8c190bda18841c483870d260e540718aea8c4330642f685810a2a306452589c30bda08b4430821d047221ac338875f15d2269464784b70c422ae2525c9bd183110c64d1907b0c1618c446988d520a21114832843084fb2f3451940ef84fa03ba3d5c5150f55290606f83288eb329342bd423984721d620fec1fd0b3d28ce4be8ae11509217e24f885e93d3127c57949c398322454607498b91aa262a4dbc3090c62275431ec25b0c7918ce1e686328f233f0c3c8424d91a209720fbc11b03ee093230dc63f0c35184e82884450b461d4c1e6861293171b7c31e493984f60952468c573106718fc2f483e920b91f3e469860b20a21d4a230c60b1f8611843a947919fae182c469907b0ddb41442d146eb9ef2127c315439b9eca0e6a31ec63b11c60f344d1863384ba41ec308461f8dbe187646a88e30c76268c30dc3cd20f6184e12a86118c1609ea307ca5d14c21b92136cfed04d91116222863c8c1b111483545e9906618f22d1c83320d514ae7ee8ff28a3f3f6c31945019fb63fca278c5e90c3d002e005861e89b3186c30f44438bd21872219c00b0c390f7630d861c879b42e43064289a172184213dd0b90c1d091e85d860c83af42ec30740ef89b208640f18e65034e27a4750852b14de26ac5528fdb1fe2238c41990691d6a263c7b68f8314d23f0c7eb8fed11a24144832907d0a3e292c005861d0c4a1f441bc862f11aa18fc2b980ef086643ba077c61304f603bc2f8908281df091c49c80ef136e1f3c3c886ed03ae1bac14485a30a02421c1e690a509e242621e6c4432161091e12390bd07ba432a123c9c321aa091c87583cd21bd22965f68c1a8de31bc4519416b801e05aa2bbc5630aed1a8e37e86a28b2702dc0618592877312bc1dc44b5801e2292179c5e705e508961c9805880a728ec02940bb844a02ea152c2a51831062625a818890cb02dc43247978f2e26e23c2c98b1f8509361268a6a8f070de431846a79eca2902343cbcd0d0e1a9a1cdcf6d07363f0a344c6530d11174e58e87850f0516ee03086d0894315142af853e88530344214448b8ada1282179c5490b76122c17945778ba615da53cc35509cd145628a899911fe21c453b4429890210a2104c0b9041129de48e8190947b07a421e48d78a9605cc4184515937a306209bcc0f0166052c09b450f895e175c1af85150a1d182682e8fcf11ae17e4468905120ca1d4c305857304aa292c30490770bfe41c48398a3d0bf922ee36688ba871f2b341c74a679eca3de424f8aa694a70d544d64831958620c2520cf6d073517ce75685f28c0f082460742d59f9e181c16a8fda91cb3f3c319862f1fb60c247dc83b685ab217c16a88e48f1b37a43c68de6947b2d142948818941b37a46f385710f1a1f524dccf7915662832097ca0316662ca409789b894670b0450184a314f1262e4ca819d9ede3e0c0ce41f9893e07e221dc43b131528c676188cf1d81283624f8aa4940b29344ca8ae294032fb401b8ab490e72f14439492f8bea3f0a3a2ce65125d1a1e5e68686862b303c18a874489271b3424949f795c63f12249c493036127b653488e48f2f2acc3cb43b79eda0eda4f5ca5309090c0660783cb029e0c0221fcc0f016610fc09943b791ba0eda444c4a31111277e0b988f4937729445e28037057a277a4d7ca4b210a1822214cc1706a616b4214479f948a1e7a4d6c3cb128923c651c8baa8f173fe447147838f060a2c3c589fe8f2f2a943cb88f093370aa44c749918a9e3f3c7eb431b92a60c6a009c013001e1dfa417c82f1d3201aa458cf6d116120e63398838931b0fdc51841018e5a040444a47878f0e1acc39648b582e62c323cfcacb0f3d142e7b7850a8fef252c60b47a7845a1e9c2f6864d087a305a3d3c979161e2d841e4cbc5079117561fc898c80ff01fc58144a18baa1282287c5670a1d1c5e57982d50c590d9e1b385d7093a264233bc1ab0cee05bc12547158af62aa452642a385461e9a1dbcaa511e20b5645a8f828063303c05e8030844f089c2f682d5182e2bb42f88c1b15860edc3fb87150e2e0ed23fbcac304290b5611382d5059e00a44cd820b0fee02ec38d47f7844e0b542f68c1b058e1fdc4e58b2c935315e44dd499b877a089a105cc0f00c6082a199cb630a79089e1138886817702ec1fc8b168327305c5208332831f064c0c785aa92bb19543868107806a041c0d6494f8dee2b2c4ae43e587260f924a5c2390fdd0a962578565070e2d4a113cc1b044e1e52120c2a5079609024a3cc0f02822daa4a2c4af13691bd625e86f492772cac55589f6824b049453589e91276069a4a1c9950af62932498c485131e219c15488fc85eb078c42486151c8a37446de82f5065124be53581f7023520e60338838924719cc1c044578b9a0d9c22b43db8b860f6a48bc1a7149908260338208909b2b8442640538dfa014a47ecead149923d632a8acb139107be2b381ee8f9b13ac64284e68e1f1f3460b436195d20d8207dcc0f0e1e03ea08dc11b14d627a449d8aa891e7212438546a58c361a92126c8490499) (ReplayFast.packedGroup 6 0x2952018c0bd08e6125c448803102922952136cb6120ba3d947bc82a91b7a185474c80e1092a01ac72d8e45034e3a842bd848515fa26ac7dd849f0886189431583792092305c76b898f0d4e3db47e182df1f9e239416a830912963f5c12d8285134618fc20d905104da17e457190850c3641c48398b43168a135427e8dd308d2227a20dc7530512095413d90850c150b7e1108b610caa25f43588c0f060a0b7c4cc8acb04ae2b8440183d9091a1a141ab89b3083506460c8846286d71994570836a8323247448089990321118e1f48f651ef207641548dbd0c2a3a64070849500d6396c72281a71d4215ec2428afd135630647dd849f0886189431583792092305c76b898f0d4e3db47e185a30bda17c47fc8999040a3f3c47282d506123f5c12d88e3210a234c2f49051079a18343a984628b473eec72d8dbd1c8a069c74c84951d4215ec24281d905523b5c4c786a71f86306430a80e100d62bf424f8f791eca110c312862b06f2305c7b28f6d0d4e0fa47bc89ab2092168c3588c0f060a105a2d1cfcf11ca0b54184894b1fae096c14285e9210a0f3412a827b0c1641ec2d190511ff2234a2d9d05d20923a6446990510ea6419439f85ff20ee17f414586ff0bf21cec3d98a048b3b24c44c785e1095715c44f241d983b22fb438188e883b330647dd849f1ef23d946de86151d320384221849500d618943158379182e412476b8a6f14ce07642f884ab082e13247e783090a3e1b7c12d8543210a417482484cb13463fe447144ab983207642f88f651ef236f430a8e9901c212540358ed714de26ac7dd849f0886189431583792092305c7508e5b1c8a15ec0d389310d4e3db47e184ab183207642f88417043a2f1c5b087c706322dd41c0866b057a1da42d9884c89573f3c47282d506123f5c12d8285095641744d190850996105a2a1c9a70b7e153482484af07d21c7c842853f1ff2252430e44c98be2287c49b81b305d60b745b08543178e17c417582dd0a9a12bc4c08ac106aa2b2c5f08be709921b943fd811504062bdc44a454386fa1f1c367835689972f143e38b6120ba08745ba83810cca06541458b930c3512ae7b28f7913561a9c7b682d51f763f0c7e78fd7182e0c24142904911ca096c2f883e90fa617a484283cd04aa09ec305907b0b4641447fc88d288ff0fa48248c1711c60c243e9863111a6235430941d99f7636f430a8e9901c212540358ed714de299c60c849f1ef23d9422186250c560de460b85bf20923a8472d908503b2086c2f685e70bd60ef47fc8c0f1ba626641028fcf0612147c36f88d511c60cd482e809d134641c4248863f15260f342f08711041a132a0ecd0851eca3de46de86151d32038424a806b1dae29bc4d58c191f76127c22186250c560de48248c171d42396c722857b034e24c43538f6d1f8611fc2f68ff9133208147e788e505aa076223fc9991f763a646de84951d423b5c2bd8e5b1c8a069c49886a71f863d947b68ead149a42147bc861501c201ac53789ab1832127c22186250c560de48248c17082e08745b087c7178a0e045ba86650cda0a2c6078dd3040a3f3c47282d506123f5c12d82850bd213cc57185f904da414430687530a850cd630a8e9901c212540358a6f14ce1b7c4719049093e3de47b284430c4a18ac1bc851f11aa3a8472d84af07d21c7c2f4851115260f342f08711041a09ec353879084370bac50f8b61134e24dc34582dd0366086c2a68bc708fe12bc2cb844b066911fe5608204843711fc2a690850b7e412425783e90e3e14fc4a4821a88ff1f1c5e2847f0cca0e0223fcb7520ba4214824828b1ff2027210dcff90139074e24f8f6520923eec7bc8e9911c6268c2ce907109560a2c2948b450ae21c840e9821b0c6209b42fe825b0c7e11fa2cec8e32092305c18484308a87182c39f857320ee0954832827b0fa64172279ce99132a10842ee44e1936e305a0ecc3091fae235447181d8899b0454196420d9d5a3ad44c7820d1261132e13d86a708c1125630a870a88c7184438843f19f76305c37583f0884b095c3eb41f183e206ba1f8c9b9072b0de404e4145828a303a1c4c46302350e0e2318aa8813b3f3c184809c861b118c42442fd976a21ac5e288f085af0d443d6424d9ef23d944d586a7014508ee33286f0847309ec38841f186be0e0a0ecc8d320a218343a9860b04f609320e5c7bb065907063dc81b081473db447282d50c390276317898a811b3d947e786a71eda217c38b82d50a3e18f2041ca2f04f9011e54e8a5a802f14544e18c190bda08e41c481c10ade005c56184b7089e1f2c0968999072205cc0f48861043a011c435875f0ce22542023c9bd1831005e28a8c190bda08b400b84cb099a0e7c17682da802f145460c85ed045a21840e08c190bda04b417e830d182e0fdc25085ad05e6169c31081f10efa0344051849509c2109404e8a89002e167411d808d03b2072c023808283e3305c1fb8c190bda12842d682f30a8507064cc8515183217b41168861043a0e240e0823913860b5c435875f0ce22ba456181f085af26f460c41f185ae1b9a0e0c515183208e42f689c30382266457482d7045a218410e839510d607c44394395983217b4116839483e32d8c22741c18a2a306411c85ed138626941168861043a1a4c5e2886b0ebe19c40f88ae915720b045ab86690a2a)) (q (ReplayFast.packedGroup 6 0x1ac76b8a6f1ef23d944d58fbb0d4a1bac1bc8c171d42396c722857b034e24c43538fc31ff21004607908501ae032c182841683230af40e940cb803236f4756827901962e441628e5b1c8a069c2bd8e99149a3b5c129836b1ba613cc5718190858b1f1c10741d396c20f220c8cfbb0c2a3a64070849500d63b5c5378a671d42396c72281a70af624c43538fc30bf614ac35286eb06f211fa06bcf6d20923f3c47282d506123f5c46a88e311a602ea065ce99092a3a847dd861501c23b5c352806b14de1bac1bc857b1cb639140d38ead04a6374c60787c716c2293449886a71f86299c1b584f315c617ec295847f20ba074c5b74019803226f460c40199832032c00c8c17032216fc06b8e4512aa2d542bc80ed077a303a06bc0190196305c2bd85eb0bce17b45f78ff903223eec6de86151d32038424a88370d4a01ac53786eb06f241247bc8ea11cb6069c49889b901ae3f3c184851f0dbe421446a88e30176234c7eb8fc3033a09b482e8401013a303c6e9907109222a4c2ee41918032032c077cfbb1b7a185474c80e1092a01ac41b8a6f14ce1a9437583790df2412460b8ea11cb63fe42008bef181e2a643cf8fcf18320c2428f85ed0dbe23542bd857511c600dc84280bb036e234c46c8fd7143e3f0c72286a7034e24c2065c0cb00520062065cc19182e032c1a980190a9603bc2608253181e03a42dc40ef8032032c2bd8fbb1b7a185474c80e1092a3b5c352806b14de1bac1bc8c171d42396c0778fcf061218bc0c8825320ba41247fc8fbb1b7a185474c80e1092a1a940358a6f0dd60de460b83090c5e23542a5857b06a616fc7508e5b181e374c07480ed0af22d543ed893f1c8a05bc0d388d9052e17544988341075226e42b886df0bba238c4d1863f055106468428c1706123fe42a583530b7e41247dd8dbd095e0fa432f81911c8a134c0d38acb181e24c421c89b9134a1b7c29e84ff0c3903be00c86f9148a0b4a065cc19093e3eec6de86151d32038424a806b1dae29bc5338f650d4a1bac1bc80190df2412460b8f791d42396c2bd8999159604848428ff908021b4c6078dd315c228247e78e450612252c3e9851f0dbe069c756905d04b6238c49889a30c7e1a9c7e18fd711a616cc82880cb019a1c8426a80ee82432b2c4cc8fbb1b7a185474c80e1092a01ac76b8a6f14ce1a9437583790df2412460b8ea11cb615ec8428ff908021b4c6078ae101da3f3c184851f0dbe096c47180bb11a63f5c7e186a71262069c7228a1f15ad02ee82490510c1a1d4c305827b11a21c4202fc847024220fa00cc019137a306200ccc19110e017c2f680190a96305c2df85f104ae02ec7228b5502ee0bac4aa84bd0af201043688b61039219cc4278bc50f8e163c41f87e1006d02ee7dd8dbd0c2a3a6407084951dae1a940358a6f0dd60de402f8ff90be215ec2f680192092305c7bc8ea11cb6069c49889b901ae3f3c184851f0dbe235447182c501764214163905d134618fc04e83cd20e241cc3888b45168609ec26a860b0ea641444698fd71f8606742ee82531ba50b1e842854b182e0d4c82484af07d206241f8829709fe14f2162cff91f7636f430a8e9901c212540358ed714de3a842bd8e5b034e24c44dc8c170d4a1bac1bc80d706123f3c36f88e32092147c46a85eb0bce17c42f68f791d5a2934842826d20ba094c4d1863f07e2303c6e983cd09222bec388819d08c209ea136d0850a960d4c82484af07d2092c04e816f09fe094c29e8c0f026f134c14b40d78be22664102405f9832006460b8137143e2d841368c1716aa16fc32f80d70976287c5f6805f0b06303a136c2eb126e0b743e389230da104de443813704d9035e5b084bd178a247406b87e285533fe48248f79033a3f0c7eb88d320a21d4c144825504f64214305426d84a6303c1828416826f221c09b42538f8e2d84336892b0701027e0ca8665070102562a58c17095e0d1c125816f04da0e3414b85d50de6027c2698253012909b6257854b0a7104de7dd8dbd0c2a3a64070849500d6396c72281a71d4215ec2428ead149a093c76b89311372110c13486eb06f2006460b9049026e3f3c184851f1332095c36f825b1ff210044718c0f09a642140c8905d1346105c0ecc7c7178a2d8410e84cb070219e433282bd032906462a584af068e19dc1c68538826f2664565825715c2123409b82790a9612bc60b824b02de134c473413796c21f1c1ab4031978e2d844be87c7057a2cd200ccc19137a306460b81d9003200c407d82eb0c8a2cb2018cc19182e006450f81d900621814200899915961c0c6078a01036e160a07dc3bd14e900c6110868a803307641548c191f76127c7bc8f651b7a185474c80e10886125403586250c560de460b8ea11cb639142bd81a7090a2bf4533819120ba03ec0188bf1210a1a3c60782c5017a2fc42f685bf2092088416782c700323fe421b809d10aa2952018c5ed1f76299c15490491dae08842f885e70bd60ef44c78ff9181e1a9c1828fc3210a0b8c27082e7006103ee0c8905d03b20aa474c8c1904da03ec0c88c1903b20b1413640fb9f9e305c1848fbb1b7a1854070849500d6396c72281a71d4215ec2428afd14ce1b7c24f8f791eca110c312862b06f2147c84287e312022d84824894b1ff210dc20089990e0603ec37188510c3a128c1828855026e) (ReplayFast.packedGroup 6 0x23142b8828f02aa054c4d68a3f0b6e16f41cb854085332d842a58257095e2b1c4868031057a14644a28355159e1f8443f88650f6a1cc40bc829907b61f3213acdd3181e36f436f85011fae3f0c13a819c853f16bc11682a7080a16e427a8312851f152c46285710d0226b212cd085181e3de46de86151d32038424a806b1dae29bc750857b1cb639140d389311566095c00c8ac71472412435286eb005e3ee41bc8f650d4e266432a8f6d1f86096437c8c5b153203b437d8ff90be23f3c47282d51fae096c471827d017616bc11682a7051e19340db82e1035a244414f425987d2303c6e9908500322664563865512c600bc7dc8e991b7a1254750857b1dae396c72281a712621a9c7e18f651eda127c7bc861501c201ac5378ab304ae412435286eb06f23fe45b08bc50f8e0234326824107463f3c47282d51fae096c47185e904fa414405d860d0ea61cfc83b8601066e105c756821d149a0e045ba831f0cca2b8c42986e70bf209640df85fd0ae211d214fc6ad142909f66e98c0f1b7a2c9446985f915c609d650685dc8483095c51c8ae1121a09f410dc9990f8e0af432086750d8206b41d186e8805f00bc60c40a38df209d46768844805f028c01780190436252c12085f115da2b1c12b82150dfa09b2120c24104a6303a136c2c512e9090600c802f0146086c2698305025704ac20b421b84a6303c51c8ac704ae086c07785f10401086e269825701de04ac5e287c716c2105c10e83810cca065425e80c8840317b410a86fd076904ae076857901931f6c0b788e68147028c60782528147006404680191b7a185474c80e1092a01ac76b8a6f005e3d947bc89ab0d4a1bac24f8af3019241244a58221060a08fc8428ea10af6396c72281a712621a9c4cc8a39060a088482e891f082e1f7c7fc891b12220ce40518be117ce174c42840c9803202340648019005e3a646de84951d423ab475a87c70c2a03840358ed714de3de47b289ab0d4a1bac24f8af316c241740249085043a24b448c8ad3133219541d88ff91472412476b84170df22a6419c86d317c22b744ff8877131e093411683f7065e2e4c53689351222274c3078a1481931004607408d8c9a2b4c2f885ed15da085437e870112e901264cc8ad30caa258c12b80ef0f8e2f143268b6107021ea45ba86650dce080409586c107ae1bf4356833b12b100be0178c0f04a500be0178049060a08841a384d30b7e152c2578353031219dc27688d90cfa144c28883cb082e0b8c12080a50bd611bc46f4057863e032427940499d5a00640178ac714720d1c2698ff90fa636f430a8e9901c2125476b86a500d629bc3758f791d42396c2df854b095e0d4c32f886f0cee13b472281b3071a19f428c857b034e177c4f28931149a17c455989e9132a08540ce86fd10be00c4136402f9332006451c8dbd0c2a3a64070849500d63b5c5378f791eca26ac35286eb093e2bcc56987d31d42396c82483e91ff210046078dd3059e00bc2eb80bd04420c1402485f106e22af454c888910aa26241af857b034a24c4842829f0a1a0232024c401181e088405e85d71ff20fa4824899914723de47b289ab15a61f4c76b857b1262421435380490df20ce455d80a3094626241b2850d096a2362024c305082d00be6de8e5b0802303c6e982cf095e16fc4cc801914722b4c3e98ead043617c41b88a9911120d0450f82eb02ce05dc2a68981081e10744c989c5137e0b24379802f00ae0724024813a843736f472d8401181e374c16786151d32038424a806b1dae29bc7bc8f6513561a94375849f15e60c24750833d143e0bac56b820d123e03b43538f6d045e217c10d863109920b542a1433d9d5a36f472d8401181e374c1678ff91332006451c86151d32038424a806b1dae29bc7bc8f6513561a94375849f15e62b4c3e98ea11c8a15ec12b8655126229344b183b1210a1a9c18f8ae31f8a035c5708bc7121a0cf41b88b6112fa28cc0188675125a24645f08b3f0d350d062008dd31ff226646de86151d32038424a806b1dae29bc7bc8f6513561a94375849f15e600645698ea11cb639142bd8655126229344b190850d4e0c7c4fb80d6867b00644cc8ad30caa258c48682de866b1f8408342df978e28e43268a330d820802167c4af0b7e069c2f08e45118a15c42a6831a858f0cf42ad853e83f3306429d838d07162b5a090c2290a1212d207dc60d088a18ca065cf7903f1025626a85e2803330644de801910f6306460b80cb003216fc04a865f04ae03ba04acfbb1b7a185474c80e1092a01ac76b8a6f1d4215ec72d8e45034e24c44dc809504ae3fe42f885ed0196305c35286eb06f20064440887f01de2684102826c812b032c04a82570032305c440887f074603bc4d08037000212bc3ed816f15962ac2077c881058a0e8a04ac0cb0032220412b83a3012a0b12065cc190032305c2df8fbb019617b407785f1077a179c2f58c0f1ba6266433c82051f9e0c2409080fb1ff23b5c6de82570746421419a82c48243032c2f88999040a3fe42f68dbd0c2a3a64070849500d63b5c5378f791eca26ac7dd86a50dd60de460b8ea11cb639142bd81a7210a24c409042c592f20642090c6a71f86035a065c019019604845cb8b9d1531048609080cb803208bc13c80cb0f4e006412b83a284f30bac16d40cb9b7a185474c80e1092a))))) (q (q (q (ReplayFast.packedGroup 6 0xec60c8019181e041c443890d141208b40cf8655158e12bc2b282a7080a16945b8812d123e26940db8173122202e2098c3c1077e04c20cfc01918320ee401d4107981e12bc22b8ac7110e282411683b9123e244432a81470936104c09681b7134a05cc05cc1070e02067a02fc401182e081c02f890d0346006401d8c19095e2f1c34e8655158e28e42b2833904ae090419381ad0a7a06dc05c857e8347006401d8c19095e05cc09640b9934a19546078c17158e00644b183bf078202e460b890d043a0b7a05cc0b90261017e1038655182e2b1c00c803b183212bc4cc805f025a05cc4e481dd13ba123202fc019183200ec7fc88871dae374c1038fcf210a12bc34e8047003200ec60c84af02e604b2023cdbd0c2a3a64070849500d629bc7dc8f651d4215ec72d8e45034e24c41db8f6d0d4a1f441bc8655182e2b1c00c899912c6272450889e313c2017c26a81a309fa1b7c0238120840f0064103803a84831954569899915c2095c4e4810713ae11dc54288d6833f0774584414b981e052c481403b8076305c0cf890d057a2d6a0fcc6fd0579067e01d87c7041d027e433809f03f105664bd83c882231f1c5568b3109aa1d540ac88148077094c3e38bc5182e2b1c00c8c19110e303c1478655007612dc504822d025a247c488814702e607740888967033e269438341dd8caa1f9419a41478dfa2c2a088c655028e204450c8655158e06c42e881110d6a07743ef419f882a067c205404984ae266447a89dd13ae12340c8403b9f7236f430a8e9901c2125400c8c19110e3b5c352806b14de0a3c7b287d106f2374c6078ff9210a1f1c5e2857b1d42396c0248e450a9a004c175869d123e12e4117822b11b215fc01d40499eca3f3c82e8fb9182e41246de81a712623db41db88e511ba012454e85dd118a1e342b88240851f306400c8387181e1f1c5e288870bbe190c1d084b909762ca446c8417043a0e044fa423f84420c1411f414f829e309213ec8d9041507e672d81f8819718c446988d5019509d627d850309d50836184820d182d096674c820d1285015e74c8dbd034e293402b424194aa1f5430f420d9462248440c4049a0ba3f3c82480488033006460d820d0bda3062106c019183608b43ca8c18813f3a646de84951d423ab475a8e5b013d00be74c8dbd092a3a8475a861501c201ac57e824f043618a200cc01909ba00ba100c419130107e6722857b122d012616a8fc31fae01220cec19d1f8507663328adf02a72d843e3838081f72d843b1402f805e3062065d05101f5027e12c820c8093235447189a30c7e18741e6907120e609542948b4504f620643e7402f803228e456380cb005e17c42f682150dfa1c04136402f84a6054c2a682eb019600646de86151d32038424a8ed70d4a01ac53786eb005e3ee41bc8ea1181e282448f82211d5a3ad451c891f210a08843e38bc5045208ac1178ff916c241745638ed704ae027c7e7804911ce0a5c25c88d9007501265338049133219540ec821d125a0b7438283b11f861ff456e86a717c22bd20ecc51f20923f5c29581210c3a3f8c7f2847b14ad054e1298257019600645638a3901de054c2f88200832725fc0e941538032032c8428e991dae00bc7dc8e451b7a1254750857b1cb6069c4988dd302a63de430a80e100d629bc4dc8b6104ae1f1c04f8fcf04ea07e43d384b7045a16bc824905d1ff2238c4d186a50dd60de428f825b0a9603bc5638539134a0e2c1c681d91592285c0db84c10326210a0eccc0f134a07641cb8417098223620c9c1ad06aa2e040c941f9a0ba36f430a80e1092a01ac53789b90d4a1bac1bc8b6104ae1f1c04f8fcf0a3e412412d8ff911c6268c31f857b1cb6421430e907120e614a45a18b4509aa20642ee82a8813f24341ab403b96c2105c01d821d060a027a0a9cdd31ef236f430a8e9901c212540358ed714de3a842bd8e5b1c8a069c4988ab30196417400c8ac720921a94375802f1f720de47b286a7133219541208f6d11ca42147e189631f9e0b547eb825b1ff2238c13e89a320a218fc3a990650c121cfc5719077150e1772065c019158e28e406586f715d2266455d40cb8196303c00c8153011a07e20a9c019011a3a646de84951d42032c60782eb123e08847568eb500323fe46e9861501c23b5c352806b14de1bac0178fb906f2396c2bd81530a9a12bc29f856305d6247c11485c7210a3de47b289ab1332299c50483e9158e28e482486a71eda3f0c1208fcf049a0b547eb84ff12920484044871f08e22ac42db85bd05d20b1a12cc5e1131e086e3c6842082a724c42ce898f0bc200743c68a368197032c200412191c6412431888d304b602ea065c25700322b1c51c82590a962d845e287c7019617c42f682150dfa0af44ba84a712f20d5459a85191289032e00c802f04b23fe472d8e991ef23b5c7dc8e450af636f424a8ea1034e24c430a80e100d629bc4dc86a50dd60de414c8fcf04ea238c824851f11aa152c8428dd3181e12bc06584af01d2239c09083128197054c7e18fd701960a7c05d40cb9ff200bc7dc88d3164a17e400c8fe51fc62a8c54f87550f8e2d8474c80cb0cca2b7c41d40cb9fca3f8c54f8aa31ba6303c12b857b1c8a2b1c76b8e5b1b7a1f54429857101963ab418280bd13322154246821a82a7152c2578f791d3206742ee8de91bce) (q (ReplayFast.packedGroup 6 0x18ac7dd8379182e00bc60c8c0f06162b2c4cc8ff920ba41244828bed17c22f9c67a8417210a3b5c37c8a6f0da60b4c5338add1f9e147c10d830911aa1b7c31d88e30c3a268c11687ef20f63ab439f818920ee1a9c21d9064809b303c4cc802f009e0bac05c802f009e26642df895500d219e412782290b7e0bac0bb802f181e019c18580b312aa256c56589991832027c3e3819f0afe06cc47082250dea11b449384e3009a275c0e9424f809e0bac4e2802f181e027c1948b2c8173305c26e8a3901721e6c54c814b0fe60ca205cc905002602e2034c9050026090a027c02f181e0c2c4cc8c190ade09cc027830b120a093c114856f15962664482824f19ea1f7c25d8abb0a7e27744ef404f8cf2013c3cd864d14721c044ba404f982e16fc0178c0f061630642b782731c8a2b2c82e8f6506e2127402b842d0506421460b802f1f7636f430a8e9900920384092806b0c4a303c033830b1ff241243898703113a01a418a804f1dae17ac2f3814d1d5a053c0c4827685071f1c5e28acb13321b4c55a89f313ba27e44dd86e511ea2ca40d983550a42253213ec165032509de3e883b7072909ce5658999045a12dc2f687df0da6277447a81730a7d09b6288851311bd00ee3cb803a84bf152c4d6416b830e0c2c0b5828c849f2fb405c40a59d3239140928ea104be093a042c4bd2092305c7dd8379154a02748389073010a149c294822f0f120ea2042cc1706a62954052841f09020212134c2f9099d0836106898e849f3a64498857a848730642b78240844f3f5c24f8a428437174c48389fe830b16bc0c28ac88413185474c80e100d6112425581f6829f3a646e9811b1d423ab475a8dbd0c2a03840358c0f15fa093c10d85e2829b41c4839849114aa14940a6814e83133a646e9811b1d423ad46078dbd012a263c433800513ca15c42f1416b81da105a098c2eb0651025608d8ea11b7a3ad44c788671462025208ec5ed0ecd032e1ad83fa817330642b78767089e0e4446c40b3981e1f640598b46813f303c07680e90df22b2c01782eb02ee30643bf856f0a9a15e42f882d10a7a04d4422857f0a66305c4e589650b7e02ac27289fd06aa202c2684057981e0c2c074820880930384221402f805e3062023c755107900ee7b686df1f06238c5348a5b019500be017803b077900be607803b0bda306c02485f1003200bc296804713321ffc3fe8a72808f00ec01785ed1836015c6078305003201242968dd31ff215942f89085054a02e4023803b005e17b460d8049003217c402b8c0f0a5a069c04f40479f9e089c05e8ed713322a64326867902621b041098046817300bc02480190312064a04fcc1b031a02e202bc019009200bc60b8189032500be6e98c0f1d5a00bc6de86151d32038424a806b088609a401d85ed1836221c76b809f06ba15ec02480190be2396c1528f651eda237438b808d054a3d9484284af0aca305c2df80571c8a05dc2a6896b12aa287c13a816b0afd015e7dd8c171eda23747568dd3181e2b2c60d8ff900ae27447e180d706e1012601d8049183617b460c4049983200ec0248c17011902e648682bd035a00d45134049983200ec1de8049003202e425d819281730124110803b159616fc00c8655023a064c0b78a2502d2303c24e80bd060a0884141829d04e609dc4c480ab12220b0c1ad80b90e59047601d8655009200643e381930bda17c452281a7031a303c1828221159616fc0b78a2502d20a6c1418273154209dc055891105860d34396811d0fea25d40a8835512f6090a0d3c0ad01521c0429b4193981e0c14216827d033d012601d83bd210a00ec00c8c0f1ba6069c24e84d304da12f429a85310af206cc031885b03260e9c756802f1b7a185474c80e1092a01ac22182690076221c76b809f06ba15ec5e28acb0be217b400c8e5b1eca3db446e8717053e015c72280ef0092163c3fd880910ca00da136cc0f09a60064216803b0be217b42df82990afe06ac46c81b300c6216c112828f06a6152c1d6893f05f2109c4cc867904d90a3e00c8c0f034e10b48428dd30532236426981ab044a15fc756802f1b7a185474c80e1092a01ac22182690076221c76b809f06ba15ec56585e70bd616fc72d8f65051e3db429e88dd0e2e157414f80571c8a05dc38f84e515260d4431488128327064c1ea429f9eca3db446e8ff90bda2a7406b8fc31f76023214cc03b159617c42df81b702de1f6c14784e506aa095c4cc8679159d0a3e00c81730091069e01d8acb0be20dc20c6c0b710fe0ed201dc03b034e0a3c0c68400851f00ec0d3818d181e00ec60c81a7003212bc15288870caa2b2c2df8413025a26941c9839102e61bcc4e3891f06aa24445b984e709f612d40cf41a79832069c4de42418afe113a0d3c1a70801081e49587c7070219840ca41f990fe2e745cb853683bb0d540558a610845069e60788870f8e00ec60c8019034e10b426984bd097623642bf8417074208741c083c913e9069e60c8019159604b40b9854b0091027e74c8dbd092a3a847568eb5013d068e38086fd029605660ac81ac833f134c38d414b8e0207e2083c86d10290216838847309ae021205cc14b152a06ba02fcc0f00ba05445a3403b983226f460b8c19003200ec02f85af017208b41dc83fd095e1594153840516e204b40db817312b902e660b805f0b5e) (ReplayFast.packedGroup 6 0x13044554039861624140954029959626641b88ae1120a1b4c37c8766800f00a4003803914e20ef460c40398802001e60c89bd0072001c26e4039805212bc60b803918360fdc5894039800e266443d890114ed001e01c8007183100e64de8c18800f00e4046802f0052303c01c8ad300763f3c51c89991ff212bc6de86151d3201247b28ed713ce0c2c0c3849f0ece1be407488d915321b4c8428b690d6e2c344e784a106ca2f845f384a31c8a022404581730a921d744b388831ef21fac2bb86550762053c47a88530c5626ac756800714262bcc0c48f6d0d4e217c16a804f1dae303c014802f030e23641b287eb1d5a062424f8dbd0c2a3a640248f6513ce18ac0a789ab15e61be47fc84af00722b4c18585bf0fa6264c53080d70a2e232c7e281f100b617dc08c804c809f3ee47e18fd7024216bc11685cd098501363ac8994807726641a18339120a1d9a01ccc17005202fc60c8c0f182e00bc01c89051332081426986790bda16fc1858029030e421401d81770a9a287c026886f04ea06ac0dc806103dd01365658999005e00a40c3854d143e260402781ab06aa08bc0d98acf0dca0af43f088988077305c1848c0f09a63f3c0178ff91f7636f430a8e9900923d9476b89e71ba600a41f4849f20920384722804d024a3ab403583670bae02f4110850f14de3de40c587d1034a0de42b880a5007501366de86151d3201247b28ed713ce00bc0438a6f0fa20de46078acb13323fe40148567030e0fa424f90491c8a19540c4803b1ef2019c2bf849d04262c7c1c24039982e303c014802f007230647dd8c171b7a185474c80491eca3b5c4f38029005e061c607849f209203843b38ff90df203b446c89991596195445a8a1f0da6272472284a315c227740928fcf1ef201ac2ea87d306120d943158a6f0fd60de45338ead0c5e1b7c0c488d511c61a9c4c39085017500e660d84b102d500a660c8acb133200a41ce8401183617bc2d787330fd212dc1168586805300a44de8c188053303c56589991ff2417424f8f65005e41246de86151d320124185804d1ef200a4175806909ba28e476b89e70c5602741168221045208ac7568c19210a0234043854d082e1c1453786f915320ce407688d915ba2b9c4d58be100723f3c2bc8af31f72171c250853f14ce02242b6851f0aae19541d8821b000e187a034cfbb093e01347bc8f651b7a185474c8049005e01a41108ead010e18943158379045208b41178acb181e0c2c0148c1700720dc42df82eb02ee3fe482e8c19210a0f4c37988d900c204ec3ec80951332240453b409d85d60c2c09882e1120a2a6204ad0491dae105c53785eb0bce299c0a6809c810f374c6078dbd0c2a3a64070806b089208240fb8a31146901a60148c171832013e17589c50b7e303c017895502ee16fc1e980ab1596195459681310df203b446c872f0af226144058a8c807316fc1758177120a2fb420b891f183203b41e986f2805300bc6078999183200a426e864d1472027c24f804d1ef23d946de86151d3201240708e45024a01ac312862b0052137476b8a6f13562bcc0178c0f06162b2c4cc8ff920ba41244828be117ce105c84286f906721b4c56e821b007208b41108087049900e65f08be7005e3064607830b0052137448284170df2266456586d315ba086c07480ed0af20ce47e79085093e01347bc8f651b7a185474c804901c23914092806b0c4a18ac76b8a6f13562bcc32a89630762374c7fc905d20920b8448882ef101e051c01c8655142a2f845f3899915961b4c56e821b005e306448284a1210a127c7bc8f651b7a185474c804901c23914092806b0c4a18ac26e8ed714de26ac57983b11ba6303c7fc905d2092183c53089d913a6276c1e888830a7e15b4027824d00d2029201ccfb914ce147c46a863b007224147bc8f651b7a185474c80e11c8a04940358a6f135619346e9905d005e41245c98b89030a3ab443b80951eda1a9c16a88e31346182457189950bc61b045b081108073093430e80a500721b7a04fc6791532069c08e8974810f3ab40c4403988a600e2034ca2b038a00e2027cb93171204ba014c029045a0884842809e805342146078c171596013c1b884d30b7e3064026802f0616374c4cc8ff9010e4214565804f06e23f3c4cc8679182e16fc7dd802f183239140268c0f06160fdc25b85ed131a1fbc3d385a709421f7c2e58ead029e1b4c0fc8a6715ba01a40148363120219ec1728851101e23e417382ef11be055410b891301a21afc0ee84df0ca21e4a034cff906121b7c471802f181e0c2c3ef849f1ef23d946de86151d320124070812500d6189431583790b7e1954565899920ba412476b891f0312244417382ef0d4e203c39780d11f8607747eb865100d1021e04f80bd01663b5c0148703165a10dc59b8957054621542be82f907de108c04381a08167412424f8f791eca36f430a8e9900920384722812500d618943158fbb06f23f3c60b83090c5e235482e8a6f14ce1b7c04e88e320e241cc05d8b451686261c26a80a50d4d027e8248ff9093e01347bc8f651b7a185474c804901c23914092806b0c4a18ac7dd83791596013c1b88fcf182e0c2431788d518323ab40a78a670dbe238c05d89870d4e062476b88ea80d30a2c218404f893e01347bc8f651b7a185474c804901c23914092806b0c4a))) (q (q (ReplayFast.packedGroup 6 0xc841b480b506e902c642e880f06ea0cc419089b3037e1ef42518add140619cc09981510f1e02c417c841106be116205ac6730f0e04ea04fc0bb00be303c05e805713322b2c0268c1b013e242432a804916c2095c2178037035a2b3c4448a9912f21b0c4b680c714061e1c4d98374813f02ec02f8c0f060a2664565804d1836306404f80b5156a032450f88d9036e00dc12b40c9981e0c1417d40b58176017c60783050df20bea04fcacb1836305c35c8a39176a2a642c482e311721b5a02fc04d0802306a02bc0bb1596013402b89090caa027c05a805f120a306406486970e5e305c0c984d31146003c476405f809a02ec02b8c1b013e02d405e849d060a2b2c484865500923064217803500be306c380814b006e2f142c6405f8d2e203c3978c170156009c29b86c1035a0ebc0ff8569036620d40d8871b0af2259c0b4805e81930c143ef40b59596242432a804918361bdc42e874d165e26744a7409f809a306c607840080bf2b2c32481a70e6a032c02f81af087e117c1dd83c30a79015e07b8c19009a02ec07580d7013e041c064842d00ae0d9c2a680bd093a0c145658c1b01d203b446c8101036e05b40be829d131225fc06a8649034e1cd41d7805f016903562bc836d0f8e306c5e2886b1596259405c85330d561a8c23e8333119622b406a893a820f02ec075830505f5040607480ed09d1015e43e805701da26a446c40f7817603ac18286f905f5035e482869d0026306425c8856813f03ac05d804d183621ac5e28c19013e305c21680d7120a004c42b40d798361bdc565802701ad03ae0268c1b181e100206bcacb121219540248b2e81932b2c60d8c170d7228e45da879d0dae162205fc0c701921a6a05dc04d183602ec67a89051596242432a8049085e02fc6078257035a0b14066cacb121219540248c1b085e2f143e38c19057a06b415f85c3095e306c5b08979005a2cd428c826309cd032648c8932817f2b2c4848655009210bc01a886b0dee0f144a7874110b902ee56589090caa01240268c1b10d6095c21780b98c4e306a059cc1b178a16345278a510849029660d84008147306c6078400813f306c51c8bb50b22242c5a8409d8df21bdc49e408787f2176a042c0cd10d60212026c04d010e30645f685ef0f29013602680870bde00a460c8a170d2e1fda026c029009a22fc60c8087013a2e245c98b970bde12dc04f84011412303a04fc9090caa1ec41088c170fa604a43df808d101a303c0b9826306d901364cc8029159619544848049013e306425b8087013a2e245c98b970bde013421282bb06621b944e4866502fe2db4501409f805219544848c19010e02745c48b9715961f1c026808717ce2f840148909096e2e245cb85ef025a05cc4b388f50362079c34688b7043a1f7a04ecc19010e17bc3ca4087810e266433c802918321e9c21782570359025636488c1112902364358bc5039e1d7a043c9bd183102163e3892b117501ce449837280d3195433c8acb004e1b04096817312ce1a7a02dc03b11c5013e2ae85450a79013635988c102010126355837a80770c244ea4039919e1d0a014c029137a3062017c44700a500a620080070052137460b8c0f005e306401c80070a9600a426e8c1706a616fc4cc8bed0cf22b2c3818957004e10dc56e8c0f005e19544808b2d06c619ec428880f06ee108c10b8399075a1afc26f803b181e24fc08382f902e203dc4d8403b89a601342bc4029983200ec014802f0092001a026c06110b5012660785670a9612bc51c8999030e0c2c29f853d120a028c2f585e7052e0e5c4228889045603ac4a282e306020524136403b982e00a40178c0f000e061c60c84af0a96159c09b853c805300bc6078007007600a4326802f181e28e460c8999009200bc6078c19000e24143b380e901da15e418988e7045228940f0404990b21ff43d0811d12e900ee60c8039182e28e404e822904560a5c0468553024e1d9a01cc5bf16aa255450f84bb0af223642dd4029800e00bc607803b1832059460b802909a60a5c13e848b04421fbc1a985bf0a9626647fc905d061636f401c8049009a1be43cc804f0a6215e433e89f100c22224039885b075e09a2027c2e7181e305c26980490bce42141a985bf0a963b5c30a8e9901c23914092806b14de1a946e990490fb613b429e82610abe107c5498481014a013a026c02f181e26640038c171596306401484d3007219e40248ed71b7a185474c80e11c8a04940358a6f0d4a374c013804d014a095c07781910d820af40d689730f721352027c47307e100ee60b8c0f005e306401484d3000e152c7fc8ed71b7a185474c80e11c8a04940358a6f0d4a3ab40c4835d178a0d4c2df905d0616127c8428039007601242f585e7009a1be402785350a6215e433e80610b32021403983a715660be47bc84cf093a181c22083d4809f303c60b84d30092179c2f5908506123f3c2a58fbb1dae185474c80e1024a01ac53786a506ba0de41a985bf20ba374c824860309da3de41f889b920e6124436f8b430a4e2a4c0908ad10bc61e147eb404d982e0d4c60c84d30076152c56589991ff216fc18586d312ae2b74573804d0a6a14c42bc867d0eea216c0398268809b42145658c1720ba412430187db07e205e410d8b49169a243c344880f051501263b380ed0af2032201dc54b0bda) (ReplayFast.packedGroup 6 0x2c6a0a3c14711361ea410e8149045209443ed84b90b2e236448284168293006460d8bc510d6051c269800718320d4c2a580e9023a24140934147800e30642a58b1b1632098c125412784460ed456686fd0429047660c800704ca09ac17181270fb503b646a811c81d3105c13182e101d203b4133857909c903c660b8c1b176a0afc07882bc827702947eb86df11aa234c14281218dda048208ec63b013a02d4471811d0e2104be7eb88d3025e24140944137888a02fe05e80bf04710486097812107d2417209ac92d059904ce56e886b01321b8448c87a8825329f431f80b502520972098cfd711a60a1c0974121888a0482097ca7d0c7e02d412a812984f6031c8248746823b047413d4121816a02f449c4019983217b400c812f0242306400c879502521454014412994722b1c60c84b71332001c2a58581158a0e341c58c0f0db205bc01484c10fb61db2090c1210a2a00a2090c12f182e0fdc60c84b70c96172c2d380070a9616bc0948a23024214fa097c007046608c445540198032094c607822d183212dc60b80070f2a221c01482630fb500661168ac7000e30642a584b70f2a221c097864f03b21c4c0968695003104be60c8795178a095c5b080070a9612dc2d7812f06a610f44da84e501de00a408081790e9504be51c8ac700521ae4484805f0eda2ed4435819909ca05e4249412b8af60442094c48705de16c2092c9fb13de2aea090cc190abe001c2148b6682031f1c080411d934602f208cc2190865032e06587a2822327ac4cd88fd10cd035636f803b0a9e0352083cae10c2d040646086cd12e624ea06bcf791492035a058c50b125d027e04f8737016103c660b8ac70d7228ec2d4819912121ae443480f10f6222fc45440f1958e1bf407883e681ef3de40ce40eb87d241743a340d7893e27b2039c49f00e503567dd8a42818b0c2404f4085818a0212069cc1b015a0632066c0af01820b12065c8f310921d12064d07d0ae5031e83e8afe817f41ec14440bda0f62bfa05dd085048d02d684283cc81672bcc28f40b18c5a147a052c3790a3d028e579862e813f18b431840878bea3f12039ca691f8901b62e18a7880bb1a7402e40698a8e077c51b405f90d622fc3a740138c8e1a52003c007045a004a02ecae113320aec60c854d0a7e2d8c4be8a06809324643434013800e088400989991596306c0148007045e2d843e386551212071c1d88257085e012415e8037159e02e40d682cb02fe2f9c3bb80be80af12bc4cc80570d420e9428c805d00be1b04413882506dd01762a682dd03760db202bcae113322d8436a4013802608b40034013802600a460d8bb50d2e013660d814b057d012e2f8807280273064009822d000d004e014801310f2306c522804b120a027a025c0291836004c522842f00962d8c2b281a305a5012e003844f07260e443794013982e028c0258acb183600a4003822f0caa242421780490026241405c8256802700a40098c1b110e19545658909009210bc051804d19ea095c06681ad0589013632a8acb005224240248c1b085e00d405984bd029601a2025c49d085a2b2c0038c79046a08dc38c88d90afe013402b4013982e10b400386f3182e01742b78c1b00da2fb4051842d120a004c46c8b63178a012c5a88aad000e08bc34e8cf516323244565806310b61f1c5e28029000e08bc48481bd05ba0cb41c08933112e034a036c0291836305c2168acb000e01b432a890900920af40d986f280db00a4059405d800e08ac02e89050026090202ecc17085a001c02e83930de50176014854d0a7a12f4059404b98361534051849d1596305c0038565095e059c09a869d12d6241416482d107261264052804b005212745658c1b000e08bc0db806d01720db43248701034e13e439a83af0bb2054402e404b80961c6a02ec05d0275012e0258983010d013637b804c813b3f3c18486de80af082c38d404d800e31e41058029017a018c09e87650ef61cd2003c057009a306c00388ff10e229dc4cc405780ae00a2039c4af0d39017e48481ff15c2266415d884d07b232dc4bb831d035a1ebc201405780ae017c0268c1b148a0b4c4cc8acb013a24141a1405f809a306c02b8a4505a6013460d805700be2f1c435809515960dc448287df16c20874350884c80bf013460d8057178e21ac43c8a4515960254039805f121219540e3885d0e5e10bc01a80b517ce2aec56d80b1009a306c02b8073159621e402f842f006a242432a872f10d62f1c0e380b5120a306404a84af01761f942b481ff0362259c09640bb98360af445382be816302ec3f2856903fe06c40cb8b4b016102ee60d886b057a02ec15f82cb16b2225c61381630f5102ee15e8158816b306c522858b03062afc5d788a10fca0a8202fc04d00ae017c60d8879148a027c48282eb123d02c63708a81112901ce0268c1b00ae21e45228c1901621f1c0a5809f057e241403984af041d01ce32a890910d61f7c096821d02e601cc3d440b1809a015c43c86f91836291404f890504f1027e60d81a70305017e02680571836303c37b8a4505a5015e565804d183602ec02b899900be303c18280bd013e33d45f08b610162027c48280bb00be08fc60740b19212195412b842f00920ec456782bd035a19344bc8c17018e02c45b0899912f2031c56589090caa012412b86f9155e)) (q (ReplayFast.packedGroup 6 0x17e076800300ae017c4358c1714722ed460c8bc5057e2c6c2a584af182e28e44cb89b509ee205a076cc0f1832032e2f6897080bf305c02b80ed176a0afc00b87c7019624145b08c0f01be1dac02f8257081a0af423e81d9036103b660780cb120a25c2065c057182e303c51c8bb5183221ac5e28135163625c205cce450e29015e4de8c1880933f3c7dc8501044d002e339866d028a23ba001c04900ae002c60b8a391586000c381821480af26f460c40498016305c0248003183621ac09a4049983226f40058c170bda000c17e8b0f009225c4607404b9552044201bcae113322b0c5178abc8017000c0af803700160a546074037983200dc06585ed10d6000c21780b8806f000c0af80cb085e21ac00180b90196005c1fb85ad045a0a9c01b8971181d00de5e287c7085e21ac0e3870d009600dc15e820716be015a065c9bd1831012e49581d4800730640018bed1379000e02580ed000626f467a842f019503b614a8c0e81d3021424f40cb9586193405f408395c22664561808312fa2d842f286e68097012c60c40c98576119c35d866501e5025648c83ec811b080408b40859f9e27b4059814f11c602742808fb9148d016e5ba86650dcd012e4de85f100062fb467a804b1712005c4358ac30f8e2664445805b10d61d7c10e830e80b7016c5ba821d061d016e4cc8ac303b21b9a025c01717da21ac0018bb519ea17c4561842f057e2c3c0248c0f01be266435c805f151e195448482570e72258c0d681d9094a06c2024c6af165d000e60c8c17000601245f6894b18350126001800b052a303a00ccfcf06121172005c01704a5000e4de85f117da2f845f3801917262e240258049182e0c244cc886b02621f1c5b08c0f01be000c60b84b70649000e556800305e21d840fa832d11f616540f3808d0d99000e82e90491ff23eec24f8f65002e396c2a88ead00163b5c4f38f790c563f3c1f588d5182e04c46e980cb11e620bc5378a67013a238c4d1863f181e037c5b087c710d6016c4c7875114863f5c4698747018e032438889af20ee049c001808503290236223823a810b0874187405d9cb639142bd8383149901264cc886b15c202543e38b6112fa19d40248768809700645c48b9317da2f9c5f08cf50be2005c60b804b00ae25c46074057862e21ac046848f010a03a41038163165e00d445e88c303ce2d6440d882b0eee309c0d8878101e1012e21683e5147901261ec8b3f00920dfa00ccbed17c217c400c8bed0be233d45f08be7009604dc60780df182e10b402b866f126d015e7b280171cb61544756800b17da3b5c4f385f119ea2f845f3804b026e374c06588f3105e29bc3e88c0f093a037c3e38bc520ba305c184886b1f7641247fc8e450af610bc5548a2d131e015c7b280171cb61544756800b17da3b5c4f385f119ea2f845f3804b026e374c06588f3105e29bc3e88c1706123eec2bd8e45155228b44c78c0f093a037c3e3905d05e641247fc8b7d00ba17c467a8be117ce012c09b8c17181e0e4c0aa8173025a12ec0cf405d889e0e842ae856b0792083c0769071080e0f1c4fa83f302a5015e0a4812d02e605644d28035074221e423e816501d9006624f8f65002e396c2a88ead00163b5c4f38f790c56305c184886b1f762f1409887c716c2303c6e980df11e6032c4178a6f14ce26ac3c18019002e04c46e988f3181e037c3e38bc513323b5c4358c171cb612bc02b82f10a9a1d8416e853f11f61d7c5ba85050a0e111c33a805d0946262202bd0491ff2127c7b285511d5a002c4f38f790c563eec0988dd3019620bc5378a670f0623545e2886b182e39142bd842f155228b44c78751148600ec471812111a63f5c7e78107012a198c37e80568033417400c8751131e0bb42df805b065a226c0ec814902021c7a02dc8f31cb639142bd8aa9145900665e2849f10d63eec60b90491ff2016c00c907120e6049c04a880482cb1bfc14587f11442212c10e8a5e82b323d417681e7065904de435801701d204dc34e889b029104de43580e903ce230c042848f12562f142178b2f006a2c3c3bb813702c6081c3aa8a7f19622d2c41581fc80972fb40258565095e305c2168cf50be2104c29f89a5072605cc09b8159181d058e217803510d624ac59780e9052622120acc2ed15a9055632a89090edd0546471814f9832235401440cf81be1c4c0678c0e829b27544c8852a829312f415f40ed9f9e30641f583b701d9051e51c8a6281d324ac3d44017802e03a460d8401181d04de60d886b091e1c344958b2f0f8e0af43d48777057e223444989330ca60dca094cc1902521bb482e83e9026d04d660d8a3915f104ce54786790a6d04c65e28b61011a25bc44f412f8eaa03c6329859e8173266460d82570cf202e2074c017183603a4435842f183626640784127933204d48389073152229545a08b45037204cc33a40f18cf2095c05c40e99832037c18585150be2105a062c70d035902fe3b9832280b7031446a8a4300b600a2026c2eb123d00a64d185e9017d00661848fcf13da02744718287148604ba009c013003200a407440198032306c2008c0e8027305c00c8c1b158e00a45da804d002603c208ec8e3148604c2074c019183610bc12b80371832001c5e2886b110e051c00c8c1b10d62f14269800718320d4c2a58221060a03a408e8905024e) (ReplayFast.packedGroup 6 0x11e460d41fd829a29920c5c14d031507e60a68965183507de0a6863882db05340b64189829a06220fac14d0769061e0a6818683e305343f34185829a06120f7c14d07fd060e0a6818283d305341be8c1a83cf05342468c1a83cb05343944181829a06020bec14d02f900260a6800882e305340b8416f829a05ba0a8c14d02a107860a68656829305340a44167829a059a09ac14d0269044e0a6811281f7053407d40cb829a032a062c14d0189077e0a6859083af05342c740c3829a030a055c14d0155071e0a688a4812f05342c54041829a025a01ec22f044222ba003c03d0082001a04fc09f038d064e1c8815481bb037446d414d8326306206acfcf093e3de47b2875101aa01cc0eb403b829a00ec60b41dd93da127a0ebc8e3000507567568e5b105e112452c859a83a7303c0318828818f08844828302800741243768833018e000a0e7c7830e6e02ca0e6cfcf08ea1b7a0e5c3b70f05055e4f6809e823b055c420883f043a1972052c0a50e6e1e0a06bc0a70912045a039cfcf15c601cc7eb811c81ab3de406b8a4901a9071e7dd8c1706121e0a032cc0f061601920d2ce9913ca06942f941698d4a127c315405580aa09ba0a3ce5b0af6166a08dc7e70cb6004a05dc2ed023502d611681688007000c05d80b4826704cc60d414580160512014c029183101e603c8012824f051c60d40c985da032207bc00b024d035606a809c80bf017c07b41239ba6048c6e841c580163a64070821905ea396a07cc55910e9012e722804a8007000c07c400b8016004a001c27b0006075a02cc0591835056e0ad8c1a83832f1460d40f381e6306a02ec05d183502ee00180ba819b033460d41bd8712306a0ddc1d3183503be0778c1a836f0e0c60d41b1861a306a0d3c8871835068e3878c1a8343112c60d419d8b82306a0ccc679183500b60168c1a832f165c60d4193800626f20c7c865183506363268c1a8317100460d41898f36306a0c3c319183506163d48c1a8307123c60d41818766306a0bec371183500260048c1a82e30e8c60d416f949e306a0a8cb0f183505265d68c1a826b294460d41139762306a07dc87f1835032e4408c1a818b28e460d40c397ce306a055cbe11835025e0f28c1a808b2c4460d40039832000c2008c0e804f151418d4003800624540094003819608b42f6801305da0b6c04b80cb0026000c176822d008a037c38980e501c6303c495848f00e212b406280ab182e28e42478bc50e1a2b0c15e818f01f6030c0138b81039903ee24782bd12561f1c5e286c1074606b41498b75038103162d7822d04e205140bc80010d8221940624097845a17b404b843d182d032e5f687e3123a21ec381890111f101160228c0f0bda16140094045802612dc11685ed008a305c09a40979332025c607801301f6032a04bcae900260bb41168a390bda2b0c0a38151157501c6607830700e1023e722804b0dee374a03dc54d02ee023c38f4065981e037c4a340599472305c05382ed00f6010c093822b012e28e41d782ed00f6305c05385bf04de010c1158221045e044c09380651472305c03d82ed008608ac0538127183215bc2bf8059089d019602a80650292089460c41498e36306204bc2d104850196176807b014e049c2df89c1035e30640a4807502dd016651c8c170b7e01ec176804306961bcc03282c902e206cc1aa80a704de044c47080590cb205ec1d7865b1332305c2df8113148a06bc34182ad08b62b3404b86e5138e1df44f089d70ac2084c4dd4171814e0bb403d8c19029201d42b781ec82df15bc2168b3d043a1ea2024c09d009105b631b8c1a826304c460d416ba09204a20b4cc1b045e2f141ff4167948a306a0b2c2d7182d058e56189991579056e5e2815a82bf0bb4520415b8746162a0aac90502a9056608a81ca82ab12e42e341518e2623dc16d407980f205d43e6414b96c61132040cfcf013a0c241f5815080e32684040406f80e201bc137414980de01ec03885bf04dd01ee005801280eb01d403d41458de6201c0d5414387c20f8c157411b81be0b6a025c11b1cb615ec025413781c201ac2bd859a80f701ec137413585da26640a38637133228e4561888a826324145f68862825b28c43908a370576194c4258a8a824f08a44e5412194621c84373411d964a0064578410f821e1b92027cf79009d03b627884430aa23a64070404f9eca18ac02740bd9eca3de47e78fb914ce029446a863b016a03e413d80bd1346238c36f820d01d9044610e891d05c501e603c81808203052c60d40eb843a0c143d440c7817a03ac06340b99cb602e207dc7030fd903e612a890504b903b63a8804881930bfc0a1405f81620f7c521405796ea0322027c751093e0fac53386df0239005e0278c188017015c0018bed02bd000e00180df181e005c12940038016017c60c85ed000612dc2ef405f8016000c02f848900ae21ac0768905014e088c0a485de81db000c09a819a80173064001838d0716002c48282ed0de60b6a040cae90cda29ec3e489730ee603b2005c01704a6002c02b8003033621ac09a400b9832017c0018c0f07160e3464785ed096e07a416c8313103e020410e809103d20bcc00b898d0b9e056c0a98447092e002a079c999028d03c67dc8aa5182e027c5218085029e153c36e40ed858203ec07c405f80be005c495866d02a5)))) (q (q (ReplayFast.packedGroup 6 0x6c44cc8361086a04dc6e98fcf14de287c025804e81cf004c60b80df004e069c00e8ad90176105c012822f035e036415b80ea812b000404a817104ad025600980c3015600047dd81a71dae002c4318e5b1d3206c409b8a6f14ce3fe456580510382062c6e987c716c204ac7e78ae112fa25040f383d902022a3c3608a0b141e1ee404a83cf01cd04ae24f81a71dae3d940058e991cb604644f38f790c56305c1848c191f76412450f813b00960e6a08dc0130316037c0e087c716c203ac0c08b75022a111c09c84a303ce0f644b0817f0e561b02084c051033207d2058c01305da037c0c582dd159602c400980df034e105c02884a3041a2aec05580c30e4a273408a80ea816304e422381808073004c0c982b8804f004c0d38229017500760098c19182e069c76b80711eca002c74c80270262396c08c89e70432241423284d306120014010801d014e3eec02882ed209216fc07b816514aa0d444168acd1ff20fd40d881d5023629bc3e88783007230647dd8c17097a12bc0dd905d12fa020201cc20b0072042404e803b1ba62504058873d025904260098309034e3b5c7b2800b1d32396c08c89e7043206c40ea8a6f0fa21e0c269805909060bcc17680a701ee16fc105804b007200ec1cd80b10afe1a6425f40398026037c0d3841705fe02ec11780591ff2295482488e301c603ac0ec83cb00720cac009877d081215144da40278026306460b81a71dae11942698309000a008400e80711eca002c0538fbb00a23a641768ead209216fc07b82f302ca29541a8882d159a120c7fc83f50baa01640d8899902fa03b407087791f9e279c013801300b2037c02881c10616218c0af806101b6065c084851b164e26d2013c1d5023629bc04e87d111c60fac31a80e309de12bc01384bf01620064001411b8026002c74c80e11eca396c0ea8a6f01ca299c15c8e4481633ab40058e991c8a078c38586bd131e3d94058805d132903960058e990af6078c2cd81a71dae0edc09581b680d7078c07081a71dae1f4453781bd00d5038e7fc905d029d028602881c101410316009805105da070417180a1832e26d2038c19b0025016600980df0bd60c4420b40559ba602e2028c05100163a6472d8219034e3b5c02a8a6f00d615ec2cd81b080ab004c02a80e501c6037c0288c0f1256031460c8c17026a1c340fc807080ab028402880c5182e059c02a809d034e3b5c0058e991cb604640f583091f763f3c02c80c5023501667b287d107d6004c0628c17001616fc7fc88e3050e059c269816f00a204d436080a718323eec0d38ed71d320bb40018019028a004c0b38ff9018a305c0f8805111c60a1c0018019001616fc3ad8059052205bc09a86c11f76069c76b8e991d5a1f040a380130f8203ec0628c170b7e07c43ad8291014e306417681c1093a0824031822507e606bc45b82b701b1051e1cd81b1028e1af40c78b6110ce0474400805c828b07940d980a9041205146e9839b143e012a050cc0f0315016600980c5182e002c2df8051014e30647dd8167034e3b5c7fc8e9905da07047568921056601dc1178257112a079422387c1116e087465f8dd311e61af44c7800300320e6c24e81d304110156062811b00b2004c0628fbb1eca0edc53380510016305c0538c19034e3b5c74c82ed1d5a015435e886700ba19bc1044059981e062a02ac01300a2396c0628c17014e3064176857b0b36078c722866f04110146009800b018a305c05382ed038216fc02881bf056605d403b8059045e266402a8673014206cc030877503ca303c16087c50c320aea050c013001603140288175182e16fc17680a700ee08ac03f8c190de615e45a7405580260bb400580c5182e029c02881750b7e07c43ad801b02f601bc03a807f035201dc60c82f300aa004c0628c17001616fc17680a700a201dc117817503e21d6c00d817b00de01d41598c1905e6069c0e081b301ca07943e2832d116622dc2f582c9197e07b42af8a1a80ab1bcc1a584a90f5a151424182b10d8e07b2028c013034e031460b85bf03e21d6c028818b0026303c032815f035e091406c40518026031460b85bf03e21d6c02881af03160192028c0130016031460b82ed008608bc0f8865b1332029c2df826f01ee07040dc874900aa1f640508051159a0d541a586e5073e1bcc15d81b308a207943db888e841f0e6c00c40af8f8a06340d640ad80260bb405384d306960512054c0af015202b433388c8841b128c55e420b82ee2072104c0f7033d01960328012840f008400e834f04bd00ce0198012838f004c48281c70f4905360c98ad6813f27b404f411b829a046a0c6c14d031904ee0a6813a808b05340224059829a0162040c14d010105ae0a6816a82b705340ad41c1829a0702075c14d01d6306a027c14d009d02f60a680bc8263053409840f3829a03ca078c14d01e1053e0a6814e825305340944029829a00a2074c14d01d102160a6808480bb053402e4133829a04ca093c14d024d034e0a680d28203053408040cd829a03320dec14d037906460a68191183506ee0a681ba81df053407741b7829a06da018c14d0062306a0d8c14d0361069e0a681a6834705340d141a1829a06820cec14d033907ee0a681fb183506660a68198805b05340164197829a065a102c14d12e9063e0a6818e8403053458241ff829a) (q (ReplayFast.packedGroup 6 0x21240ea8a6f0fa23ab447986bd05da0b6c11782dd0282199451b898f116200841c98f790ea2027c4f6803f0012009a01fc1a71dae3ab40058e9911e61af43328a37131e3d947bc87511ff22664561805d132a2b8c043803b11c6002437283552092295407189df135900d600982ed01be0b740a94011836601440088033831a0812013c0131ff20bb406f82dd158626640d9904914aa15343728355135a41740218084801332dc02881c113b6058c00480ab022a03aa010c013000e042c17b400f8026188c08f81a70026037c1768059082e0b8c48285e70a36152c1a780a0800f004c0d980df05da009c00381d10066188c33e803f01ae19cc7dc802f00263f3c23a800b1d32396c10c81a71dae3de40d8870b02d20fac4178a6f1332006456190491ff2037c02881c101e60854106800f0042081c1a78a5501de038c0f7809711c612f407c81cd011e26e2007c013035e1fc410e8152800f00640238013000e006456180270366037c02882ed001e26640c681e1015e05c40d686c1040a1ee448282dd005500be00982ed120a0b740a9402b8382016c0a9400f8026032c0608f65034e3b5c7568e4503c603b44f3800b1d320384385882f14de1f4435e8ac320923fe47e780df00a20bb424f899900ba219c4588011120a030c05582dd005e3ee432a830912c60ec405188d5006a004c06f82ed05ba069c76b800f036600342518add10ee265406a8063139e27e401581e8806b2aec07e8180805f004c72d8f65034e3b5c75681e301da279c0058e9901c21c2c4178a6f0fa222c4008890500a2030456180b7017e06dc4cc849f019603940e780351576128c02487511ef200bc06e40499ff2412446a849f1586069c76b8fcf00a2002c7568a430092238c09d8153000609640928072806b032c07e81808023266442c40078026006402380070a9a0bb40bb81c90366037c02580130cde3de424f8f65034e3b5c75681b101da279c315800b1d3203844cc80070032009c2a682ed02ee072456190491ff2037c02880b7018202fc00880130196030405b8999036215345618ff901be014425783e9006a04cc0098f79093e3d940d38ed71d5a03b44f3862b00163a6407089992092037c4828131018602ac20b853f0e161af44178a6f017a13fc0758355022a1b92008d05d00221c2c42787c716c21af4417811d14de1fec3fc89ab13922844038801316c21f1c06589991586070483890730a4e2d144188057037208744b44071810a048410f404b909e06340d686c10f822d8408e4047802604c4079801180260044007800d0616036a01bc00b1d323ab435e882f14de02f201ac01305da029c046402b8026037c2238139027a1b2c362866d06161b040234027804e00ac03181b3003200d401b801301be1f1c348849d03f500de00980190726012c0d9803501be0bb40d686c100e20064007800d006d01c61008045120a0b741d081fe806f00dc48289ce8097257c4ce819c806b03ec0658171006a257c0ce402b802606cc00c80df0056087402180810d922a0c0258037002612bc06f82ed120a05b405580c3029608bc03840818032020448280368103004c01581a7043a00440078925045e0602038c01315c2069c17681c113321b540ac83d88097004c57081a705da07044d283d9006e0aec482816d0156030c3dd822f0999010e06681a10db607a2015c0130032037c0d38417120a00da013c019004b004c0988036803b004c176822905b5006600980711eca002c60b8c191f76037c0288e990612134c0d38acb1dae009c482802b045e03ec06581c502be00d41ee8e5b156a17244f38dd3109204dc53787d1003a004c7fc81a71dae3d9400580a71d320bb482480f70b8a15fc0478a670736072c0be803b11aa00644718128803b004c1768c17004e24140058acb00a200ac07d80cb006a2ad404a822f003a010c3938b72803b004c60c8c1701be069c76b80711eca002c74c802b045e07141ee89e7004e057c72d801d05da029c5658051120a03ec06580350b92374c424813714de1f441068ab5157a0b8c17f8ff90bce17ac1848fbb0af641242df85550b8a39140478aa901ca072c45888d5010202b4012804b034a05f406a4081802641247dd8c170f5a0274241847301022b8204ec17320ba13fc10940958e4a004a025c013004a018c2d0402b80a2009c48281c103ae2b2c0808214804f004c60c8c1701be069c176801d05222b2c269807110c6009c02585d50176105c16e822f012a02ac061809d134a15fc015811b016102760098c1701be069c0258417017608bc01385d5003a00940d780d9056e03aa04ac013182e037c0d3804b017608bc17682dd082e009c2ea801d05222b2c04a80130baa037c02881c1134a00ac10685c90272111c3e388ae812b00940d780d9056e03aa025c013182e134c0138ff91832069c76b80711eca002c74c88631cb604644f3801d05222b2c1848fbb00a2012c4d2857f1ef2127c0d8862b026e29bc533878301ce025410a817d013a238c1438a1f0006023c10740e78026305c2698027183215fc06f81a710c626941768acb15b202ec20b82dd036600ac11780b1021202ac061811a8097039c0098c17004e3fe460c81a71dae01c47b2800b1d32218c72d811913ce0c247dd80110b7e02b40cf84b90966208c19f905d093e) (ReplayFast.packedGroup 6 0x3ab474c8001124213640d38ed713ce306404b81311cb608642248a6f0fa23ee41158229007239140f1870b0d7a263c1db80a50036007c52a9049062200442bb905c800b004c02880090b86070411781df097a08ac1148c190afe005c2de85b7012e04c43e38b1b01be0bb43ee870705ba001401e40118076096c3c58028801f060c05481e0801b3ab40058e991c8a078c38586bd131e142c4ca825300a9001e00485c3183201440e0800f002600242e181a701be0144176800d002a06d41158b5d02da057c10e800703ed003e007822f1632306402881c1045e08a458d88e6801f004c0d3815f002600242e180df00a20bb40e0816d022207dc04b80cb000d0026009802300a226640c680090262034c099400980263ab40058e990002248426c81a71dae00247b289e7093e008c60c801900423ee400d801f14aa412482e81bf01be396c12980830432374c7e7844911e629bc35e87d1131e22c41db80b31ff2038c01b88e30dbe3f8c7f287d515460764482800e8013004c0d38c1900b200740058001004605d400480df0f9a01e42a5851d0a4601f41178229127e009c4738349120a179c16486f3016a101c61281b303c2125c008401d8026000460c800901be014417681c10af2007431181d10ce6054c0178197022100760098023183200040048579036612f40d381bf01be0bb45618999031a05c40fe8905026205b420b81d9003a087437381030301006660c84af0046306400081bf00a2070451f89530a2e05cc46b8355005a2b0c11e817100321aa407f810d015e22ca00cc0010046306451f80510a2e00b4561895302e60d5411e8171133206fc46b8021038200642d5810511290026009800b05da08ac004402780260aac064402590420e02011c021182d0076009822f01be0072010c0130016000417680a7056601dc1178021120a004c0d380df01d6105a010c0130016000417680a700fe01d4037817503520aac00d802302f630641798077045e069c06f80510382065c04b87db09d601b40b9854500b21f743be8117098d007607584168033004c0df805100160bb415980a701ea16aa004c09b00ed00060008c18800f054c33581e08003004c00580090002001c00c80df00a20bb40e081a715862664012801d0032095c0c68170803b077c0f785c3120a007412b8021004e152c1c583490f85009e37981ab036a026c13881790b2606340d64021802607040f7890500a2077c08981490a96069c06687c716c2076422a8195043a24643b884b9069226d40108b3b151e2872012c0130032000406f8257097a26640d38051031a01140f08133036a241400e88e6804301440e080450082077c0bc827e8023014c0c18a288013004c18580df05da069c171822f026200645618051042a01440e0810103ad00060098009000e000437981a7120a02ea002c4470f8e076c41c87570271000600984b9034e001406f80190012001c00880ab01862414176805905b6105c16e822f05fe00040098905034e0bb416d822f05ba12e476b8f6500163a6472d811913ce086472281e30e1620bc53787d11d5a1af48248ac31ff226941c8808b01123de424f805d1356219c3a8815703ba2354012875d0242265457180870076238c00187c7030a01cc0c3802b0042058401840258026127c48281a705da0b6c11782dd20923fe40e0853f136a13fc0488021004a004c1f4851301e2029c2df82f301a21df4215402580861f1c0ec80e916ea0a2a000c44f16722d8c0008999158601443e38181030a00ac0ae88cd02c2231c08a820303861b0404c80fd157500863f2866b0cfd0046009904901be069c4828ed71eca002c74c8e5b0232279c10c8ff905da3ab40268ad705d200442a6817700b20b7450f815509723de429f8fb90112127c0d88557041613fc315870b0126092435e882f08e23b0457e898f13561d4402780f11f9e0fa40838042802324140d3814c801f266415d86ef00a2058c4f9899900a21e840cc85b514a60642004c99900a200643d0819900a200ca002c013034e3b5c00c8ac31eca001c06f805100163a640e08ead061604c4431815f00b22d740cb85e7045e2c6c2e18149022600940d8899901e6058c10a849f1f9e03b4070820d098a2b9c03289e708ea06bc002807b06b239140de806b0d7a20bc5378009135622c47bc898f0722019c2b7814307a90026051800f0022004c0d38ed7131e1c8451b80690e3a0022008c7511ef20e442b789dd056a23d2007cff9209223540d78359068a11d452a8fcf00a207041178b1b0b8608a40cb89ed039a238c0b588d301d23f5c82e8a4309b63ee429785d503e50026332812e800f004c00c80df00a2002c74c81c11d5a001c148800f1eca002418581a702623b5c20b815f032e08bc58d85c300f639140f180ed13ce01ac009800b1d3201440d3815f038204c40cb80df0616105c1178b1b0b8601ec72281e301c2044c2f380590a3604fc0a08a55209202d476b800f15863fe40308ead004a26640b181bd15ce0eac35e882f088e29bc00883930a5e03141aa83510dca02f408a905d164622ca008c01300c2042c17b40098026001c00c80df034e002408f8417120a0042004c019001224140084009806a004c00c8007052204fc24f800b1d32396c08c800f1eca069c76b89e7000a086406f84170246))) (q (q (ReplayFast.packedGroup 3 0x306404b81311cb608642248a6f0fa2001424f8f7913563fe42bd81b10b361af44c78751001a27b404f8999037e305c7dc8ac3073600ec4718635000624a4571899500ba043c1aa854d1359003682e904914aa16fc0784005893a004c02880090b86070411781df097a08ac1148c190afe005c2de85b702a2025c09887c71636069c06f82ed000a11ac360805905ba060c3ee802500790016009800b000224840d38ed7000e3d9460c81c100a200242e1822f012e04c41158229007200340ef85bf1d5a3a647dc8e4503c61c2c35e898f001e374c05c899500be00140098009001601442e181c1045e16fc60b80071eca) (ReplayFast.packedGroup 2 0x60008c0f0315000600980df00020bb400485c300a2000c4cf899d02da056a001c0030026037c176800102d9000e00180090b8601440e0809701f6032c0098c1703121e8439181a2800716fc0044001801216fc00980010036007c00480510b86070411780071eca3ab40058e99124213640d38ed713ce)) (q (ReplayFast.packedGroup 1 0xa546078003182e266409340038026000400580a704420bb42aa82810002004c0d382ed014e03dc4cc8221052a0b8c6078713073e0d2c1c780cf0f59) (ReplayFast.packedGroup 0 0x2600040d38003038e0bb40638253181d000e0008013034e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900800a0000080a0002000000000000020048000000820040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900800a0000080a0002000000000000020048000000820040000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900800a0000080a0002000000000000020048000000820040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 53, 59, 87, 90, 101, 157, 173, 175, 183, 205, 207, 219, 228, 231, 234] 0x4900800a0000080a0002000000000000020048000000820040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
