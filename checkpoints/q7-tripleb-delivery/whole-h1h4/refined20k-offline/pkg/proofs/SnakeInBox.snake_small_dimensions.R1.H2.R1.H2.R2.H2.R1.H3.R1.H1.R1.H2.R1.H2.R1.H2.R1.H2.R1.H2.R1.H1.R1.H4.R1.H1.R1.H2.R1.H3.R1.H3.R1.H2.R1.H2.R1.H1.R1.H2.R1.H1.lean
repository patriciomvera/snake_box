import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1942682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a626c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1d239c728e3)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023c4768e9)) (.fork (leaf 0x11519b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcf597242)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x4f01e)) (.fork (leaf 0x1da2b45282d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644b889) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc05792f0)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdcdb2362)) (leaf 0x1da374668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a452889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4c897) (leaf 0x139842))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11b806)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235464859)) (.fork (leaf 0x15226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f63cc69873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xd65a5348)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43b839) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x18620c21803)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1762744d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc758730c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11718f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1ea3945a8a5)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844e891) (leaf 0x144858))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe25bd24e)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb355f2bc)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda19416825)) (.fork (leaf 0x1722d452895) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd2d9e33a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1dc39867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4568a9) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45b899) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdfdb824c)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635469893)) (.fork (leaf 0xe618c29833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e460881)) (.fork (leaf 0x1622b4558a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbc5712e0)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15626c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12581a)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762d459893) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1181ed)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xcb58f240)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c6785f)) (.fork (leaf 0x16228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c62ac51883) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe45c1380)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb155b2b4)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x103145) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2744d895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd219431845) (leaf 0xd159b244)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11e88c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134838))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc5a899) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12689c)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc70881)) (.fork (leaf 0x1d22e454889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xb956b236)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3746d85b)) (.fork (leaf 0x13623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4b81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd85a9248)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x19222424809)) (.fork (leaf 0x16e2d459893) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x120890)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844e821) (leaf 0x148689510))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe35bf37c)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1c234466891)) (.fork (leaf 0x1021c437869) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3a472865)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xb5563234)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c64859)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63dc79873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd219422825) (leaf 0xd4da2246)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1dc33837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c456831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11f88e)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10d18f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822e45a899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f821) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xe0dba24c)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c69893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x85)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x114197) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11d80a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf61cc35863)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e25c4781f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xdbdb035e)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x114a27)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcd593242)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x116a2b)) (.fork (leaf 0x12e25449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xe65c5250)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ee3cc738e3)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62dc59833) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x122894)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235469855)) (.fork (leaf 0xf21d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc157b2f4)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdd5b3364)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1722c454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xb8569236)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1922a444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613425843) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4b88f) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x124898)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc8589310)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x17a2ec568ab)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227448821) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe2dbe37a)) (leaf 0x1de37c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x10416f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x110a1f)) (.fork (leaf 0x1161a7) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb4561234)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1c23646b859)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2e45a895) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x123896)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2744d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc4d82302)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e27c4780f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe05b924c)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x20238460881)) (.fork (leaf 0x1622b45582d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x10d197) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbd5732e4)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1962ac45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda1ac32863)) (.fork (leaf 0x16e29c4b837) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdb5af24a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be3646b897)) (.fork (leaf 0xf61cc3583b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba1540e815)) (.fork (leaf 0x1762d459833) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd619431823) (leaf 0x121812)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da394668c5)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x112a23)) (.fork (leaf 0x15a2a4528a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1288a0)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xb255d2b8)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x131832))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17a2844e895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd1d9c336)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x6a054)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a839) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x143856))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xdf5b724c)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e478881)) (.fork (leaf 0x1762b4558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xba56d236)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f63746d85b)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc4b837) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd95ab248)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3585b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2d459833) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3345686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xca58d240)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe3dc037e)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e234466891)) (.fork (leaf 0x1021c434851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239452865)) (.fork (leaf 0x111195) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb6565234)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23646b859)) (.fork (leaf 0x15224444809) (leaf 0x132834))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd5da4246)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43b869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c64869)) (.fork (leaf 0x1762744d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc6d8623e)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1121dd)) (.fork (leaf 0x11318f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844e899) (leaf 0x146685286))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12781e)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x1da2b45582d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbf57723a)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xdc5b1360)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023c4778d1)) (.fork (leaf 0x10f19b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xce595242)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1a625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe6dc6250)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3cc728e3)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x104a07) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744d895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x122814)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc32855) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10213d) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644b889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdd5b324a)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a452889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xb7d68236)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b23544c859)) (.fork (leaf 0x19226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613425843) (leaf 0xea1942a845)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x124818)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43a869) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x12222408809)) (.fork (leaf 0x10e1b1) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10e1e9)) (.fork (leaf 0x1b62744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10c15f) (leaf 0xc7d8830e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1c237c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e891) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe2dbe24e)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c48851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x10ea1b)) (.fork (leaf 0x1111a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da394718a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11a804)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1c23646b899)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2744a81d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x123816)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1dc39837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e2744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc4581300)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xdfdb836e)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 13 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e635469853)) (.fork (leaf 0x1e61cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c470881)) (.fork (leaf 0x1622b45588d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce38c53867)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbcd722e2)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x17e2dc53837) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be27c4d897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12589a)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c69897)) (.fork (leaf 0xf61cc3585b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10210418821) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17627c4d81b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xcbd9031e)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0x115623444))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba354668c5)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee39c6b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x128820)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb1d5c2b6)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ea2d459895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x17a2744d88d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21dc39867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722844c889) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2744680d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xdedb624c)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc60881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb9d6c236)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722dc53837) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd8daa248)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc9d8c240)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be36c6789f)) (.fork (leaf 0x14224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe3dc024e)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c234466851)) (.fork (leaf 0x1021c436831) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239462865)) (.fork (leaf 0x10e195) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xb5d64234)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b899)) (.fork (leaf 0x13224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xd55a3246)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b23544a855)) (.fork (leaf 0x1021e43b875) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c456891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc658523e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x11218f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb215429815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a839) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1822844e899) (leaf 0x145e84506))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xe0dba372)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 6 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x115197) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11d88a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c440871)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdc5b124a)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61ac2d83b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcdd94242)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x13625449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe65c5388)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2b452825) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb0d5a2b2)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2744d895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xd0d9a244)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11e80c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12681c)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22c454889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c71867)) (.fork (leaf 0x16e27c4b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10e1d9)) (.fork (leaf 0x11e23445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1be2844f897) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd7da8248)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e434859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x15222414809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x120810)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1722dc5a8b3)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822844e821) (leaf 0x148689288))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe35bf24e)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e2344668c9)) (.fork (leaf 0x108a0f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x18624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2d452895) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd45a1246)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b235462855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c456891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11f80e)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3746689d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe05b9370)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de39c53867)) (.fork (leaf 0x111197) (leaf 0x125643484))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbdd742e6)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f636c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e27c4b88f) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xdbdb024a)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be35c69897)) (.fork (leaf 0xf61cc2d83b) (leaf 0x130830))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x121892)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1a233c668cb)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1458da))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe5dc4250)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c64851)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b235c6a859)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x107147) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2844e895) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xd259d338)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc33837) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc357f2fc)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdf5b736c)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e470881)) (.fork (leaf 0x1762b45588b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbbd702de)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2dc53897) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd9dac248)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762d4598a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcad8e240)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15629c51883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe45c124e)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2644b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb6d66234)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c4c859)) (.fork (leaf 0x19224444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63cc71873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda19422825) (leaf 0xd5da4346)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43b859) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c456831) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62744d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10615f) (leaf 0xc758723e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x11518f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394568a5)) (.fork (leaf 0x1722d454839) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422744c821) (leaf 0x146685508))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12789e)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d439865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x4e01c)) (.fork (leaf 0x1da2c45682d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbfd782ee)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e27c4781f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdcdb224a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023c4778b1)) (.fork (leaf 0x11419b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xced96242)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023846c8a1)) (.fork (leaf 0x13625c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc6d8d3)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x275c4d743658dae0d7a1b1c9c713960bb21b0c90d121e07ca1afc809100607da1aeca4b08ea0754110435b93d221e21abc4c710121f3a1a9c59b147d0c964448324869f0d0c19682d185a20b4c0f843298636219c192c88d03ed0c8e2cf8a3e854b0a940f84321823604740fa431b949a218c0cc886686330c54162c2c9058a07c218ac2a7050d0b3616782cd03e10c3e7678ede84f709ec696430984f634aa17cc27b1a510bde13d8d2685d309ec6924227844e3102173c227187d0b961138c3c85c7089c61d42df844e30e211fc23f18650b5611f8c30859708fc61742c3847e30b2160c23f1855092e1258c14857f092c60942b18496304214fc24b181d0a761258c0c8537002c602429984da2eb214bc26d17550a561368ba8852709b45d3429184a62e2a130c26116f50a3e1308b7884c7098c5b6427184c62daa124cb5d04e209245a7428d84e22d2a02bca3b00ad0a2e4e385130d490a264f48938850f0cf4196427f8ae2283c38e41138226290213dcd210002348a13ccc170c0e306213bc6c50d8e1b2436581f71032207452c426f834a2912012ca41021e009408a426980f201ca12fcb83170a096628a8a46849730240ff8c0a847f309c614860e8477305c5498c18844f30d41018c36818b159c0628a4a820f2fd45f98bc7151a2f2207ecbdd01fa2f7a005c00b17de2f745ef8219001609ac1368bef020e2e745d68bbf001609b41298bef020e2fc45ea8bd7178e2f245dd8bab04ee2e6a10ccbb115122eca083cbdf17ba2e4c53d8b94801709e4083826d175e09ac5d08269172209845c0823b044e08fc12582590432002c76e8edb1621002e0058b1e84330864596425984b22cda125c24b168908fe11f8b54844f089c5b2423b84be2dca083c26d04d6094c130826317862f145d88bb3175a2e745cf8b93172a2e345bd8b6d020e092411d8b4d169e2d2459e80db1675041e5ae8b5716b2041c137427984da09ac1298bd917b62f1c5e48273177e2eb45cf827797162e0c53b8b8484e72f245e38bb115062eca138c271167207e459d427184762cf2137c5b1148109b65d18201174909ae1298269171d094e135826d04a6092411d8b5f16c22d645a68b4f16922cf406b8b3a84db098c5b7426b84c22df2134c26904c6097c5b8426984c22dfa131cb6700062da2130cb7503fa2dda12fc22704a62d8a113c23f044e2d4a11fc24b047e2d0a125c25904962cd212cc25904be3b6c76c8b0e84bf002c58e425984322caa129c22704922d42113c23f044e2d0211fc24b047e2cca125c24b04a63b6476b8b0c84a7002c58d424b84322ca2124c22704762cfa113c23f044e2cc211fc23f04923b5c76a8b0a8493002c58c423f84322c9a11dc227165e08ec11f8ed31da22c1a11fc00b162908ee10c8b22844f089c11d8ed51da62c2211dc00b162d089e592821994762c82005ca37162500260048ac10015084e0048abf001508360048abd0015082e0048abb001508160048ab30015001e0048aa1001500160028a69000d080e0028a67000d08060028a65000d000e0028a63000d00060008a61000507fe0008a5f000507f60008a5d000507e60008a5b000507de51e8a3914a907d651d8a3714a507ce51c8a3d14a107c651b8a3b149d07be0058a35001107ae0058a33001107a60058a2f0011079e0058a2d001107960058a2b0011078e0058a2900110786511800a83bf287c00541dd943a002a0edc9fb001507664c1800a839f25fc00541c792fa002a0dec8fd001506c63c7800683471e3400341a18f16001a0cdc789000d06663c38006832f1e1400341958ede000a0c9c76b000506463b0800a831f1d7c005418d8c52001a0c5c627000d061e3128006830b188c00341838c42001a0bfc61f000d05d630e800682e7186c003416d8c32001a0b5c617000d05a62f8800282cf17bc00141658bda000a0b1c5eb000505862a7800682bf1534003415d8a96001a0adc549000d052e2a38006827f1514003413d8a86001a09dc53f000d04e629e8006826f13fc001413189f6000a097c4f5000d04ae2798006825313bc003412589da001a085c4eb000d0426274800681f3139c00340f589ca001a077c4e3000d03b6259800281d312c400140e7895e000a06fc4ad00050376255800281b712a400140d7894e000a069c007094a0012068c00709460012067c00709420012058c007093e0012050c007093a001204fc0070936001204ec0030932000204dc003092e000204cc003092a000204bc0030926000204ac00309220002049c003091e0002048c4670011023e2318008811b117c004408388360022040c419001101ee1b4800880eb0d9c004407185360012037c299000901b6149800480d709dc000406984e20022032c26f0011018e136800880c309ac004405f82da001202ec1690009016e0b3800480a30594002404b82c60012023c1610009011609f8000808704ec000403d8272000201bc137000100d605080048067027c002403180e20002016c06d000100ae035800080530194002402780be0012012c05d0009008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x12547514685892a3a82341c29517d1097e12f8b868bf717ec5cb4675948e1444331ca470d921a7a330ccc90d9a332a31dc3f712ee0db41f44635948e1b1c2ff86a28c67291c52c829b0d961a7a314cde1111e378a313c2c506820cca312c00503e9188e683825b1a09188666b8cc919962a7a2f8cd8f101636422d1c32b15020cd22c1c28305d913561418a4c80ab015426a8a40896f1024148446986be17c40fb43a3818611dc11641ad835a291214dc9c11376296214bc46914b226ec4d8429187d22a941f042739116221c52c426d8a5a0e8a135c40d07d9099e26087ca84b7096c1358267148909ae3a78a4084b7292c12d87531481094e0eb81d503e1092e1aa8a41047f14b42e0423b85fe223c526422786e20fd41d440fd83f212da07bca470d462b8434f406b808a01ac0f840cd8c161b1c35d400b84761884113823f04c2309412582970522002c129826b04da30145f98c07176209cc07b8bb317622fd45f98b83170a03342c18a3e81ef2e2c5cf80fd17662ec45fa8bf317262e5407b85a3148103f65d68b9b17562f045ea80fd17d50a461488bbb0536041c5e842978536041c14b8bd517da002c60346219886313211dcc6118be1884627823a8c43098461082d505ce0afe6218c4a84c30afc310829517da098414b8bd68c43300c14a8be717ba2f7c6008bf5151e2fca14ac26117a62f44139826384922eda130c24905222ef2124c2950c42188c13082630c3e0922311c25f171118862fd8b988c3f187c5208b5709aa2d6230fcb5700aa2d6230ecd13000e345230dcd4b000a353230ccd590f32356a30bce7507f239da30acebf04263b0214ccec700123b2214bc29117820a642fd826b17390a4614b861504be0a4230ac5fb1735097e5c18a47170a097c03f8a3e8c27291c4e286118c0a1a6a300ca45036e01241c645fb972614c45ca41a997e62fd42f285df03ed06966c48d9d1b3e363c6c88d83155a35ea025ca45034a012c0d445f7840207d2261c4c30c9917c63bd87d28bdf1b24363835e8bd720342f545ed8d42291a1e6ce59079a396a2f5c81103ed179e2e586d908b1176634c8a468b971b74370835e8b5b29042e285ad0b8717440fb45bd81860d54197459d8b3a28fa110ca4b039211ec128822080ab015452245b3878a0f1c0fa45af870a0e0c0f845ad9482171409d85c08b53218c52645a788860dc421c41b1910606c443c459f8bc2178c52c459b929a25244a3894b03ee176c2ee8a588b1b39644a78e5a8b17228445181f68b0f1124142891f075516060a4842a8aff0fa455483e28afb292c12a822a8af70ddc1f14567823207dc00283208aa70ddc1f04551949a0c0c222828505d5083e664820f1995153e2f385e914b1153628485968a97196c32b8a588a93196432f8a58892b3a7474f8495139229322a3c35f03ee1dcc3e8454594961d2433f87168a871cb43894541913e22640fb440f948a0e3c2078a95035514fe36a8a588a7b25444ab8a588a7727a409e88828a730d7c3e6453798fa324a29ac5210d7914ce3068518822f045c520452f86fa149e20483e0893b220c56a8880885b28fc24e842d0b2911a64ed84688a3f28fc0ae814b0b29088e1118a4a8a3b0f4c52b45018a0228fa28dca45035e2a5c1c6451993d60d8449e446182ce118228bca4104aa046228ac48b09561afa287c62d0a0b17ec2f945018b4a16c42cc44ed902a13b227fc3e1156a0f9227ec89714b113ee2d285b1064513e64f48361127913d6744820b1d1513ce5058a2689e32a6c11141b1827a06c2277ce591cb625744af81f689db175448044eb93d221e2274ca4104ba0462273c119148113960fb877b10d5138e4d78af1136913861978aaf0655137e6d98dc889bb38841028e2289b33aa426c44db8f9a200c22d841a8327064c49f448f891e3aca26cc48f1d61127e24f8a4c89af15642cc44cb93c6275c52c44bb947e1cb42ab8598896b27ac305893889671fac3f087cc8963282c4f1874d144d12be323817f0c8912b649d8b05127d12760ad849c8957061c0c18642893b12740fb44a993d221e2253c5530a0512960c581850c85128e46c88c90659127624e81a10f9112864f48878893f0bc455182f2893b056c211449b83ee0d7c3c987730f9d1266522840d0719125e72c83c91cb5125674e84491d3d124e3e58af70f91124644d8a58891f3ab41068eae891705ac0b6864289130d844d544878e2a2bc438d4483900e25943e6446993ce2962227c44f147d119e51f872d0aae165a232c55f0b2d118e52581cd082d10a6464842888c3058c32241af835e291222fc739148d11764b6837107c5116e0ae818303ed1166402880714b1113e2cb8ad70b2910b60af835f03ee06643e4442b875a2a8c1d7442991a6236452682c70659108e0cc81f6836306c40fb441f9992081c665441d8fee2bdc3fa441b8c861f340c3835e844b089452543298652293220cc3610511105e1108a4a882b19fc4f586b688270ddc14444118f2610163ba87ca88030d7c3fe407f80fe145c52643d987520ec402e83c503e90efe5228159081209ba152c2ab05490e8e4f686b6873307fc33b85f90be50e5e30681f28727194432b8324845708ac54e8224872327a443c438f92ee0e360d48a448717280c4e0896b14350da60048a0912ea278c51343679376) (ReplayFast.packedGroup 6 0x26b23f2c2a7016600ea345c3730d151f7e01c80b3005d1f760e981d103e11f6e0aa86b28fb306cc0db81f48faf110c21c4583949a112452682c5067a160a3e4c24f046608b23e3c3f50af500ee01d802e8f8715a4281434d869a235452647bf856a0adc0f847ad9212242c0f9473b8cd6291a367c4590d9e0d7a1c5c9090e15084e46382130e760e2a1f3c3f505420f9a3d5ce3b1c950bde7188e0d05ed1ea66f38df88f4b36f46eb47719b7a37423a9cd951b550a3e1478d7e8e6f35ac6bf461d9ad6361230dc61d0c351cae6678ce48e37333c67547198c2a32e238bcca319711c566518cbe89db13b4649429d853a31ba30ccc5518dd0ba614e8c6885873154634428f8c320a3c16182e91a6d186630c8d6c851f1a8c147873719f91a8e351872b19cd1a8e30b871b19a1185e30a87191975185630a8717194918562768715192914ce00087ff0f621dc2276c2df0d4631fa16fc29d05be31aa134c1fd00260b34134429d85820a7462b40ad919e0814276407383fa02b403c81cb00e5129e28381fd0cf214a4253450f8132025429944f583fe242c343850e89031cec10988d112d6274450d42438902090a124c2490ea509c61248be304e2185c5fd42c184920b0430a8be4892b13d424a474f89ea1d3a311c6230e9d1e4672b8e668f1f3954733478d9cae39923c5ce551cc91e2671b8e468f0f38dc72247859c0a0c223b7cddf1be91db66ee8df48ed7377c6f947699bba37ca3b3cdb31b951d966c58da08ec736346d047619b1a368a3afc2e51aed09ee678827a8ebb33cc13d475b998e336a3acccc519b51d5e6638cdc8017002c6454755801632223a9cbe3058109263a9824917711d4e5da8bce85333adc14c42e79d6a0a6216aceb71d750afe75a8eba815702ac639428d815631c2005c0ab001631d2130c28d18b102ae3a982bf05ce0b54055826118451d4e1468c5c8ea30a3462d42999d720a62247ceab091d125674d84948e9f3a6424a46859d2e1a123a0ce950d0913d673984f48c4739c427a461f9cda187a2fdce6b0bf50c26709830885f3384417c44dd9c1e137470b8e1a89bb137471342e59a7a0b92171cd3b05c50b2e69c82ca8c3734d4161461985d2186430d8d331a7e350230dc61b1a9d186630c8d5c84f7340c13d429f9a020a7a149ccff0525187667d828e85d31cdc174861d19f2188c684461d8c3a345a39bcce30e57333438dccb70e33328438bcc910e2b31ec351cc6705bf0a7462942c197f209c214ec6170d460b7c1608c1b17ee0a72351cc431889185e5f08615976a2f2a12fcb4904bd0c3e5a3825e85330c3c14c86151d890a6614c8ecc861f0c3c30b86151d85185e14c8eca89eb13d474386171cf913d627a8e908c3f187c74286171cf5187e27a8e8e8bf717ec74186171cf117ee27a8e8c86130c2470b8e1e8613137471542f985f2385c70e42f989ba38a217bc2f71c2e386217bc4dd1c490b9617282f71a7e352217bc61b1aad0b9630c8d6485c70b8c1728d3f1a8d0b9630d8d5485c718646b142cb85960b8c69f8d4485c7186c6a942cb8c323582161c2c3059634fc6a142cb8c363542161c6191abd09ee13d82c30c463442161c61d1a3d0a7e184829f0c46343a14fc61d1a390a4e17c82930c463432149c61d1a350a3e17b828f0c46342a147c61d1a310a3614682e50156307c165428d98863122138c27105c60b0c14f8c1c84e3310c623425f852617ec12f828f04e20a3430f459f9cfe25dc74044db82ba136a2b3c52d148214c4292856688af115c441414183fe05540a0459b80021e7c3b844d5938a272c4e384d5076116060fe80a3011601ca282c1ff0a090f1e1e3858089e7251c4a4859f0b35002600484f28a9b28fc2ae854c88270db420944b1801212c208cca410052009c08c4599947e166456683228d43291c3518acf0d41121e2438a4a8d3f1a7c523469d8d3a291a389c6a3148d001e003876685db0bb4526470b80021dc2105c20b13091bc61068a008ddb00143c8448584261212078c0f1147d165e2cb8a3e8b2b165451f46e58b3228fa370c71714951b763898a4a8db721a452646d990ca293236ac867149913de00184f68d6b081448046b383fe0502175c2eb14990bbe1778a4c85e30bc452642f585ea29321b5c20506d50bce1798a4c8c57080c31546b183fa01ca079c0f3147d00be0fc802e835706ac522416f840605ba0d3c1a71489019e00180668be707fc2f94275800e09d2354c21314351a6638c8a4a8d071a6c523411182222902087c10f148108a61148a4a845708ac52545c78b8e2902281c1fd0a0517062e08a408b93172452045c58e36292a246c5c514810ac638a8a4a852b1c44525426380121232055c2b101562ff45ff8bf517e6041c14a80ab17fa041c5f98bf517fe175c5208bdf17c62f341318bb1018a2eca14aca3f02462f745f18bcd04c608665d880b9176502ae341829517be2f7410c829517ba1a6434180ab04c62f3c5da82930bf6097c14782710c3e0a345a38a6d16911a6614a8bdd0d0628fc5e48bcd0156098a10ccbc7179a086413140ab976202ac5d942b39bc215046f142ad855a0acc0f84691818202f40f8468f948a055413744bb947e132425d468d948a05440d981ae8d170dd40f84115822a2902344c3e915560f9a30fc61f16b50a5614a8be6892b))) (q (ReplayFast.packedGroup 6 0x96c35f49fb93f6291a508c04904ba09ba500c571148127fe48189fd93d226da4fdc6730c250c5623983148b87173c2e145c985060d8a246ca41091a2b442e449f9823e048452b49f780e207d24faca3f0ab60d4a244c9eb091127be08382c1130a2f7248ac2c510e923862b6862f09a62092030c06500c20e32435c7ad10351e1646788d714b11d7e14289410e15167e2cf89148ea3167c435434d869a1e1217bc8e1069a0bda2fdc59f0bf513761a684dc84f309e43a8461b8786186a165c3c305950b8e1e182e2853b0f0c3af428d84f20a32130c27904c1097e12f8279053902ae13c80aa851f097c13c83c3051d1c6613c825f0e31185e13c825f0c2d0ba612f827905d11a8e13c825f0d4513b613c825f09d90b7e13c825f05bd0b0613c825f0581041e13c825f020d185613c825f0c2a32fa311c59f0c4512562cf84948e9f167c3a7461f8b3e187a3c4c8e10f111e1e470878685f30d3417c4309869a381c18449e791c238ca4f2c8e11c69278e2ae856103e51e0e46b86a8850b1e0c1428a4c8dc729340f987750b511b7e37186df03ed1b6652386650d9203da079c97707c103c60798a6b01e11b5636c8af30da92786204815704dd27764f5895193862542154ca410152045203fc07f148d0a8e15182a903e1276e33f89ed135527664f689d78a4a21f24eaca4d0682127a2ebcbf50bae2fca10ccbb1176608642ad8a3e93a31fbc481893c8e23292c33f8a4b0a8a1d2457287109397292c4e4c24f045126e639c86449353097c13c8c6509d926963d088be93432914127899d82b206b24cacc770cb125063c9879703e519b63368a468a431b2429086ba839f073c0ec89408eab1c94523400b84f21d544ce8c6313362654005499d851a002a4cdc901189d238671683771c5d09e613c8a4687870f0c4708a4c869b382c704834d132f236451f499584c202aa474ca4b014e09544744991816a21d2026c1c5009a146a2beca4b014e15f24c6c7730e1526165fa812317e504c609880db03e5260e520856b8ad615bc0f941a1834221ea4c0c199110500e601c802e85e7036c06b85c084b3096428982f2908728fc2e884c5108625fe56586e48ba7174c2ea8a589087210c51f497d84b2144c24f481f92f62b2c40f45ad948207dc26885ac87db10241f6481f948e1b1c40f497b948e1b1c30185ec8e6b28fc2e987350645211e3e681970f95140651f85a50b62211c280473f8e7e08920c1c68303061a7a426ca470e7221324bcc07112e30c140fa4129825604a42ca443b887610e24b7c3f707c525b62688a4504aa29024b1c26f00861efa439c35f10e607da45bc35f116d25861af81f70efa1f4a4a8c903135d253e4f582388fcf1f9c3e94947901223aa499c52d0d8524c622a843880e7022c039492587de295a43fca4b049e105a09ec87910fe220c09e81f6923f27b448bc52d10f12456729879110d624467308e63092e3924726469d98ee071463c453598ca0b0a266ca470d921444138430f888e1212138ca470d3a2b7434f424986be17bc29a41078492041c138425f861e133412f490b9ade360a484cc770caa31e2145c7390515240663b81bb18f123fe29481f291fb17fc32a864a91f738f472648f9857e0b9a47bc26d148123d664f8ca691e70954112458b9bc2162c6f148f18d7a05cc35b48ef8eea1c2a476c1c9039607c2475c4c712da218a474ca4b04660892473c173031a12b22b3c04b0acd04d652386c7026923966dc8dc091c701240d348e19a5e0a14698434d9c120d3470543c39a5e1e0c69843c187860f0246fc883027a21e246ec7811241236e11b823114ad17d62fa85f291ab27b4296826d02e61af2454c6c5115122de0fb84690ef61f9e56387d084731b1c3f34135948e08e42f685fe82672fd45f98133026a07d245ac5f303e522ce0c285ec915722ac52048b1864a2212455c255021d22a63658a58914f37646f748a58a5607ca450c2af107522665258255082d21fe44181a10ffd21de43b832510fd118e12884628103020452b488f86be1ffa43bcad5109121d61a0832c90e71df43e741258c8a0494325487186aa168a437c23b03e921ae311861f091e1d0415f84d905cd15f62be8a4a87830f0452b457d846615f2434c6c903ed095e12b8a5690cf0cc4553832c90cb329c65e48638f9a2bcc3e748618a16140a429c40907c1213e520852d10f121362ff868290971b2429286bc90930c944414837947e13143e688370256211e565859c908b141c281412f898e1f34097864689cb293419483250a221392421c4c50ba21672420c3f70afd171e52085cf0a46171a41fca3f11a6132451f85130e72165a41eca4b04620914115483b881a0f8241cca410186095408a444993aa11245264837825604a4372414b8d06052c2f64835947e173c2868352816702bc05981f090671c94413871c906325dc1f2482f92ee10343fa482d83a607443df47e78c161afa369c4430fcd1b3e1af86d30d9d20ae14a8ae50dc120a625f80fc904f18bc31681f2904b130407e482382ae1aca282c62d0a0920861af87fe903f180c34e481d920a241c0f9481b8eee1c2a0b0ca4d0a221a7c0b086d490230fd41f1480d8a421b243fcc6c115c61af23f9c0b50f911fc60e481408fdf252c4a681f68fdb096451f47e984b6093c37047e78892) (q (ReplayFast.packedGroup 6 0x1362593cda71b5d2c965888c9896472c4464b46db9b4e36c22f3c35f0ff5065e26987f4825304a419281f7032e1b6a1b2c5e706ca1162590ca4106aa0caa194c18306512a1e1968a87066921a636388688b8f051435945ad8c0e1a0a0a7c14f0d65023e52085570b8e16b2040c3ad01020ea404783ac8fe723b43f94b1f99aa327c38b471b8e360a4a1d0c4c703ed0e761ce83a105d91ea63d48d7a963b3a944f98ea68c43330c3104b1b948e200c404835f1633143458bc45b16291b4e22184490da62c144d84b1586a62b1419148b3831a22ca22dc68308b61a7a589c1450fb52c46646866d191d2c3e1fe83e2805300a40fa4b0d947639423cfc79f0f4207ca113c283044d1cae395861a96171a2c1f14b098ee20bda583c33315560cc2580c35501520cba16fc0b914822f7c4c282de883f11dc4c842c186e211cc408421981720b0420f40b997622ecc10c80b914812bfe4c18d8695fb0d0405483308ce319bc33881f285830b0408385d717bd0f961fe83e495470a4c6698ce894d7137471e49e58cc6279214fc145075100ce176803305e90a4e551829284f72a8c3ab8cc304f6335c14e8ced0eca0a7c26f89830ed2361c1a68d9d0f1636c453587508c372a8c30d4afb95460a7a3aecaa30eb92be6551827a851f2a8c1474af788860dbc1d84aef93da19ac4d54ae78d3e1a0c2ca80f508b52b8672482e51ca2167c3c88e3d0ea238e42c68e609503291c2898a8095bf0304027802e8a1310f4220850895bb11042424ad387f2211c2644acf938e26ba566c2af1597103427f4ac99482014c4554ac7941e26aa47accd70c42198447a4a13844a13c45094ac386be11a426388628dbf1b7c5234ac193e214ac43c4abf98ee197463c4abd91121272409cd8f10263642532c12514ca192a55dc939160224ea3d5ce5d1cbe163471c87aa9543396472d895f15412ae63268ac70c95181e3038a468e431c843978a58956f00140fb405d80ba0ec2559ca0f143d299e0448a66955f183c45a4aad8cee19e40f94aa98c1a17ca553c449088626ca552ca45049e0efa2edc5db0bc213ba551ccf70e7a33d2055c0ab18ca31b2550ce591436396a54fca47138a1a0a54bc561105122d63d688b4952b11cc549c2c710e92a3e23d80b509c128be14083a680db230c4658a2f00da0bb2051c0a304d12a362b4856d03e514260dc81b514ad140e2848502951322e43cc832c950b11ec1164a83948e271c33582709503291c4e387390cee29d253fc25306f21aca535cdc5149339846ec8e511bde29b451d44f1949613c4112446388c6292a4f2c18303ed22864f5866b047221a435f478984b6093c35e4491912612423c3c32511051d6e23d88a08eaf1d6c3ab8cc91996330454f8cb2827f1b9409f8596878729045ee8219020d0c2618483c285970c243c3429385260b2a146c28d190902ae0558c86878727943c442e593ca390a171c2e307860b946bc4a3585c635d24c1c2e31ae50be670182f891df031c535455b8172156c5204575817215d4520473d8e7a291a2b9c0b90ae6290205bca35149602dc1128255130521ae04d886a82c305845234583938e160a415c2551055207e3c988ee8f87207c523473f8e4e1cfa155c6710a161f0a01dc2ab00752046153881084d300341344039809e00e250dc3d71435208e5248a4a87030e0441146d58daa293253ec66f0bf218b42f947038cda1c0c20b4995932a31e230cc2790c3104565208089022926d64f489b494f7271c4d84a7993da26c21bfc37f070207c253bc4c50fa129d62fc868292a327a44a84a7193d226ba537c3f507c529b670082f894d703240f845fd8bfa17ca534c3ab0762181c1fc86449457073449845d9938e19ac515437986f20dec0f84337948e176434140c586aa0cda05fc0c70d6102ee05d80bf03e102e605c80c5147d045e520811514de045a1a6c34d0f0d00e60528038826704cc3148a4c94cf290408a8a7109cd279e6f584dd93ce37f426e4a65831607da099cde1060a378a093c021003e2fd45f98133024e28fc2eb8a4094c712bc1af47a99b1e2ab46c842f78f520bda51cca3914891c8e52587430e461b82530ca4b052a2b6434c4a5f8246177c51f44498892291a52ec6690a562112128ca4104a2045252dc55f0a0e19a452740f181e228fa2eccae70bb129566f089791bc5294e6598661197a334a4dcc4c9137127be06387be883f28fc5e489ee841f083c20f8a5694a3291c39c8634949f14ac281492587e62492310ccd90c4232cc65e4a49845229fc20b451d947e1ce428e44bd897a03f228eca3f1192132437243cd9cb2396c1e6851c9487332436f8cca93fb0d844fe40a3814602940f84a1b87aa07d44ae8a1a947b380472882f9147727947204a39881a09ba51bc40d07cd28d62bc857703e528ce5268281145104460878a7d022128c62988878945f232c46182f0945b292c2bc8a22828f291c0a387250d0528ae4f689b69453293417a8a7505dd150e52588270a85288e04b80931446292a513c7490d6d28963938a468fdb1c9c289859680ff01fc3f64a238e4a209c36e4a218ce6271c4db4a119422291250fc67f13d626da50ec9c70d05286e00181f6943301240d74a17938a26da40dca45035629bc0d6479b8f36206a415ca4b04b619fc4154a1583e60d843cd870a9427) (ReplayFast.packedGroup 6 0x2eae64e8ca71756291a5f3c90d103d2f964d88b0513592f8e520811b02292b6e36e8adb0d312b8e6698afa88d7041c10c8bdf08d62f2249fc94315c624fa5d1c98317452f8651f84c50ba21b923f6ca3f0ac21fb2179ca410e920bca5edc7430d7d067629686bc822706740894bd9898a1b9216fca3f17920b7a5ebcd9d0db52f563958661148d1c6652387190cc21caa5e9c0c304aa1c0a3a9cd7b0be21d4a5e8c343150d0cee19d83510661294e6538a52979f0d8449c4a43858a290a5e6c67f135d2f2e3df83e2978b19ac56742d5856a0dcc1f1429985aa0a625e1c055105d09d61298ba6840f081c13a4bc182660bda56ecadd148d2efe3cc83e2977b00ec1a74bbb81de1f4259fc55b0e7a27821fec9d30a2101061fe80408cef1c6c3304041808219da288c511167d2ee66f582f8974f029c5d34bb7854e2c3a5dac0a901892ece51a8d86976337b417c458183a6160256ec5130e4e060a56ac23d15b91b0656a86c08f3720743cd81f2975f2fd42a78bf28467094c119822c975b199443486a097571c545354b798cca21a435242e793d2250a15fc2bf05cd02ee05d8b789753294c14942f3948214b41798a8c8fdb28fc46984bf0fd92e9e1198b78974b041c1614ba39b0e2e866ce8b20973f37343b84b27858e290e19e8a869393022c35848139392292a1d1c25307451cde5b08b2710261cdc521872a973b38fc7268e630c3e125416a829916a217ec24b8e5c96f7359c57c4b6593e22aea594cddb1bdd2c963fd80ef10c52be630e85f116c129fe10183208a071574281475d802e004c53f40a38026005405145558f2e155459442e38eba0b8a3b3caf905c50a763ae829c891f2be414e42d5891e0b5215fc48f057d1b6e36d876696471b6c6e34b218db63712146c28d164902ae0558b2495f733bc57d4b1b99062c8a58bcb17147d29a658d8a3e825304a4526459f8b3e29a258ac57316412b4e5b28a4a9387270c52644638aea118a483c3f515a521ae1bb847f07d11d7e04d809d0ebd172e04b886a84831cf4120446b96f6292a1bdc37b0b950d1623583448bfb241c2fe49e1962a28fa470c79711c119ee4f08a4480cf19ec483860d0a09015e02a8056807f00fc08e81b70092019a5aec76b069a2d721e8c3cf07a20c825aecdc11bb637bc3d28b5c97370b1c57e4b99918622fa154ca4113f20aa25cbc2c70682219a4adc95b1cb5289e2968a269033206435a4b95929a182449f48618a5621825afcb5f1cb12e4e66f829286f30b4c1bc4b918cca1c721bcc2d106f2172a5c7ccd30e352e366e68dd48eff0c943f7877f03ed2e2e16382868fdb1fb451f4b898fde250a333c60d0cce1aea5c3c60b06492e1606f81f2970714944424b81831624ea5bfc3cd04f52df629b8714955b2ab45674b118c3e17ec58844d98c3e13623bfc77f0dd92c9e6cd8b2696f7155c3a48b649523096c34c4a6b8cc2334a33bc34305710586523831b0cee060c0b043c3878608644748bc691f338f430f8e4d092a397424788f88d0b2fd40968bf289b312542fd848f0d0a0b5426c82988b3f0ec454883aa887f29ac2cf434587fe10fc1a24b7984aa08b21a2c345047a1212048c09107552dde3bd88030fa12dd6406823903ed2b4656880cc8bef396472d84ef07ae0f542fb41a38346250a4fac4170e7a27d24a5c94b12852dce12e810e96e30f541d84b6f85ca39425b6c22f045917f633385fc8217042c2cb4a1b92be286a5b5cd8316c1068e0d187fe96d3080c0fa4b6799da2bea5b2c6650e4e1b825b1cc8116452d866cc8b269147228c5504b2d91a62cb25afcb4b1cb52d7653689a99bd626a2315c6c70c552d6e5468a4096b314dc6544b5794822f742eb8614935313744d44b558a6e1c5a5a9c60b12be24f247cc8f90bf62d4634284d8969f3754599cd99164e37024e1c9c31665132e26589b6963f32a458f4b4d800a06a258fccb314a632f458f429399d20a4a351c8ef0459186e351861a96970f541eb81f4965b0d7c5964b49898a1f325a3c32503ee0d7c3bd86ec8bfb18342fe403b809e029401d4a8d951a07cc26980fc8b97074458943658b960d925a2c60b12be24ea5a1c5ff0d412d060f982ab8a520aaa3a9c7370ea50cde3ba870a826319140988336967f223436a4b3d8efe2482088c1111481184652389d30c211b3666486cd199505860b081f68b5b05d44a143ad87620eb422485ac9677292c0618898967317fc32649d78b86166233ec88d13ad140e33e8502966f181419b44638aca15642318a408217042c1a948c591b2231419645038a56140a590c5570aca2c823bcc7790e152c4624a868516212cd602a81ae96671e042d44b318fde250a597c60b12792cb643184c508d119e610081f68cef19dc33c86e28877113421d428f851e1d4a4efc9df14b12cae07a859492b725544ad8a589653134c4144b1d8a7a1bb2588c48f09b223e2570c52d13e221e23d5ce491c9a1eaa3a0c74109b126a658e8ae084f7369c58e827a8b3f2c742cf40b9962202e44d44751963a1d423a9cda70ea51d9e6d3876689bf369c26f425f8172097a147c0b916220a3a38cc0b916221c6230bc0b91622185a174c0b905d11a8e05c8b110d4513b605c8b1109d9041e05c81068a6f2c4429b4615962202e430a400b9622002c64d8cb0891f2c7424744d9963a)))) (q (q (ReplayFast.packedGroup 6 0x1b42608a8d052920065208a8d09a61edc3fe880106e20abc239897707c1326623982af188d325e5268a3305fe220a14ac0fd099e291464b825b04aa0a5264bc0a914620c8410185411105325604b8093104d324e3d0857900aa32463178824991f15e43d0862f104a15e406f80971606291a390c4af100e1c8233ec9ed0cf93236621850d06bd322e1528c6098e3176c4ad4c51904e1912626c40906fa0fa2623c2c7176912c64ba84b087cb0a9c1f243c787ee0f1a4ceca4508122672621cc710fa520a63cb88289877132439685a098570d7c3fe42bb85761072609c531095101460288c2b074d303623985a695330cf4621428d851a31dc0558261189e2a6463c455190ae0a141758551189929ae55a8c0c8a0b18b428246778cee291a080c355083903ee07d810089db13b45354aa9812a2aa25f5c4ed188d018e0318a44975b026c5f549fb975a291a195c7950f3211cc19546d18eaa27ea0f2c1e50da10efe1df8a44973b30ec5224adb920a314256acadb1495205e6098a44829b003c0a6423f847e29023aec75d149516061a58ad480830a9c02045118a2229321fec3fd149913665ce84d8852b0a5452542cf859e160211ec23d102d1b0636086be8b77096c2dd472f92d61cba437c86f1bc12c9e23982a7164d32264f489aa8033007400c869c803f008c00f869c85e70bcc0f94a01949623b443f47e984ba28043f444cb8536132a585c3f51615082e4b9820a922f27c448b4c8784060aca642c9e91105320e3cc8c56815b22440564c81856a0adc4764c7f8f7e2a525c2c1671709197632e864698871c941a38341147e040c26489e318861f323ddc7bb06be1ed409f4c7d969628bc0fa486f9bc604cc437499188f6264263dc673138a26ca63aca47138a1f0a613cc27148d041652282550c01040e2fc89b88203046c0808105020603fc08c4c73949a0d0403c82ec9087210c0fb4c71958a1f3a637c1bb103531ae292887a984f14343314ae9836e309a158c1ad004e09ba104c321041227e214ac2b115d20a525f6c9f10a4a21e21a9c7270dca0d4c262850d0fdd2c0e5258a0f0ce628b45f64a79941e276e53c8b0313b531a63398c67938a26ba630c3f518bf0dc41f1458180f2160262ec9e911bd2f364f58bcc93f701fc4fd47f9915219943fc4c5b9cc2394451d8a6d18b32e346f846118c22291a62bc3f907c516662cc83230dca01fc1a382ec98ab139c29889ed10f10466025838d023207d2629c895113a2962628c7770e15313617d8a56989719ac4f589ae989318a46dc4c4794d60a4a622ca470e4a2872518ca3109cd27de02889f6942f37b426e405b8ce6285a023c04700b606ba50eca1d148d184e3098a46988704fc1af4c4180aa1fd22cdc36103e6166a61fc8df06bd06ce51f81b30fb20c8403e80f0987706cc61d4c3d809607d261dc151035930e61fb829e8c2719cc392861293ff01e407847ab938a27fa1b4c74b06d113667248e3f1c9a1eac73184d8986f052c45981f6902f0d2c18748158f2a2b0a13bc817102a09da5fbc279148a31946368bf6986b329c66188f4966f291c39c8b3694d7086413c8c6d16c632a430a8a6b148d0b561fb82d4986713244b4864e976b0d045da48d58e9223523bcc9410ef129de4048a7696e7143c0f946778c2e19da4adc95b1cb1067e520808b16e5044e0cf811298630ddc1b889ae985f07c43df8ade985b29045ef898505d1153651f88d30a991b4636886ce97ff0db420483e8932f359c3a949879316261c4a14347868e265a34ecc7718f2291434e8bfe8b7714c42dd810e9857011c02d881a985327a45634c27838a191a1ffc40b0d161a22187c3ff061d308616389aa931326244c9893c902f22a440b8276980f30845238c07180530964138ada984728fc46984c90b29065646984c918461dd40ca4c238aba1cb441389e302ca19120cac1950f952f0672e87ab17822d7a610c4731599307e239887087970f2c1e789f880bb01741d44c1d92aa082a554c361155129d64558a74983717fc5bc43a384aa0e8a60cc60f04d92ff612d8bfc814b02940174c17838624925c8c74917211e7626f876884c70994131472f8e5e1e7260ac0b30659184628586108eff242455f81f684af27c41928b830efd09161228256824b209c0924c1384ba1a3a607c6591035301e6078377180e2bc44f48acf148d30461308b6318ca31b2607c2af08fa10341f044e5938e1392576c88b15d9303621d8924980f0dc460349d7947e155c39684af13ad236e46d822c9817291c2ff864b030e1a82604c5ff1759301e20682af08fa0f82602c60d14f9018e0ab867b00c606aa4ebca3f0e5a275a601c673138e2f92600c8d30992124a53cc67f14f12ffe0df81f491a311f4408479d91a21e72576c887064a131c5764a918ce629ea4dfc4c1095d1e7650289bf0d51099e3ce826694eb2a44087475d8e5a155c243414d828605343ae43bf84ba0efa337c66f14e90146028805f10352ff6307826e8a0b17cc2828607075d2fee329827297f31c942574bf78a6a266c5b14bf18e861a621b5c12106d52fbe734861e95db152c32346b98d721aec5764871855e21c25f6c7250ce21b7229ac6190a6a2c6a11fc749047d2fae1b0870a94cf290408d8a668beb18242fa4be9881a0f821f5c37107d52b6e339872515b5) (q (ReplayFast.packedGroup 6 0x291a208c39317f509fe05a821f018629041f18c5712de0fd451f872d099215344698c0108221dec41389d6829f1d1413f41438286053a352ca470e4a18420b5c16b0f6d05fe0bf81870d491f8e2218b4b0fc610ac0a481f48fc70a045b847d795ea1f323dbc1730bd91e862398c4c8eb7183c0aa81f103fa209c0f98361073104865b081211b211d461508aca8e8f3094525473786da1a22390cae50c85071e3fa81c70ff91c16522804f077d08f6236823c87d70a9c1f54703858e1f5a065c0b5019620fa315ca3f107e1ce42898ad718450fae1fa83ea894314a425042ad855a20ea02fc5ff0c5500a602f80288dfb149444688848db30ab41f0467993e224ea32bca45035a29cc0d745c9921219e434e45c784a610e21e8c3d113f117060e68575948e32745294485846e12122b5c2b3000621ba2a9c3f912ee0fa21e2c07b14890eb614083c5075913de425835e891b01dc04286b084eb09d401cc2b70071118e3cc852e86cb183c360434995ea1f42117c3f717fd01ee2b9834908ea0d9412781cd045a1f2411a822f147e155c2318a41091a0adc1bd87bf05a2022c03d83f706e210ec1f484b98806102c52b42518a3e151a03dca4106a22c1c03d825086730d4419c8b06891b0d2423a837112dd1086523850d0db1100640487fc86cb0d241b286fd13e21c141a48475148e212c11c82af06be1e641b883f707d225dc3ff4369989a0fa44bb893886cb0dc423a896e86c70e1416843498e0a1bf423d83f706920ddc2bd890f121a0ad415b89e307d228fc3f98a47129e25dc1578799160a212c1af87fe86931c1438789e913550c360f8868b0b8d0ac6224842113650a5e140823b05d503f625c84cf01f90a566e08ddb0ede0d343c58c5b0ea1099e32b84f683f3290412d852d0b8106f61de826e829b27a44da8aeb135504865b08737101e363a018c07900620d242e440c58bfe195432640b78c1e28e204ac52509222212036c4dd00872e7c6f6402580da1e8401280b7148a01b404a88bd004a03140908a4b08f61e8459d882500aa134c021840d18ba208205bca4109a602da090c0c5004a025445e806d149611ec3d0882500aa134c5228a4116760954061866d044a1cf402184090c1612d4256898b1165010e52080c3148a095423d826f0086048418b87bf005a22aa090c60f07c2154c1de8288818b00940368a4b08f61e8406f87f5055e13fc3fa840d148902de3fa82af149611ec27f87f5081a2912012c06d149611ec4bb8025064e13fa012c14d004a01b40628095117a02dc5258a451406282423d89e9037a037c525847b03f20ad40908a01091a14b444285c102be096c1af86cf0e06182c35d414d804a01b40628095117a02dc06f8a4b148a25cc5018a0908f61e844f481f917a6030c523814d037a202440187e3056a28045ba852d0e8e221406684910801009603680c5012a22f405b80df149629144bb8a03141211ec3d089e903f229045e980c31132095452382250e7a053440487e306ca06f415a8a01004a24b44c586bb0bda149414a402583f20ad4129831f061a0c5c1538a451482095423d89af159e11245268267149a290412a80c3005a00ac41c802506c6127c140803503ea080c20085411705099e3df806b008600f41f482b107f2099c1428587006627dc17a42958bfe0d7a0dec97709fd0536525847b0f422b343fe40b7949611ec3d0882501ae134c3f08a410186048441883f907ea12ca04ac06d1496031423d87a113d207e404b8095117e15d42b1856b01ba03a406d8a3f148206f44bb897312ea291447488990e7602dc523873d04262b3427f87fd056a201440488031402094c4d5829706ee24b41f488a107f205320dec8bf0aea292c3fa81bd06ee1d6c52241bd855e292c23d89e9148a226441d873b037905360c78646818b230c52688c9147e22b4465806d018a01b452588c9147e02d43d089e9029a0abc18b831f148a0a5402a84d3115614c443c42958fea25d44648a3f149602d423d873b1006202446188c713d231744418879122e07dc3678531148220e4101860b0642284c11d80d513a90536522806d029a292c3da87b71006202423d88c9147e02d43d088e904aa317411281f70e7a12bc06f882f09fd05365208916818b291452580b5024211ec3d089e90e7603146108377159a0532062c295018a290448f42958ffa1ffc269897701e629042a98899037b10d44d5414d81e61ffa090ca4b08f61e8415783170ffa1ffc02a84d3148a25dc4558a4111320954016896280db27a45078579134a232451f8c9300da0ddc4708a4101522914647847b0eb609545188121023e053452080a9062e304c455414d87c60f841f783f30816295c106888313d221e42988c5d0af229140de87a106ee02d40a6805501be035c26988ab062e0da40798c5712de1ffc4108720829b025c04987fd0f6e03f4413406d8f42283c2bc89a5192a27a404b8093012a291c33989ab100227a43d08a0f0af22e644d288c9147e29345238673154e308464b89ab192a025c049809500da232451f87a10f6e035c64c87fc80db2a342bc87a1141e2e644d288c9192a29140fc89e9148e19cc4d58a3f149a324c5538c2100da01e405488cb012e0a5417a827d03e220ac5818a31029a0c82036c579134a232451f87a11732025c049809513aa) (ReplayFast.packedGroup 6 0x18ec3e687cf07720d1c1428025148e2c1c392835106b2167c3238445182d013602680b080eb292c4f78aa500ea134441081f7126e0e7c0d2807f00f200ac5238a3f082e132439c825b09f61ada0d2c2170682069210bc49f0a8214b443d4075948a292c00989ef056e2934162836d08121e6415787fd00aa2aac520825516760894015802d00c2145c4558075060e0d6424f83e9006a249417e811881631e64157835f0ffa02c40fb80f901de000c031893513ee1ffc00982b7149a0b140fe836d054e2aac3cc85530c761f343e78347050a291c60281f30eee27f450040b180c6004c15b8a4d058a0db43cc82af054e0d7c4fb892b155602c441089370aa6085c0fe877303e629f4523421798861bb451f854100f227520d2c347120e28fa026c0630f320abc1af87fd099e07dc41082af0f321ff400284d3148202f406b80df01ba004c15b8a4d058a0db4522840900aa0a9c5558799073e154c31d83ef07e61f343e78347050a291c3928a230c8e1714456825b160e146c026804b06a20d640e181f514ae01dc10b40638f320abc1af8a450ffa01543df867b04b6018c06e84d301be290412a8a4b0cfe17143928a4680c7018c523866a80c70abc390835f0f32018c3fe80550f7e24dc33d81ff126a27dc0d282af06be1e643fe80550cf607fc4fb8a4504ba290438581f30941069650181f30e15020e1af8947158607dc57983250dd9018e3cc82af06be1ff449a806301de07dc0cc888280c72aac1b682af0f320a9c390835f0ffa01543df8553126e19ec12d81ff126a284c1538aab0f320abc522836d0e42154c1af87cd068e218c6dc8a4d050a319431d8c4f04c231b41cf83f308121ff402a87bf02ae06ac0418e6900c619ec0ff893513ee0a3400585f11af6359c275852b03e61ddc24d8e390006134407c896d157e29045ef8cdf16c6205c1328107195a32cc1618757198214dc24788f5163e1d945b3829309be260c6b78d83034a2d845908dc11bb631643b782cb13fa2804163831f1b9a12746fb8dd50aa229b416d8a3b1bc237ac21f4a1394962a944b686b7093614ac0f94a0384b614ac35b4a0180661d542d986430c0e0eaa4fec4490886138a390c799055e0d7c3ff46498e4219224fcc35f0ffa133c06b88210aa621ca49ac9350ffd27de49787fe925724ac3ff41e583ca2f6c22c443f9d262b1c4d58df708fa10fa1e1c0ab051a098413c8c630786313a4bfca45035e2f0c0d6459d92fe167240cc2cf0b5d07be04b809312d2130462841e9857e11fc14c41e383d607a40f181ef0f0a206236fc0d30dbd16f615785bc93af23b44e4419d93da06724dac3f70af52696525847b11d1262e52389cf12f5219e1a38866857b015415e841c848f091c5b64763990e21ba0c9c1931bc1016e481805a8ec30d0460a46cf8ec21d8c3d48d868b9b0864161453f8a5a17320f2c807100a079429f86ce8aeb0ad415b857492c7014c1aa811092971e64615493386be2d244b047d794ee202426287d686a713cc1a945c1949633842e082928aeb094c5c987dd0ae924b66368b6291e32d9c57d85c119bd0e261c48e5891df25dc1f048e580f21ac2465c16d031624f226bca3f0b86135a282c37107920fd428248c79982335a41dcd7b0be22daa2e4cabf0b9120e62648598901f144c2d047318e6228143c143bb8b861cd20dec3bb03791f6e1bb89770776250a1dec3770c1e0ef449e47b78fde24fa0a7c71f029d100626884008e6b1c9c233470782121ffa359c9031295101e20386b28de714b443c46b3855e0f82210c727084119163a4852d11e1175603f87128aab132432145298c522392202c74912650c7652386730bd9087e02a897704dd086e302864e8327314c6f14037818e00dc064868a8197234c20240378186290405a8a3f006e1e6410f821b0ae6032c383870d0de6155425889ef055e07fc26481930c0e05143228a470aa6259429485070639064e359860f148a1f6c4f581928a53291c51f89e10e6a1a0c2ea829a863b0d840f9870b0f621ffa065c037055e030c5208573016a00dc18e84b1147e1e644f488790a521edc0ff8a47144a032c26488e10ce629341b081f313fa1b4c3af89bb138216642e985a5038d2006486875e8f6f031c3df44678a1a27821cfc97707d10e6e41389690c0a26e2180c8970dd909fe0938909169a1a7210bca4d088a0c0417541938cfe289a01bc21f006e20ec5224037948e087c4b780c3148229bc47080b5147e132439684ff12ee315c2b98a4510a622340c980b5147e09fc52680c314822004470883908ce02d451f821f11ae233c10d80c3148225bc3398a4510a612c447084c90e5a13fc4bb8c5707c6085c2b9880f0f6e181c1cd8037073e190c2cc858f028e26ec20e85491669203e05a8a3f018629044778001094e209a233c0b5147e030c52088010e5a15cc5c8419388ce124c4078507094a122c0c981f2911b18b40814839858e129c41ac36102992006522821f10a61c3462b896f016a28fc52381030186290440088e1043613fc4bb8af10e5a132432286070ae61edc0618a41016a28fc477800103e6107428384fb1089203e4708a3f09921cb441a846717c2141c24d81f29003087c41d8a448f6f1acc30789e9094e2f3a38dc4c90c8914d605c8c9d0e2e086429a8bab148e1c6c366466f8cde))) (q (q (ReplayFast.packedGroup 6 0x125415f8b51178217ea0b9c1f31809051e0518a3f0ac215745f381f306c23012097c0a3147e15843cc8bad026200241538801105a0dc44d1898f08e615741b08ad913d230e4264812f0c0e0e540a3871b0bda052c326839f0b121c1c3d881730a8e03e43fd412f8282291202dc79915b607cc2fe400993d20024523805a801300243398a468013028c51f87990aba15841b0846303e60cdc098880113d226dc1c982c708860ad415b8ad90aae15cc004812f04a6298452387431376270422c8a4503d60faa097c9e90262028c51f85610f32157423181f310020d844c689b707260b1c2218371181a291c2d889c113760dc40518a3f054e1e64098855714822b644f483f707f20f6c38d84c90d2e1a4c2ff859f0c8e0edc09780a3147e0a9c3cc855d0ac20d844f4860f03f610640e784db0d8225d4255412f981e13e4097856d03ed16c61d883b716a611cc1cf813c8b5b13242cf41eb8f3207ac2758c850ffa14c4629805505ea0c1c53a400992ea1d2c004457992e62554173456d885a276227cc8cf027a25d41f544ab8e861e12231c0a3147e15842ae8a4706c230121f5c45914b225cc3ff4393814628fc2b0855d149a0d844f48a21148d04a646f8a4d0f0e04a43fb826581de2caa09bc82d126104c623980a3147e0abc58a8433055e2fa452240db94821ebc074857f00a6103406d40e994821ffc3fe8977073e015406dc2650231028e23983710262154c4ba89730ada03a44f48c8510f204dc3aa80a317ce1cbc13981f3104e0e4c06d8646814704c44b98975190a1d5407489e910f204dc4a088df149a110c1a082c70146036c26381f306c220044c68a2905da07dc44a8a4700fe19cc2ff81830e261b5c14d40a3949a0b1c1a08443026232143aa80e912ee11cc1f589e910f204dc4a0853111be028c1b88a450aa615b42b9846308e612bc24584a509561c0431786f511de1b0427c87bf03a211540d2446386be1f343e788af10ce0a143fe8a29006601542d8823b05f60c0c1cf811904ca2902098c0e908e627a45228acd0262061e43c818702790a263c9813c830f04dc4a041318c16034c06789e901d215e41fc856d030e1bd437381310bfe291a098ca65128a264c4868130830f034c05080a3148a27a4239837101d215e42d68a4107f215b414481870caa062c4a2893b134e1024360815910350a2630487010dd60a2406980a108e62b342318a4711420efc02a87f485130a242568993030a30da304c4730c12102429787bf02ae291c40d872511f9182625681850c961c9452345ad8ad2250443c8625055e2fa22bcc47306e227a42bc8a4510f204dc1f182af0fea04f414980dd08320d842d645a3864228c22bcc47306e21e641f1456d93d221e409b80e9128215b21a1c343054e0cba2b6c879026e0dc416983f708e615b43fa813d01ba29141b08293128605d4144456d86e22102169c9770a7503a648781ff014627a42b980e905a631fc5268a21148d14de20e83e301de0fe424943a186e223ba169ca4503fe028c3df837108e627a462e8883117622bc1698c8b059904f6250813c85a7243c1b884730c1223bc2978288859b0d7c1f183f90a6e1f340cc83a081d307fc05187bf13d215cc50787090dde31fc5268a0b140a243c343837108e60f8c1fb83f90bea2bb444140a3814607f44a080a303fa03b41b08a471809028e2bc856d1482037416684730b460a9c2bc856d1482028c5268a47138e144423982cd05a621c41b880dd01b61f4c0518a4d0af22914523867306e2037406d80e90e6e14ec41747d386be1fec2a988628b470b4c2d1810106e225dc1f04737948e1c942ff86a1030e19322bcc1fd06c2028c526833703e6291c602434f854e0d3a166c1fd0af20d840518a4d141e27a45108a46814711cc2b980a30f321e5454940a3814607f42bc8361156611240068013059a321442c8a47180a07f450a828518e5028e0068013059a11cc0fe89e90ae62e5c39b8a41059e21cc29885250146109c52388e3148e19fc06e841d038e1ff44ba880506be17bc11c86e70e860a6c3e948e386c2205c602487393d221e240bc1fd06c207cc19b875f18e51f4e2ff831c8e6f14b427547338e861fe2312c5b10fe9049e09386850c4a06a2390c347115e0cc21a4c35f069224ca35fc3f90992124a26dca3f15b20fe41fb84c90f9a165440484db0d7e1aec37a813b14c51c1e1cf894512720f241d84265849a099449246b787f20f8a351c04909d119e65f381f2817f1ccc003408780ee021c16481cb017d071652281c5148a09744714091956a0244492463b806e15cc24345518c8e181c1fc83a88a770fdc344453787f20fd43e940439b721e940214517947e02cc4ff450f920a207a27dc60b0cf1128638387f4887f28fc264813e863f19943a4880c85fb13ac29d42db92022912161c80916490a4e2048736850f004c00682c5050d085e33589dc834b11cc1be843881af005400984770d4502c64698a76810727a463440758336143a031c96910e501363cc82af054e0d7c555892b06da0134031839f0aa6020a031c35f0ffd013639d806300260adc52682c506da1e64157835f126a1ff402a8aab00ea018c00982b7149a0b141b68799055e0a9c522835f0ffa0154555804d13de02c426980df01ae27e4520882104aa0e7c2a9821f0a36) (ReplayFast.packedGroup 6 0x282c50286070bfe07dc1d48a6901ea178c2f083f90ff61f344b9858f0c6505763c9890d0e161d7c2648a4b148e1c9c04e8be7149a110c33f800906e211cc4c789c113761b8436e87230e9611643d887c10f0a05744b986070c621a0a0aec4c90f821e142c786430c6a1c4c32d815d09351ec63c9890d0f9a154c2994683983a0eaa20dc8c9076d0c2e2648a470ce6061c52682c7063a052c341807f0b1e0bb420d830b08b9027604d809d12820e2a3d4c74b15a5105e12d8749082d1e466138b308ef30dc41fb81b70fc51dde03f84ec8ecf110c2e3475388e6305239bca4b014e23ca39ac47b06e21b7a1c5c77707151cbe46989c28e430a9c5e8471b930a097c3438b6715c623c466f8cbd174e313c282471788e61b9a057c0af12291c565d28b548de317245aa460997421824377c7a91b051af63458b1282c3291c5268513138e131425f81608b13359c2c48ba115f22d72013c9a1004e2a9235cc6bd17fa1ae2113c6070c0a110c11346eb92d21c6a373c7bf0a5d1b7e3df896e8db711ec566421984322c6c63285cc8d9f292c0618255082d1afe5238aa30cc11ade605814b03ee1fbc59e465d898e1972358c72b0d3a2d52355ca4500a60954025469b94822f742eb82e88d0f2d8c4cd81068d032d544cd85168cf3141c2ae85968cef25a446e466f993a058a334c6f11136225c0fb464b92d2181426380f90c91189626488c90f99186665e8ae28c2f1de40f94107820e2c6c6328ba485b714145ac82db189d0e5629b856d0eae0c541ca414788ee051a12fc39304bd18266cf8b208be7367c59145cb9b3e1b6a2d8cd9d1645167e51a8d888b3b260c367458993063622146c28d1955002e146800a815702ac655456d815632b229bc0ab001502e605c87148a2f02e438b4505817232a210cc2190c3109e610c8278820f041c30c43c392d20f0a0b9ca8b02e504de555813681470ddc05144f9802a145a276c00d13ad0a5e14b8a4c89b72ac429744ab89da19da1d0c3a1149504e6467813888d70fd435f40d783ae035a231c963148110ce39a8a3e83f309540fc442d8d022aa2214c0971759078e2f181e2857b25dc15e44258b3a28fa15dc97705750fb633488608793028436f43c38c0a1fbc3c089d312410ede3ca88be875f0a9c2398bbc8743158451142239206312a0e7ccdf18ca0a3465981cf08d61d9c5fb822284a30f0c6708251195a1d9c5b38c9d18690e565b387668447088c5b34393820e09e219bc37d07d90c566598661118d0b3633280990c5a17e45544251801632b43ab4223995a330447a41eb94822f7c4c2825e839f32cc00587590eae198464f8caa830f291c2898a1c82e725dc4f783e082c7185c5ea414784a60e8c5ad8222827320142ee86b4826311ec23e8a60825325dc204841881d30abc58040a386da04bc209400986e215cc4f480a3147e155c2b281310012158409487010aba0d8438489b7089211cc0f9881f149a0b1c18a89411002172c5d680e9028e2b640b18173147e154c09c417385ce27a40518a3f0aba1584098812900121c041b08709136e051c2b9856503e611cc40f8a4d058e0c544a088010b96155c2248bad01d22b640b181731252061a09cc4c90f9a20241af842d10fa04ec09c859482e711cc224836113121c1c1fc84c90f9a20240d8416388e611240b1817505ce0b4c2a984c90915058e4c4870707f20fdc26484a4828f028c51f85610aba04a40f98361028e11cc004870113d2028c51f855d0ac20d843848129136e11240f986f50262159456c85570ae60b1c18a8be7128220045d680e9147e058c52287a107f2132430587cd06be20242b64163948a11cc51f84090f4214bc29d83f909921f3440481370d8214541284147903e2932074ca4111b21c843d782f5006621e4642835106060bfc29880e9148904a6316800986e204a4004847307ee0f8a094c173001211cc0518a3f15b215842ae89e90ae604a4219842501e6073c26481468253028c51f855d0ac20d840b986870bea058c526800908e604c456c89e90ae62314642878706e20b041d0853710aa04a20e7c68708e60d842f984f508322514303850507920ebc1d58429050a1afa0b9c163149a028c51f855d0ac20d8440f81f282c7002423980a3147e15742b0856515b215cc1638315065a0d1c0b18a4706c230120b1c2fd128232141b8816307ee0f8a0b1c4c907c60b341fc84ae828f1adc230412f82ea0b9a004c0a3147e15742b082b700b60024523405b858e0b4452681ff0cf100260518a3f0aba15842b285570012268c02d83710e1e337c37d82a71ace1e642398e6902620d845ef8df7178e27a40a38163014628fc41685730aba15842ab8a410012268c02d837108e6263c15a82b715b2110c498812f056a0adc0ff81f101161ac403f866e825f07cc40085ad025e07c4045848d0d62309c50d807f0a321aac34f4163949a028c51f85610aba2f9c0f985130012268c4c78ad902e6058c34d4173814628fc2b0855d17ce07cc1b08398828f32cc11c884b009a051c0b98d7b0be2086413c80ab001619843ac848f0eca36e426f8e491c7237344c681a903ee000c5fb8cad1982335c5b389831b0e36745908dd90ede0d3409e82d318ca313c55f871917d635c43a98af91b861dc40218c5905f2137451d8e3d1ca2244472687910c3e)) (q (ReplayFast.packedGroup 6 0x96c26480e513d20f9440887db036103962ff864f0376062c0b6851b071a25dc256409184b601542648091149a039437a883f061616ac52080a90246139c298839081cb024452688d30a26132439389c70b521dd407284c701f2176c55c85f913c503962ff817f0c99024604880e50df615742b08834831f2d842f940e58122039437b80df0cb50396393809113d2063c072853d14ba0b3421180f501f2133c55c836103e626bc21486970f8230ea211c74b0e862b3429e857912d627a426481db119e108a2d0c83102790c8e07c8ab90bf2133c0fe836103e6138c4fe880118e60c8a27ec74d0e8a16dc440849109fa07da09dc7ff111e1ed42868c3b02be04ec440457987f227a41538831027914f61fc89e90f321fac3d383e306ee0db44a181b10f2603d42d08c3b0bf214f2072c9e90e4e132412d80550bfe193432a818b02da06bc1de80e4831f27a43938acd099222344078647095e063c2bc874b14ba25042f181db0c4b1c9c50289c10f05178e46788050f990eae4f483aa8a7323641a085388af31c9c2648647031e26e4303809113d2178c02a83f5054e2044141833d06ee0dd41b6862513560b1427189fd03be1f944dd8697074e165c2bc87848c4b27a44488a8714820eae2db887886af1c9c02a809f000604241ab87b1165a18943e682850c0e181446c82ef00660eac1d48a8700e20f6c61e453d8a0e2502048c09106e22b3404d88730e4e14f431c882713d2154c06d85070e26239c09e453d8e4e13244398091159a14f2211cc3f190a237c21187d08a7b0dc40ec89e90aa604f2113c7b50ffd07661b885ff0c9a062c0b680e593d2154c06d893a81232b3444680910136278a048cacd0122026c4138a5c812321cc2648727101e26e4257822701220c94596830b112d02462648873111a2b3439385e3013614f452084af1532110c4dc82270c0e191c40782c701ca077c5028999133e1f2c4488a87056a0dc40c784c904b6015446780910d2219ec318868303b219a40fb4091950e096c02a8b0706b20d4461f87cf050a0ea417783db0122070c1c647cb896604f2072c44311220b1c264825b0e4e219c36e832d056a0adc129822d01ca235c46789e9031e1d2c0ed40e58f9614e414280e505d9226e2ff848b094a190c32a851b071a25dc49d489782762202334c49113b114f62538a8c83b70fac4dd86cb0cd214f40ed8c6b03ed22462b2887090e70b1c264879910e622341fc8c5e90e71e543c987990e4e25044f18507094e290454388d90682165a438ca0f083502ce0598b9690cf15cc01b86dc89fb224427e4861830206ba3eec7dd0565098e228835904c51ebe17f87d8864703e407787af06451b3655186cc90b3176c194485596b22ea241cc9c709a22b7419288808eab35bc3aa427f96b209fc282481f89a62d02407c0f901de191a3f1cb5916f9168639380f501de168426147dd8ca6064a3e9c8df17111dde2688a41174e1ddc191c0f506451ec607c80ef0c851ebe34b864c8eab167c30445a18a0e1682391c5ff15711c2e44681f28617234c18546eb93d22b3a351c7bf09fd16264cb85888d0714f4318465b829a29741b042959b720a52261c0f9104e130a319c47b102118c649f805512ee25cc5fe89df127912de1be84b68bc7181437545e186e225ba2edc0f501de0c2a2caca5f086516463028c328b1f03d45ec432381de0c8a299c90318f50966473835e81131c9c177825908921a7a00eca410112046c273401b803a006c520832101521a8a1c5c793071514662ed84ef0bc6256a272c37718510bbe17a8a2905de28fc03f88d90e4e165a263c4e51499117e396883888430c5464f8c34877710341f0430b8e4e203a17ec421148d0a2651f8a5f0a1a16520c3c49d10ee1ff44288bba80ef01dc0aec30705de00d408b40db87f22ffa04eca470ce6061a04dc00d122d003e00787dd0281016e1dd8a3e801b026c5228473001a0fdc626400d948a026c20482c100b620043c9890d0e1627ac5f38a4d08860b1c520837108e6000404e800d001e1c5a04ec58f098e002433f8a3f17fe0f84264845f07f204dc17e8599095e145437c86f702ba287a04dc90d13d60dc4239809b056e03cc25a82888137131c51f800108e62914520805b0b1e19fc00482c110021e4c486870b17ce293422182c706e202741fc83f709921cb404d82fd068228a401982ed00fe03941d180db05822f9c4008a4d08860b1c1a082ed00fe13244868793131a16440ae87cd1012279206dc5a11192321419d80db09d50276239809d10021e4c48689eb17ce2934221837107620e7c185813c898f00042398a451482016c2c782c1121a1e4c4c6880117ce293422182c706e20d0451482ed00fe1d542638a4500b620045f38a4d08860dc41638341006628a43c9890d0e1611cc64284eb05f6036a263c4c70cfe18d4404851906bd131e2f084c70f9a154c29945e18cfe18d40fb85198a82276206dc30305fe14c406d42fd8992166426487930a721ebc3fe82fd01ea126a04dc0970136129424585188a7310fc29c458f9496094c44c430b8c16257c4a2405b8582026c52080c3018202a404b805b00021a4404e8be7149a110c1b8830b18722002185ca3f0992292c5238727013a2f9c52684430f2619fc0048371121a11cc3af898d0b32057450f830b184e) (ReplayFast.packedGroup 6 0xfdc3938055081e20c410f81b7056e1efc1de82c511da1fcc043877702761f645a58171000a0a041d381f708922c620c0c4130c1e02bc13783df006e05f40c0813b005e23b2073c3f713d22b341698bbf027902be02a860f035d012e00083f7006a27a4526872700aa039c16a83f713d20154127804b06ea028c2078831043e0adc3df83bd11da021c459895f02761f642248171145d012e01b824f04060b541fb853b05a60f8c201840b11ce0adc4768b130dbe0b1402584d3148213b403f81830e26061406f8987015d039e2e280df06c203141ba80a312ee103c41883e5056e0b14044c7eb0fc22934264863d0966022446c89fd110600cc3d782ee818b14ec169804b86c204bc0944001806a01a44f48a4d159a1c9c02a84c901ce0004526822d01ce13244f4872700aa093c06281cd00962ad40e18ab506ea1c9c12789e9149a087c41883bd056e1efc16281d90361070e209860f04de0f7c1c8404b8e4e00d438e8a0b140a27a402a881103c2093c01b84c912ee103c2a980f3073e1a3c02585390bc6191c15b87bf058a2c1c0e180870c8e2ba42a481f5041a0014047835106b224920f0cacd027900062e286e101be209c3168a0514160d8400084290ebe26344fe89af1376078426489e900aa17fc465864307f225943e081f106ea028c41884eb056e1efc16288170a021664520854f04ba1a4451841f187f227a43838553025d0786047825d03c20dd455a85a1056e0f7c3df82c504de205c1de859901ea06c20f0c035011e09744f48a4d13fa1324408813d00aa25dc2a980f30d1e237c15b81f7058a0d5a0ecc9e9149a0c8a0e6c0df0e1a0d8464440c5849e27a402a889b039a103c2a980c506ee1c340a641cd8bfe27a40b68ab901be1c3441a416d82da2e02073c9e901ce1e4c4a081e106c2209c2fa830a80d300240e68035159a1c9c04d8827090e1c744cf8a4d13d20dc402a824f00d20fdc16a896f05a60dec1b482b705ce07c430780870ef206ba034c24f149a2b34123809b13d20dc439380550992209c12c82b5056e01a40ec889a80d301a4269875b043e04f20f0c7270f2625042fc84c2839b00d44f8823910960d7c1b881cd07ee14ec5df8234839b2b341af82c106e203844f8837101360b340f984cf03ee04f42a98981188503864a08c83111901a652682c7039a0784127803713d201545208a3101c201a42ca835f027a29342d3845306e2110c2a9839f08ae022453582fb05dd096662b80f3113604f2123c7990bc221ca11ac977081a1ffa116c56510e107860e6813a83bf271c4f48c0309c60ddc46841a3828a05020c8c47d08f61b820c6c1a3011d05fe0b5814b03ed05de01d88188277093c01b822c812319cc50787aa806b19cc01a847d012204ec37a80df14ba04b209dc091006a11f423d87270dba15842ae812d86c20532048c473006b024401a86f701be1bd452e883481230244096840906fa14ea096c371006a024437a83f705a604b409d416982d218341b4413b81be026c52e8b85083100d60488035149a144c46983f702ee00d452688d3027505de37589c713d20ddc5db86d515222efc37d81df140a132461d8483032209ca09dca4d0a261c9c4e3800910b104e615783ba825b0abc1354035806a15742b086fb00120d840a640e58bee1282057ca4117fe14ec4bb8acd05aa2efc02a88670dba23b43f98b13045a091c36f82c5046a067c045808709da0d44274807f0ffe295c2ca89e104b204b438981f50c0e0f3c2154017858e110c5154015802e00541518a4281130a141418c42806b024401a84cf00aa27a407a88910e4e0b54566808906ee0dd407284d114820dd4348825b00aa1e643f584130c1e21846178adf059202bc251858e81cb12841fb897710622ff415b87bf07320b140fe81f313fa1d7c02f4089812200d456683f7177e0b4c250405f902e117a01ac4c90122096c02a83f713d203944b580db159a04e404880e512d219044b5896504b601544f483f70992080c01a837706e20dd40518acf12ee07843f087eb10620e3c10f83ab07ca0adc3df81b702ee0ef452082c5017a06344ac817f019a1d0c29885bb0f0a296427383070fa217a414286b5112a022201ac09101ca036c56682d512d2190431f896b00aa27a41fb84c9177e0f8c16988e70516017c1d58a4111ce080c393803511ce0fdc0a2831d08561fc44af89870db900d634882b7058a089c52087270f7e022c0cf8713063a13a4183807f089225f41768035050207d4190812d0849017e3a5860b00be25640f287fe82730c3c1bb830b0af204ec1ef826f17fa0ef420981e10fc21d0c0ed88cf0fa2066c09c413b906204ea187cacd07ee2efc169813a827307dc449813886171fac4a181b082ff290405e87270116067c389831d09d20c1c224897d006a31f2072c09107ee1324448825b0e4e015431280e5159a2ffc0bf842306160ddc02a825b01ca27a43f5894303610c2e2f1853906160dd41fb82d500aa096c26480e513d21a441c882b707be0b141378bfd071a2c1c1de8413036a06ec0dc817d02ee0d641a887e10b220c3c3e78a57050a11141e983a686170c2c520442380aa02440bf8acd0e4e096c26480e50c4a02441fb8bbf0992178c1fb8bbf13d21d0c3a581da87232b342d0430b8e9a1d1427e81e707d505fe04880550e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c65e48a3f130a32cc29a412f825e04c41be84090a7504c639289690c0a1ec4302872513f62af2097ca3f149a0b1c1a086d1073a1e82091c50b024622245bc41238a161b5208cc2af1769039e15b87de81bf02840698c1a81971f0c49940bf81be0b0446980bf0aba00041be84090a7603442648b770e4e039c26480db0195039e4f185f9098627ea058c0b10eea278a05fc0df006a000425b88d30bb6039c33980df138e234c2ed85130e4e02fc19440e78cca27c402d884b0a5e31343cc83f908d1039662789090e29037e06f80350cca27c4425805b000214bc02640df949a02fe00082c708120df41f08443026d005e1b78016800302fc2ae85610002037c339836101c327a456740df801202fa068c7990f2625041f188270bf20fe41fb89b8817f02fc332800111a6176c289803500b627c4192884b03ee1dec062c9c710d902fe3398001017e234c2898c3b0b4a20e205fc001148220fc054851314820974469805513d228c40918c3a817719cc0c84089829205ba042c903010501de5be86be800300d4393800100ee19cc098819101be15741b0808680ef11cc000c0010aba2972034c37b0f7e1782028c12f06d100060008051138a27a448184e280a300040288a4c80b727c411c4051920619cc566805b05821c9c0288919123a246c1238c8d153d016e4a6805186e2026c17382d30735012e12a82c7083e00e415a8232800319cc000402f81a2016a000ce39045a37dc6dc8e49006a39a456680691d2627a400080510002155c034856106c215cc7498acd1af639a41168e4900960b541e28cdf00ee00bc1ba82d507ee028c044402f86ea0fdc4808a4104ba2f7c1c985370be238e46fb8dcd1b72293402a80890826183c057826f10c2319434681b9036a102c1ef802f18da15ac2708319058a2d8c1a88d67065a32742b6833f194e083c5bf40778002012c1e28cdf07ee24042ab8a4104ba2f7c1c9853700d215847498acd0be235ec7348e39045a37dc6e68db91c9201545db853b05a603145df8d67025202bc632868d036e31b42b580e516c615b4330827b193a329a028c94f1096198405d890107ee0f1466f80bf059a0dd42ab8bdf072614dc2b08361148215cc4f485f11af639a471c8dcd1b7229344a089e30b421d7c4fe898d054e0adc1ef87bf035207dc6b382c5000631cc6328051178e31b42b582e916c62d642b6827b16be021403b8032817f0fdc1af853b177e08d205dc66113d2212c4a78cb30aae2f7c1c9856106c23a4c2f88d7b0e4e313c2648087059a04b4083894113c61c3c5028a0b0ada10a44d7898d19be0c540fb839516ce03d407c8abf101e1d94632864d12ca1f1426f8ba50d26359c5ac80bf193a2ea40c98b551ade1cac2c4405f9cb20e245af83870065012e000855714820974034856106c215cc4f48acd0e4e015426480870096017c1b98375156a0224209860f04de0f7c2d089410599017e39389e90ac20d84264804b01c220442ab8a4104ba1584566805f099227a4393855301e6087c40782b5056e1d6c46f849a80bf017c4474089948209744f48a4d00aa25dc10f8831056e1efc162875b0116067c3af830713fa220c17a803305fe0462043c7091911017e4f488de8097232c59c400193d200d45268acd0e4e00044a7884b00be0fdc02585c501be0d84043837501ce1c9c01a8a4d0002253c4f4884b00be012c2e286e1140a282c043837501be0d841fb897712e620c41f282b7058a1fac4bb803500aa1324044863d0356178c30780ba81cf104c3068b8512821d7c4fe898d0b4207dc15b87bf01ea131416288170b3102ee45486c0810f0fdc1af853b177e08d2025c05f006a00044a78acd13d2212c1af80e7027600d40348001129e27a4425805f01ce0b541fb872700aa25dc4ba89730fd620c40c083e5039a012c502871c809729341ba82b7058a1efc01b894f13d2212c1af84c902fa021c12a80bb04de00ac016860f009609b436088a111561b14454830703c6314c24f418192ee0e3c0d582550c1e23da09dc4130c1a25043ff40e787ee0d7c29d8bbf0469017e03489e9006a0004425894f149a2b3439382cd1282039c1bb8375156a017c1668941006a253c4f4884b06be073404382550ffe1c9c01a871d14162ad41ba84c9129e27a4425835f149a25cc418821f054e0adc3df860f00960b140ec88a080bf171406f88270ebe27f44c681f70b4203d415b87bf058a017a073c0011966198462782610a6e1d6401a8a4d159a01a4166894113d2212c4a78e930be235ec7348e39045a37dc6e68db91c921c9c4088d6701ce0b344a08035129e27a4425835f0e4e073438e8a0514161ffc1668941099227a4425894f0e4e25dc4b985530bc6203c323849b03b622a41798365181d039e66f85c5091e037c4138c650eca0d844c6891718da137c0fb8bdf00062afc3438ba50ada2d6418a8ba916ce35bc3aa8d831bb22d843b78dc1052a0d3462c8dd51cb2396c53683d714aa26a2043ca41122d012e30783bd0d82255c0cd86c50f0a1f42000c03513d22b34393805500020fdc16a804b01ce0ddc04385c502761c9c01a8a4d00020b5402580e7010e17141ba837707ee27a402a8977081e20c41f282b7058a022209dc4130c1e2e143c9818d04ba16841ef826e810f27a45268055049e06041ba824f006e) (q (ReplayFast.packedGroup 6 0x15cc1254095812a301c23e8665012a254402181dd06e204ba0eec09508fa19944a880430f32077413b87fc83bb143c332895100861bdc37d85fd07da07cc648412f91de107204ac083012a11f4526834101d204bc09280a90cca0b1c5cd8a8902021ff40ee827708fa04941a082c701522a243fe85ef100a1994374874303ca083213bc9f100b613da106c6050bd907964e689cf07d504be097808283a327c402d884b009904be04a847d149a0d0407480a913e219941638b9b1526010c54481010ffa077449b85ef0d761b0429286e9009a180c2f78665131617b44e681e481970abc204866501960df420340cb93da27141f08377135d02fe59b85930195025623e8a79141a281c45c8043012a09ac1578c47180e293204aca79008627c433282c3025e1ff420e81c7100a0a3c05f81d106ee24f4305828b0a4a1ccc04a41d194f2010c417853a825f1c9430281ef025d02fe3fe81c703a220bc1be82630a4e313418b83f107f627c433287fd083a09dc49b81e50d821aec106825b0a620aa2021c0bf00850b0e48b8a40854720ec6e04295806616ca147c94912520792145c795185509ee520898517be327430d4273903606bc4bb8c4084db14ac43c41d193e219943a4852d063e19142f587f8834707440d1426b948215c411f4269800220ba12cc4d10ba214fa12bccb30cc21862123cc710bba14620b4ca3f098a05a2122c517171d032e17e80ca84670fbc20183e8845b11ec3e48c8112dd089e2558d6e84370fcc223834b090908465718660841f0a041e583b083e318bc25e41eb875a07d20f1c3f507f207320f0c24511b504960008118815f184409280ae83b3359c6bd85f117450736461881483871bc439541b99ade20ea0dac74b08b106ae1fa8292833f282c3d4410985d21a04084419b88e62b32025c909157e012a017ca3f0aae033c01741938b621bbc2f9418d97ea17945f940b191a602c4085418786be1fea0c2c7250142034c60441819af617c414740f79af62ecc07b41758ff6250c49c81750f75005e23b801682d31794212414f8e3e2fc20a5c997161213620a4c673029d048666583c91991046602180839206020a07bc5f1174103be204836d0a75039e4f58532815f274c39286050d4a052c0a4404380862b82025cab70d39010e51f8a41012202a402180af105a2a4c52689d30cda012c02180af105a1782025c7250c0a1a944b4814b03de1ec40a44043948202bc51f80910086103460f82af08620f82021c181023216347248a3f015e290404880ef0be22f2413c8bdf03d61a1c2b683150a6e1d5c47882e31ace16746bd8aff17ae02a46fb8661196639a4336890100860464057850f13e210d400483ed0096133c0f983f702d217f2025c90301cd010e5268db900960d0454a8ba119be37343cc857518ca376464e8d6f185a1dbc5aa8d830e5604844cb8dc10ee2010c62c82f909ba10d418482e50f163944730861f092a0afc5a885fb1cba393471f82f705a603da0c0c7250c0a019c0f7800c823328fc057811908120df429d41198e4a18144b481ef0f62046452682c706821c9433689c5084e1b444bd82f10a82127208cc1191206019c30b40ef81520ebc59382a7008a293458780ee82ff359c5bd861d0be5035e0ea821104aa035c38b412f80ce27c443c852b0f3503de25080f6823319b435241098e56265a07bca3f0ec60acc08e86030d8e03c439285d481df181439280ef054e01543f2872109b60d8c4f880f318ae127455d87b1170d03be5708a4081cf27c437e87ef166224f43f0860b04ad02be02a80f7023202bc08480ef180e13443258a3f14821e040bf80e701520dc41fb837b05a62efc1a782c3044e1f42057c0f70a1e06040978a3f01ee04640488c0700aa039c1b883f706f20d144f4843b05a62efc55d860f015e143c26982ab103e20745ca88210a4621e2057ca4104ba02a4057826f067606d425c41818e4a18140f786710d4a181439281ef0ce225a44e98827103a1ada0a4c81d0785048e1b882d2823303dc08c8109180e192c1b883f705a62efc3ff4119947e04bc07b850f0232274c09183710291048e392860500ce07bc09181f28293240c1fe82d30f6d04664f88781058e0d040a480a1021203bc2688a41023205fc5938a870f32061a0a4c78102920dc44f882d312061bf459841498e4a18146038067029207bc006417f8f02230c3ca87d512d105be3928969043503fe33285250d921ae207bc12f01fe05fc51f8a4d058e024407f816f081625dc07b8341025e27a455d8181025e03fc268897713d2240c3e94181948202a412e8a87067602bc1ed81b50a1216040c084b882ff1c944b486050f6225dc4f48abb0c0a1c944e286730d6605fa0c0c44d087105be1c1838507be1d8207fca3f06e229341a082c70da20e7434440f78cca024451f8a4d06820b1c09789f102de290460f8a870f32060407f8977046a2d942508803100e17bc30581f7109614943a5874310f612440ad872901ed03fe52682c7012228fc0b78a4106822a1c15b8afd01fe14ea0c0ca4d058e024451f816f1482307c392860500ce07bc006c00d030103fe51f80a906820e142d784f901fe09a20c0c8a509d505be4f8866509a21d245ba877d02930c7c3f789690c0a27144818920827727c42958878800f1c7c3a186c5000d) (ReplayFast.packedGroup 6 0xd3441d859f0c12127c519878b1b82229c03e8dd514da1a744f38b0d04f6052a0adc11d06be01343fe8e4900022f240c3825703b20b0c1a6815b099e0742042c66513e2033429582390e96033c05084ef0e4a39a409684c10c5e12bc4b583f9010a229c53682ef04fe0a64139861f1cc22c341498e4884370a8c15541d1825a14ac275415b856613bc4538318823b27c4332809f0a4a212c43d87430e96224c0ad81db1382198a003c9f10cca001c10d84ff12ee10244e38a0b140a30c440883e318ae0fdc14f8be703a21c941668aed0cfa047443e852b12810a7e39286650bfe08e40b686f71571086e332800713e2271c6188acd054e2814505879913e21994642821b1116221c11c874307d5086e5f6835f027a21dc475839e83a31c241f68826823b0d7c576886310fa13044524007959a07445028a0b02ae2b3415b8799140a282c5268341023a0dd434582c500f2127c0038c84823b003c5668c4f140a282c4f886651cd237dc08e870d0dee212c166862f0e4a1e646e68a4d068236e44f88665190a12a400680070a5637844138361068a20044fe82ea823b29045668799023a199437f8277129e095439280a9095208d43ff87fd0aa60154407856683a313fc1ad852b081225dc4f886650e4a0b344a08235027a09dc2ff84b502da1bdc4da8ab8836b0b8416e829e82af03bc56682b70f3229341a0815705a60dd434582c500f2127c0038c8482af1e6433287ff0942201413b8743036a076c4ac84fa823b2b345058a050f32055c08e8acd059a1c943cc8a051416290452680a913e2199422182c71736267c004800d190a12a42e28825000e14c4357825b00aa28cc273836907b603ea0abcde11bc6001a08ecdf7148229346e6800f159a0a9c6dc8bdf0726313c083856d062a337c5b381d9114e29b419f8e391af617c46b38cb30cc20aa414e876509be0b0c1a68725056e1e641a080a90cca39a464284a9000e14c41a2849f06220b1408b811d02362d7c177827f057e09cc30f8e61161a39240e8804d01b6055c12d88fd04350d161538e3900fe01f431a8c9d1542012c0268e49061d0cfe4f888de866b09cc15f4331892a1e3c17784971c9103d64f3861f1c7a2442003c665113a22541f58743129e09dc2a087fd0a9603d4003432d9c7a0bb2130ca410152237c24e8119009a0bfc1828b6881bf35ec2f8876481a30984083856d0c4203445e4818681a3144c28180d101be2cb2195ca4100a627b439286990b7621e2194c65d03ed0c7e6b38c35194e2d9c0ec82c305560d346e0878b107609fc6b78299063e01da191c7250a8a15a43a3431f84e6006400f861f10de2922155c2c31baa0d3415583198f1629b413f8b0d0532398417a430f84c202ac14785f11ace35ec66f8c11091e30d43b28b6709be07643b4830b914e0c1e1a68a6d05fb1e2c58682fb84fe0be673082f7857e0bd630f8272810b0acc042872285e7217442f87e684bf097c58d42e585ca1e32178c2e51ca50bbe51d878c85db28ec72942d19bb637c2161cdd90ed90aae6ec8df0855314dc3ac428f8a6e1d5a005c00b0ead09fe749862284fb3a4c3a742739d261d02135c34708fa22b419841db93d6076a131c33d0a7109661ee83df05761382058c0b1147d05de53381768437195c13940878e02021a0b0cac502c1053e332814e833f067c525420d820e09fa06fc72501bd07f61b884e483e31ce42c841ef8e5e2932009c01309f107960c3861483bb11bc10d41b98ac207c20c2c185148d02e60c380b88133026421641a388fa2a220c3c2190a09035e1b6823310a60ad415b821b01521024163844304c6035c2e3833b0896078209bc36d058e110c09b8a9282ef00746204139859201ca092c04b17d5048e3a4855704b10466520811d009228c205fc5ff02da2ae2059ca4109d2045c057c055020102566f08de3056622742a5409184be2d8a042c2b30ca21f72021cd670371003e007847d08e619cc4e289031359003e00783710105003e09c800f045e0b4c092841c801f02bc52087250c0a07bc00789d30556301c40e850f0cee185c1cd8a7d023224a420e400f810a293404a86d10122240c4e283410e4a18140f78969058e110c02182ed050a09f41d28921001e1d4c05987990f7e026c3fa81fd102e24a44138398815f02fc057867312a102be1b88095015e010c09180390152068c07982d102020cac1dd87f4824702bc157804305a61072057c0bf0a1e181439281ef0ce225a405740e78ffa087c3ff40bf949a02fc04140cb8c1e31ba05fc28f06820b1c065824b138a1994392860512d202fc2f681190bde1ff2065c095054e2c9c0bb80cb054e077459340cb824a27c4033820d105e0f8204ac095019611cc07340cb8196301c04a80cb024604be4f68a90824704bc09187990bc1048e5f68043025e07940918b650c16061a0f2c40906fa14ea097c0cb0e4a1814033850f03de07cc56040cb812a29340f282af051e29043a4812f03ca032a097c12501ce09ac097428f855e0d040748c4714f1079652680950cca27c4073804303ca2904135823f063e19142b9894b152907965268341012a039c163804303ca092e3cc8795150d079620e89750c0a1c9433287fd100a17bc13b874303ca17b2106c26d0f3d07762978a78812b02545708a40825f0d041638a93066a))) (q (q (ReplayFast.packedGroup 6 0x37842b582d905ae0bfc1818151124a06bc0238029074d01be5208a4d002619cc4f480a9003621d423e89ab11be36e46bd85f100ba359c5ef8393189e041c2b6828f1322337c247876509be37340038e691bee003c71c8c9d00de35ec2f88d6717be0e4c62781070ada0a3c247876509be290440484ef18ca2e9418f8e49077e24bc057406f80de1e5c0e8406f8726041c2b687ff18ca24bc4918ba500dd01c6547832f17c6337c23e89ab02322d7c64e8c4f08fa290412e8e691c7235ec2f88d6717be0e4c083856d051e123c3b284df06b614c40878055083a31944978ba51c920c7a037ce491cb60c7a02ec725149a0d0400d89e90ce6001c520825d0152003c1fa8283007601e41a18be30c4e11c4236847d06ea04643698689076201741d4840307a207d4303811300e201bc1e7836b05d60ae425c807f01c6081c3894079801e2934520803b00f2006c00989e90ce6001c12e80a902323214526828307ea2f4423e86d301ae28a41d8805d12f101e618982c90d162042039cd7b0be2359c1c980ab051e313c0838c35053a1d9426f8ca70e4a02842ff876318ca1da45d2834d16fa08440ec88a714da0bbc13f82bf04e6187c7308b0d05da392471e80db133a279c32a8dd50aaa37045e48227107500fe71e82e505da244413f82f68037004c00d867313d22a445028a0b159e0ddc39282a715561e644f48673190a010444588870bfe0fac36b86a080370adc3cc89e90ce6001c520825d015229341a0801b06220b1408c88df190a2f8c0aa80e706be1c9410185ff0d8e18d40fa831d00fe112414b401b856e003c0038a41149a327455583411b720a9c009825d17be39a46fb8e39007e0f7c1b6868b00e6022c03c8cdf0036127c02f80871af617c46b3839301560a3c247876509be39246e68901011a378c3b4834d0f1609fc15f82730c3e39845868a6d114e07645b38c3518ca24b2043cc4f149a0adc01f868b000e290404580a911ca021a046c30505fe2e740fa403f811a2f7c1c982b5056e003c0038a41193a02ac1478aab1b9a36e415385f11ace1e640098d7b04ba26140548e691bee38e448080ef0fe60b4c29d8e4919be05dc3ff84a104d2123c4058bc90eca00fc04884df16be1d8c61a876916ce0d34049c1d90f16229c13f8a6d161a0be2046cc4f0e4a001c5208a4d068227a4339825d015204642548c850a621ab404388e50f7e050c0a08607063a1c4c224807f052e25c424f4087802627a455580071482293446f825d0152046439282b5056e003c64e8dcd068236e415387990ce639a46fb8e3903da23b4073880906be17dc3b18909068a0c3c24f82611c91010609e8849128e0e7a009c2c108e60dc452080a90e4a026c00482cd00261e641668009013627c402083ed03e6209c07e818510ed0106003882d0f320b34004872513e211cc1b88a4104ba02a452682cf026e1c0c0068c7f03f6024c3178c911626087c4a080bf0279004e54983e3149a0fe41fb83ed128202340f94007800e11ec23e84730082001c239847d08f629040098355015219940e8862f065501063888ad5064624340434013800e11cc23e847b1cd237dc0078e390026359c02040d786ee0dd434589ad00f2160a03ec55d14b901060978db91af6073c2f8876509be31943928dcd17be0e4c520898519be19940e8862f0f2e288c1d08699029e03745e4874b038e1ff420e8c2d100a097c14d856d05b626b418a8ba9124624bc5b38d6f01ee396c724821a8027001c23d847d08e604bc52682830e4a19940e884c10c5e288c34c814f01ba1d2c07681c70ffa202c40288090f7a1ee4020829b0d5212bc0ed4007800e14b42754007800e004c566812f06e20b0403e83e307f20fdc39285d90136002416683ed12820d84046c827137e02164a389f10f0d01f63cc8007002604bc1608acd0cca1c9424089c70bb2026c00483ed10660d8441387430e9603f40c28675064a0d7c45b81f715e6233458e4013800e290405489f10cca29341a080e9010a01f40778725056a2904526834101d2001c4f88665002617fc11c80cd0e9614ac04682cd14821994004827514460032046c12d098218bc0ab896b1382193c4d6816d06ee0b4a009c07d01de1c9415b8799148229341a080e9000e27c4332811d06be1ffc11a87fd05a600041bb868b00262a9c6108c7315fa0a0407d4085952a0d6c4d5852b06ee243c4da83611282315c07984c10c5e2fe433287ff0942201413b835f0e861d2c08e872903b501f65208a4d068203a415385f11ace35ec6e68db9000e32cc3308bdf07260aa44f886651bee003c71c8c4f020e15b418a829d0eca137c03e8909019a31942958ba516b2095c0ec82c3069a0214363860b0bfe0b343928a41068203a4332809b001200344138a230982193406b818b13120c7203ec00700fa0ddc1b8814c80fb313c6dc8a41149a0d040748d7b054e17c46b38cb30cc22f7c1c982a9020e15b418a829d0eca137c39287991b9a001c4c28e691bee003c71c815b001e001c5208a4d068203a41198db91af60a9c2f88d67196619845ef83930552041c2b68315053a1d9426f82cd056e0ad43cc8dcd015219947348df71c72002422182c71736003419d8359144632442678c6503ba035c12983a30ece000415981311c9207841188bc90ed235bc04683cd0e36) (ReplayFast.packedGroup 6 0x1d43cc8797030a25020c3c66b13d62b444a7418589fe1834094407586be10043fe87ff03ee134c2a981f300ea310a0bbc15f009905d620087fd0fde134c5b9415f947e173c51f850d101a096c20b8b3f0451056e526851303dd055e17482da82a7154c3fd40c58ef603120a8c473159a29120a7ca3f0a0e1192036c7a500d905165c682d08283373416140ff929a2cba07dc2d507ee17841b482b701fd03c66ea82d117620512072c559083503463cc8852811b313c5e38a3f01ca0342038ce391b9a0b0c1a68d671ade392423e81410086370408c81431baa396472d813305a22ee44af808c80bb36e46e0807100ba283c6fb404b97be29047248e39178e28fc0258aa1095603c418340719b7237044488df700e1022e021808a8047267c4cc8174804338e4011802110de03ea0a5c7490eb9052623e8750828b2c347308a1711f1050e6e68e491baa0b44003414188fa0abc565413785423182098c0ab051d03c606b88a681db38e46e682c3069a370c6ea80ed05a236e4536877101e104be003813301e9047e0af89d8800f38e45368b0d069a0c1c00380cf154104762a88ab881d322f42b180e88233064c087411386aa1a44270410f85860c1c0578529114d03fe307830c81fb2ebc17440fb96be0c2a037cbc70d3628fa02ec05d08fa01ba045cdc1114e375404540f7858638e46ea82d101ea0c1c6f08de30266228a07aca6d1c721dac4f382cb016d03c650b80b681db38e46e686290ed2229c6ea834d14da279c01f40e98abe1222071c68502c503763c089691801035e342818d0ec503460d48516817f28fc4ad8247119e1b9205bce391c7a0bc4488861f04e60cc40f440b3854e2e2a057cdcd058637541688306815329b418482e516de09fc73082f503d1024e4f689b0812327b4567408d961a001a045ca3d000d022613981e8810f215402140478cc2070a003c78f008e09fc72c8e5b057e0f5c0038272810b27b413640799baa2ca45dc82cb05f901ce26681cc8083054c0df81ac803b007410c40138026245a01bc56f09a607e2009c013000a29045258255014e0d7423a8899081a075c1b886d88027001452584750025006e4cb87a4802700145258a41014e0954009835d113208ac33681d70e7a014c4f8807306e2006c3ca80408037004c3148dcd17be0014520857d189e041c52580a71132170467083930ada095464e8c3516ce35ec5d9835d03ae08ac39e866d00a601cc0218037114e0dc412880df00361da411b883d1bee31fc3df8a6d1b6e03cc1848dc11baa279c734852f07c20f8c724840b010a2dbc3cb87930f1e01e471c8e3d086e2444726833b16220f3472e40798c220e5c5b2407393e20ebc01d82a50b5e03cc3ca813c80a71b1c5a140378be216c200dc5f117ad004e0028a4114960954053835d08ea22640eb8435055a026c0028a4b148209540538475113210d4526835d03ae31fc09d802503e6183409487bf07c1003e14b8320801b36e452689e7142e37846f181330ee20bfc3588996800f15ac07a4005801a00143398007141e27a400d8012801b001c0028673004a003c0a4862d001a006c614400f800e00142b88a0f076e23041098795096219cc1f581e70036132a006c09b001d001600680050ce6001c50787250fd22904029835518260442002c00713d229040068053081a01cc01b8255016e03fc3558087000a11ec520805304aa126433981fd0e4a21042bf83f900f101ce0038a0f0ce627a4520800d00a61034516807310560d5408885310d7202242398acc811320d45f28695149d001652080050b45021e52086f906aa10542988ac880f323f41944073941e15dc0048834801b001c0068a0f004a0742038cdcd055501be3b58b2905960c6202ec76b16520c1a01cc2c30ee20b2c5d882fc801b001c01282cd001900a65a2813c803b266c496401b921e2434470800e8027066c4d54007800e245a007c8ff09d5001e007800714820974231853106b5003e02e8db71af6004c01481df0be2359c5ef8393003619cc4f48acf152211f44da8c4f020e15b4147800f06ee271c520898507c60fe428880d1053a1d9426f8725000e09740548119140a282c3148e691bee38e46e68c850ed200e41a683e10e1a102415e8cdf1c9200745b38b5f0125017600d80130ce627a40148acf152211f44da872506ee0f8c0ef83f9140a282c642885b10a2215c01c84930c6e3112023c78f05f500e657685ff08222ae2014ca4d0682006c00989e90ce629040548007001e00a41fb8039047a011c16482c50d160ffc0ff8145036a0f8c116853b085611f4189840307a226ac08b80f1121a14c44f188450a85011e5268029148202a400d887508fa11c41a08333001e08f41fb80ef002627a4339800709521b4c4d5853106ee0b4c29d81010166100c000820f064208241e881b302a20222014ca41149a37341a08db90036004c4f48673000e09740548df7001e0174038805d1ace17c45ef8393189e041c2b6828f148229346e68db90036004c4f48d7b000e09744c280a91cd237dc007835906a201bc189835b0232237c642853109fe25dc20482bb057a02cc7248001003a047c5e4804b030e188414e876509be32741c98c4f020e15b40c3862116be38e405c807304220764161834d0f1609fc15f82730c3e39845868a6d114e)) (q (ReplayFast.packedGroup 6 0x2320c5ca47021629144f68c65178e313c2e68279003a19cc51f820d16b22f7c55f802f11c21d24296818a823f291c0858a3f002e064408f819718ca2f1c13c8a45003a15b464e8c34832f2d9c0cd8cde823f019c523810b002e20fc6dc815f0be235ec0c881970eca137c1668a45147e29744a0819b034a27b40bd8bdf19be37dc71c81d902820d340918e69092e31946e6803f023e10ca0d2c7270c5e209401a8486807f2f1c62785cd147e08344a08db906c207cc4c6877f193a01dc0218dc1028a3754536813f007d05ee017817b00ea01320cdca4514ba0b344a08a0b081213243938aa50e1a036c4d080551052191c2f1865f0cb20d8414d8bcc832f31945e38279148a00742b6828f05c6327461a4191802e291c0858a3f032215742b0812c8323042c00b8a47148a0db451f867314ba032404b812c817f28fc26487271cb2396c12380bf12be2574219835f04ce07da091c10b148e28fc520802f148a02ee3938a410aae1d2405d867313da08fc29684a70246000426980ef03171c9c26480db111a07cc24d86c709161b0a0bdc40909fd05de31684ff12821024000882e82cf0aec27f415f948a057c23e8acc82bf005c0858a47147e059c0af82af06aa29340a38673074205bc2ae812c82df19cc1d08a5d0259059e51f810b148e290452285570e4e19cc3a481911599057e6038a44828f11ec06184e0823326f44b38730821f373441d811881ff28fc52e89ed120603fc5b282e70c1a13cc4a084330bcd031e1bf885280cf29140858a3f018e019c1c589e3148e032e00080f0818f043c0a38a450812031c51f84c90216005c1c5867f148e18144ed815b0aba158438488b5019605ba0adc6050cfe0e2c522872d09922974413816f090e06ec01a881b02a320a45574147947e0494085413f9b722f1c51f89e700da37846f1813301ae265c11d869d02c5043e52089ed0a5a21e2063ca3f021629141c580c7021e01ec523800101e1043e0858125147d031e0858a45021e0e2c0618255150a28fc20480c700f605f452386130a3606b428380550c1e13d408140c7947e0494085407d80fa031a092ca470c26141c063410f93da213a01ccdd51772312401c410b821e042c522410f93da1bcc52040e397be290400c80e2815329b418480a90b1a02da085ca4b08f61b3a07dca4b08f60ddc29d89b506c225dc3cc819680a32bfc5d08141021e0c1c5b088a71b0604cc0928d6e804f19ac3eb89c50e7a309c63a834912c212fc48987ad0a0e2a7a011c9c50445005e0138a3f148e0544393801708f229141b88acd01f600044cf89990012232c01183f705a60142011c4c90bfe190c6418553004503ee51f8a47002e11e40138151159a03ec22a8703149a002441f40fb8cca27c4066805b0a561bec01a809b02bd01d633286c70c161012032c847027d018651f8727094e01643fe81030f4e2232013ca47147e054408580fb0136056c00b847906e2291c51f81510e4e042c02b870308a20b1c0138a5d01f6026c522806500c200d40784061948a03bc41384c90812266457883710e4e11e42e2863b10a6034406d826b109e0a4c15a82b7111a0d44492814702060154030406582a2291c00b810b147e2914264847906e21c9c02b870300ea10fc1af806482b7291400080f080cb0344032410b8012054207dc01701f6291202bca3f149a015c28988d3021503ee23c8acc80eb291451f8a47002e11e40a88a0b133228140ad82c7133e0dc40b3809b01f603bc03a839a81f70004004823f14ba031c29d82d301f60aec17380bd04d60d4a0b9c37701e505c6017884282cf0abc23c840d09fd05863cc87971282320c0798461083105460a8801708f22cec522413f827e20dc0fb41519482245a062c513064a0312037c903138a19ac4f58790802f28fc0a88017148e29140b08a47002e19cc51f8a4500ea01bc0a8809b08e60df406489e301b622320b0c0010012026c078415f904e040c48785f48207209c41481f281e3297416680e5904e07cc4a08a96819320cc068803501b6324438540c787160e6a03ac55d14b901be5238017148a05440378a3f00020dc4169841c80df03bc52240658fce1f3414283f915ee0ecc3444057949a234c2634027887a112c0d24017949611dc67081510be235ec5238d67178e09e451f8a4518ca00742b6828f091e1d9403a80270142033c59d89cb10fe29045ee806f0e7a156c06385d705b618845b38aff17ae13bc00b8e4900ca0b1c2d389f31b9a03946fb8e6900d2313c264862b121236e45ab86bf03b2010c0a08dc1028a29b4184878b02aa38e407887710cde265a013c075148a292c23b8151148e28fc59d89cb10fe290439e855b0192031c0af85af004e016425380570f321e5c4a08c830bc203cc20c81670205055606780a113a225a42454065947e293428988d302c2165a00bca4b08ee28fc00b8a4d0a26234c409873d02c2113a02cca3f10060d7c2e1846680af093c07387ff02aa05ca013c2c70192031c2d78a45049e11dc204899d154a009c498806500ae110402c8243048205ec0b88337070227ba0afca4b049e28fc526851311a6271c18d85c313ea204a03aca45149611dc5238b3b1482061c5238a45149611dc59d8a3f1482054433584a701360dc403a8a4b08ee2cec5208a470cd605dc297407582be) (ReplayFast.packedGroup 6 0x104a047c7fd01ce16fc60c406f80ce27b452380170cda28fc04f850d0a4a1b2433386bb0c1e018c2fb80af1bee232452d879500a200942cd85970f66039a031ca45036e286201bc2010a1a07aa013ca4b017a030c7348a47138a36e403385f11af633846b38cb3178e09e433082a9091e1d9426f89ed002e19b451f8a4518ca0954480873f003a089464e8c75184e15b42108ca716ce2ea40ec8043028237040a28027148a31d44e28a4b04aa030c39f8c2706be0e2c52684a7006e018c5228255009a051c293810d0379018e0ba879912821e5c0c2402797be009c6fb806301de2912031ce49015201b44cb83f70e562d54174818d0992018c047806e804f27144648795004e26ba085c66d081213fc613804c817b290448b408f8f3220c2045c52d13da291c51f88c90f2a156426b8059110a06643e84037938a292c52289ed094e23243ca89af06c2009c4da8037064e0892033c06708e62b345224079920629c2033c067147e291c52580170cda01e423e816f074215740964079959a2912033c6db148901462b188bd1069012e4f68a410aae1d2451388d5047e023c3078055043e09bc20486b28043373401040399b9a00e2010c76900f1005e51f810b1122057c2f88d7b002e042c0338a470ce637dc6b38bc704f228fc5228c65003a15b4147804b120200842ab855d0ac201ec5ef8cdf091e1d9402886fb13d20d845678db909be04cc0af85f11af62f1c13c8a4518ca00742b6828f1ace012c085802100f6337c247876500ce291c00b8a3f0aba158402880ef06c219cc4f48acf1b72137c526800108fa155c5ef855b1202048c6fb808b0592272464e807f194e30d45b38aff03b202f403b82e917ea2fcc0c684c9059a29442c285df025504ce210884b00b62d9c57f81d900e22ea45ac82e917ea063426482cd0b0a04aa038c0ef1b7239a4038412b93c625042a340bd9b7203bc734807080a3042c0108a3f0ac215745238017025900860338a470216057c71c8df700a204cc23e8a0b140a39a401080bd0216291c522805102be00840998a3f000219cc37f8277011902f666f8017021629144f4883f1b722f1c13c8c65003a15b42108b6703b217c46bd8d67051e0a743b284df147e000472480f1017e1e4c486898d015e138c0ca8dc113762f7c021811f02ae2ea2046c0f10f261ff2010c017021604cc734847d00ce291c5228051107e36e4526815f147e0004724804b178e09e4632801d0ada0a3c09185f11af637dc6b3825d011602f4164848d193a30d4095829d04b21d945ce860109be07d4010810b00ce291c522805113d220fc526815f0246012c51f8001026611f404582c9017a123412e87270ce6272403f8a850119008666f8b6703b205046e680208267291c0858a45147e005c0288001018104ae1fb82d3177e1fd2060ca5d025a025c078408b85aa022c06086bd0d21022e04583f716262f2a046c9e1148a09741fb8a3f099205f40c4859711b209ac0d182bb0ffa25fc29d8b9d0c0204ac40183bd162e112463e408b86ea09643514051948a03bc025ca470216005c3398a3f009611f423d83a1032e1574096404b98ca2f1c62785cd147e09e4522801d0ada0a3c0338a470216048c0af85f11af6005c71c8df71ace02341668e690096155c2ae856113c62f7c4a0812d06c22f9c2148773041a282c502870f179a36e43108cdf13760a745b3811f0eca137c5f38db903b205041a68e4913da313c2f88d7b1ace2f1c6e680511cb2396c1ea8b5307ae17242b58beb0115012e00b810b02be023452382cd148a28fc00089ed18ca2f1c62785cd04f200742b6828f0be235ec3938d6714ba20fc07889411b72025c214890d0ee604b45e68a0b140a26ec06b8621053a1d9426f811f031606545ef81e50422291c41f8db902be07640af8067148e20fc6dc808d1c92042c51f8a450002005c52e80f1012e04b45058a05017e39a46fb8e39015e37040218141060e313c6328e691b9a247c4538de11bc604cc44f8c9d0095065e33983a114ba04b20caca3f0e4e01d40c8c0590ff9062e51f8c7718f226543bf865f0f0a10fa08fcbaf035225cc25a40d7978e28fc1068b5917be00bc3bf40519b9a247c5ef8050811b005c0338a47021627b451f84c902be19cc393836d032202342ae85610df61c2408f815f0be2359c6bd8bc704f22914632801d0ada28fc085808d0aba062c31081910e1e337c5b38aff051e123c3b28bd70aae2f7c3848561002e39a4204806706da125c52389ed0992048c3938e391bee056406b8a4d1b72076416683610282278c4fe875f069a04742d681c50b6608046e6803e823f212c166836104ee016c4f18941179a1d7c4c68449023a07dc07c87fc81af28fc0858a47002e19cc04880db032901460a08307189e2f1c51f88a71bc2378c06b889f00a102365e38279148a319400e856d148e057c51f8a5d107e36e408f84210316023412b81d8811b019c523810b148a28fc00b8a5d031620fc6dc815f0be235ec6b38bc704f2319400e856d051e047c210829d0eca137c65981911cd2125c4f686611c7237dc0a0834d011a291c085836d147e132433987270dfe036c429884b0a2a0132046ccdf1752010c6e0814514da0bbc166817b04fe25045ef82bf034a09cc1b081f30c3e263473082ed1c7a01b44cb872b193a)))) (q (q (ReplayFast.packedGroup 6 0x19b401c8cdf16ce2bfc5eb804b0aae15742b08bdf059a04b41b089e312821bec048898d00b636e40d481d905d22154038404b80ce17c46bd8d67148e19845e3827919660aa45228c65003a15b4210829d0eca00e466f8b6715fe2f5c0108e39120228fc00c88911bee27b452e883f033e39a41178db91c9200040ec82cd01e203044a0890d140a06544c68bcd017e2f7c4dd80af023e370417480868073291400c8067148e005c3368a3f00f608bc00080c10dfe009e13b808c804328fc5238019002e0e2c30280210c0a29141c5866d042a01ec0258a5d104e07c40dd80cb148a102428d881b00aa0542010c9db14160084384809913c5008600c8067147e04645228a47004225dc204800101fd00861c5815b14ba2904413814a803f23641258a408033291c00b8a4b0032007c0ea81d7153a28fc5228021002e292c00c81d503ae1cd2010c4c90e72182c4f887bf0dce1174252893b02e624f200fc019002e007c1af8371149607540eb8a9d148e28fc39a87bf148a1ce426483e10a5e08d40428160803f14942544019949611ec00b8a4b0042072c0e48a3f0032234c523801f0e72132433689c70a2618ac520883f0ab629140338c2304e2147c4268c9d1cd217c46bd8ce11ace2f1c13c8c65003a15b4147848f0eca2f7c62785cd041a18845b38aff17ae095406e87bf17ca13fc45e89771bee03842bd846b0ef6116c0d48ae70efe17945f58163020204546b78043132e05fc55080ec8043019c00b866d148e00644e38a3f0a26007c315883f148a292c46984c90e722134138851f193a39a42f88d7b19c2359c5e3827918ca00742b6828f091e1d945ef8c4f0b9a08343108b6715fe2f5c06e8cb31752198404880931ade010c1bb8193004239240138bbf08d61dec0d4877f0302370c45e8df71b9a03da013c06706be291c51f851311a6005c3368b77165a2b9c0a9402181b60344596401f8032291c00b866d012229144da879906ee292c52389c7147e144c4698067002e19b400f8a47147e019c25380fa803f290412a80c30e7e060c34f86750bde2cb42a987fb04ca03144f24019804e27a45238a3f00421ce45258017003e07240e587bf003217fc27f897702da028c62b85548033292c05e80c300ce005c00f81c903961efc7348a451b7233845e382790042313c10c856d004e327461a8b6703b2329c63285cd04aa27a472485f11af6359c147848f0eca137c5238a3f0e721324336803909fe25dc15e80511c7205046dc8ce114961e540378df71b82010c6e6807700322afc2fb8763061501463ff805106be1ed4286844f051228c2028c0171496007c0e481cb0f7e28fc3368a4700ce35ec0108db90be233846b38bc704f2313c10c856d051e123c3b284df004e31942e68c9d194e30d45b381d91cd200e427f89771c720504724873909921ffc250835f0566080403c8a47147e23240a7805100c901e66fb8dcd0286229c6e08307008617dc00c8076807327a44e28903135d007e7348db900ce17c46bd8ce11ace2f1c13c8021189e08642b6828f091e1d9426f8027193a30d45b381d90282329c63285cd1c92291c00b866d147e32cc5d48661008637040a2801f0142033c4848c7509de2d5471c872b0596265c01c82fc803f019c6dc8ce1178e09e40108c4f043215b401380bd148a327461a8b6703b2291c6538ba9008637040a28661196639a42f88d7b1ace0a3c247876509be050463285cd149609547248a3f0e72132406180170cda007c4e28078803f38e4165806f003e25944b580a900ce27a45238a3f0e72132400b866d119200940a780e9011612241b0843f0a3a28241b3828b0a9e027a054cdf7015e02a472c8e5b00da25741ea81c3132d027e02a8a3080df05140a087951bee2e340974027817a292c00b8a45004e36e403385f11af633846b38bc704f2008462782190ada0a3c247876509be02f45228c9d186a2d9c0ec8141194e31942e68a4b04aa39a45238a3f0e72132400b866d1752010c6e0814500de291c5228a3f0e72005c33689c518ea042a037ce3906da036c16580d10bc6007c2ff86c70aaa17b432a86510ca60a6c28d89751881007e523866119663274525825513d236e46708067002e19b45e38a3f003e291c00b866d147e23240748064803f37dc53680b700da265c3958b55003e049c3408bdf011e09242da8058804f07240e587050f7e031a010ca4b002e00840e581c9153602f40618a4509e21efc1fb86df05aa13fc4188413185e0af43078179035d00860138a4b1cd238e46dc80670be235ec6708d6719662f1c13c8a470cc20aa4247876509be27b405e80c3002e19b451f8a4518ca095439f80ef003a3274724856d0842329c5b38ba903b2010c6e0806f013e0284101860b019a13bc29580af1bee0094094810510de008204fc0bd1b72019c2f88d7b19c2359c6598bc704f2291c33082a9091e1d9426f80271c7239a45258a4504aa030c51f873f01de3924632801d0ada10845b381d9193a329c5d480431b8201bc1fb80170cda0d7c04f8bdf021237dc3ca806706be27b45238a3f1192296c02880250516039c1b080550c1e315449e8169036104260a28db900ce17c46bd8ce11ace2f1c13c82a9091e1d9426f81411c72292c51f80af025e13bc3d2818d0211027e253808f0f3225045df88310c1a) (q (ReplayFast.packedGroup 6 0x28406784ef112237dc39385f11af6359c1fb890105aa00b43cc82b711da337c64e848f194e30d43b28b6715fe00ac06780a1138a05ac4e8402b9c7200bc64e89e9000e034c0508a3f148e006439380170cda2f1c03b85ff037221a4528860b00ea00ac2f6850708322f7c5028a0b137625cc07e402f97ae35bc087402d9062028c1f1401f947e005c5238067003200840038e69178e09e45228c65003a15b414789e90142033c27788911bee17c46bd8d6706da10240778c4f024a24242e68e3907c22d643cc82b7056a1884476829d19be327401c876516ce01dc6dc84df03b2010c0a08dc1069a051453682ef04fe0afc139861f1cc20bb471e80bb00ea2f7c09f8dcd1ba900265228007019e28fc00c8a470175001e51f8a4700321c9c4f48009147e019c00c8a450042291c00b8007086e10bc21a809b105a007c0038017085e00840e980691489007e26483e307f2016c446800101ca00f401f801f00a1002652680570fda2f9c2ae800906c22ab2003ca3f0032291c00b866d000e087423e83a10037006c0cb402b8182006e2ae812c800f28fc00c8067112237dc5e38279148a319400e856d051e00842f88d7b148e005c6b3804b005e392400080350f320adc15a804111da337c64e848f186a1d945b38aff17ae001c03385f11af62f1c13c8a4518ca00742b6828f1ace008451f8019006a0ad400b82b711da337c2478765193a30d45b38aff17ae329c523802f00021e640208a4104ba2f7c724804b1c7219b4480801b12ee0b4c5ce86011cd20ddc022806b0ad6049c0708691058a00ac01682e91b7201dc0ec804300ba39641c48b5f00be0e1c0ae401b948a019c51f8019148e00bc000841c800f313c01c8e691b7207643fe81411b722f1c5ef8e390032019c5238a3f1012200c1af82b30352080405c86cd008601746e085f7028a038c00d8006806b28fc00c8a47148a00bc0008891002e00dc01e8a41007e00d402283730d22096427f4035947e006452380350aba297201fc06713d21ff41af88de807b019c51f8a4700321c9c2ab84a700b212c420e804111c205dc4b9879312820d84030888d073205c425d896b0f4624a418085d2806f019c1fb8831083900be0258e39147e006403388911bee27a45e38279148a319400e856d051e008452387270be235ec00b866d1ace0564204849706da016c3cc82b7056a00bc4768a4117be337c64e825d091e30d43b28b6715fe2f5c01b80391cd236e40ec8141069a00f42ae8a5c807b00f45208055077d00f60dc806306c20b142718dcd03fe00f4508803f01ca080421485b30b0d018e522804b00b61e6451f8019002e19b452380670e4e00840ac802f1482097401b803903720d84264836d148a10240ac89e90e4e284440d80db0c4a22342f1814d01ca282c214880109c627f44dd85490c8e1924384860704c60a542c3403786da291420483c707ee0b4c137806300aa00dc2f3405b881213fa028ca3f148e006439386788097006452380828083019c51f8a4700321c9c2ab8190805f0064523802f009900e651f84c9148e006439380170cda234c28989c71502308c5bb80b108b500d63cc894107c60fe4446402798ae03cc0b68648804329140108a3f148e006403380170012026c013800101e1009e21a842f0e4e19b452e8027085e075c0ea86e6804f08bc0648827133e263c2e28035020617e41cc86a70bd9008651f8a4700321c9c00b866d00422934469851301221fb428189c70dc6059404e4021948e0064010847d147e009c2ae85610259009e51f80190042005c10e8a4708fa065a010c067148e291400c80170cda28fc01080270082157401c87090df6014400082cd04ee25043fe404180ce17c46bd8d67148e19845e3827919660aa45228c65003a15b4210829d0eca009c66f8b6715fe2f5c51f8019004201f471c8c4f0b9a22446fb8a5d107e067c7348db903b200e450280411752010c6e0805b147e006403388911bee2f1c13c8a4518ca00742b68421004e337c5b38a4713da20fc6dc81d90042313c2e6819f00fa38e42f88d7b1ace198465982a9053a1d9457f8bd714ba1c9c7348039140a01045d480431b8205145368141069a125c166817b05de25045ef827f034a0afc1b081f304e62f344c6861f137639840c582ed1c7a01b44cb87190352012c5d7405b9c92000405f80ae80a3291c4f680170cda212c00c8a3f0ac21574033807d09921c9c1b682cd06c2016c13b89e3128227f43af898d023a07dc07c87fc809725944a98653100e082a020c019148e005c3368bc7147e2d6410680d718ee31e45ef80ad0a921d24365819c807328fc52380170cda0e840964027947e006452380270aba1584387812c804f291400c8067148e005c3368a3f004e019c2f88d7b1ace291c3308bc704f232cc1548a4518ca00742b68421053a1d9400c89ed107e36e426f8a3f002e0854336802100fa313c26488911bee1c9c06d836d0812189406885e300721c3437f8a0b1cd212bc323884b012a010405d8127193a37346538257197a076445380f51baa05ec6e08bdf048a010a01cca45147e005c3368a47003200841b68a5d0192025c09640278002030437f802680430084522890100ce17c46bd8d67148e19845e3827919660aa4632801d0ada108414e8765147e00644488df7002e) (ReplayFast.packedGroup 5 0x27a423d825508120db414980d109fe00544f48187011e100400b89f10a5a16fc0d08b74802f1fd402689370a4100565ef80151c72240c00b40158be2359c33089e91b9a35ec64e8107174a2194551890b031e008401b834d14da00bc0068bc50cfa00544a38927007100362f88db9169e0032007c013001e008c0098047008a00ec4f68255000a11fc4118019004a1e541fa828302760d84625844900621a2c1d8839f0051008e57783770c65003e009800f0045011e20683e702920ddc57740238276009441a400f88fe001405382550e6e1cf436d8795002619ac4f6813b004a31744418879122e008c1b08531189611241a08047014e0db4429804d062e080c31a811700fe003a023c047062e13fc4bb84b51041011e088811700aa0354145829714fd010e72c8e5b07aa2574023402384621cf400982130f2a008c4f581dd0cd6271c00a8a7b1186133402189af186228241af81e312ca0bcc3f3886b143a2a0c142840b0c0e22a41028080808719ac4e38042809711ec053803b054e0a1c58540398be22d1c1598038804f229c013404593da240c00b4043826a01ca004c47b00121b6c5224009800e291400483f513d201041538377106200b449c813d010a18344a04041800e0a9c537403f800e1f1c33580e080572c34177802a804f1e2c013402f865a00fa013c02714da01040f4402b805600bc044403f806a00fc24b8e48807f0b94021403596de1e3c01382bf04e600ac01a803f11f5010602082728087009c015833480832c34015403f8b1a38e2005c28d0015007e00f89e6807b1f8c35f40398072279a00fc01f1ba900de45381450c5200da00fc5f1003d00e66ea80379b722cca010cdcd004100d67318bee805f398413e402b9cc22fba013ce6904fd00862e582c2803f2d846e1401580a6291a008c0110029007623e82b080370b8c06f40198012291200bc66b18cd0026204836d0521001e0038473147e005c3368a470032001c23e821d0742006a003ca3f002e291c00c8021000e00244f4882d086a00741f183f7099217fc013401d886a2914416840907c1002600c8a47002e19b451f802f147e00645238a45003e0004724801700ce00840038e69178e09e4632801d0ada0a3c4f480a1019e13bc4488df702421c9c2f88d7b1ace00ac62784c9121217340aa8b591c72188414e8765001228fc52380190e4e005c33687ed01c215341b040099b72137c0048c9d16fa2b8c0ec80af1b82010c03b8cdf0392072c3df8167028d00be52680e117ce20fc48789e2805728fc00c8a47148a007c0008e49002e19b40338021000e39a45e3827918ca00742b6828f13d2))) (q (q (ReplayFast.packedGroup 4 0xe5228003002619ac00589511499000e009866b0016293400183f508f60a9c2bd80e0800738e464e80130cd6002c52689c71b6e00146708d6708f602d436d8d7b0be2003c6fb8dcd0cfa27b431480910006004c4f6866b001629344e38c31012219f405a847b000a2ffc0688947001a290439b813506be131c0fb832515e6249c37640039c922b845208bdf04aa1cdc4748393026a313c055813106be041c2478c350eca2d9c3ce81d9069a229c00a8a6d00062afc01580351cb62d7c4f38923023637545188b3300aa242c3fd8101007a1e6419780eb05bd005672484ef0b16009a006c66b001629344e3800513da14b445886c7026a0032007c0130cd6002c52689c70126024445e83ed004a0d82006c7890449002e0058a410a5a27ac43c400b801e11ec0028737014e002c11081390f7e2454547835b009e029429880d909d216e415d84fe80173194007847b000a1cdc39e83410b7a004c39d89a5189e37dc670804b122e2f7c64e828d062a2d9c6bd8d6715fe17c43308cb3020e2194551890b031e373401b800b003600845368309174a11ec00a8e49002e38e410b800d0069005e2f88d671af6041c5d288651546242c0c78021006e0d34536802f005600340218629132e007a00acc9d051a0c545b38d7b1ace2bfc005801b1966) (ReplayFast.packedGroup 3 0x28fc002800d0aba158423e812c80030004522400f801e0034041400f8012292a006ca3f000a156c005800708e602ca002c0050012292a002c007000a06ac5224005800a11f423d8a3f001a29743398a23025900165228001800e0fd415389e9000a28fc0008831005a1fdc46f835e801b11cc00382a718c1002e0048a4b112228fa002c005000e11cc09b4005800a00245254005800a1b6c5224005947e001452085570e4e1514522800708fa1d42002c67313d20014563800d14890016002867313d2291400589ab001b001c1bb8a368017001c150847d11a200441ba8112800b29346038a448007000c52580051489)) (q (ReplayFast.packedGroup 2 0x45268007054e00fc00383711021000651f80050ab6002c003833d001a27a400080091482003c1fa836d0506004423e847b08e211b4525855d0ac219cc5488361184226cc00e8033067213541ec83b9076a0f045228049049a07040d3401180020db40204009947e00142ab8009149500060048a4b0002) (ReplayFast.packedGroup 0 0x291c00180050002293423e847b08e6292c4f48a90800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804804084a040008060000000000000000820084000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804804084a040008060000000000000000820084000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804804084a040008060000000000000000820084000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 86, 91, 101, 107, 173, 174, 183, 198, 205, 207, 210, 215, 222, 231, 234, 243] 0x804804084a040008060000000000000000820084000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 99 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 34) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 34 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 111 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
