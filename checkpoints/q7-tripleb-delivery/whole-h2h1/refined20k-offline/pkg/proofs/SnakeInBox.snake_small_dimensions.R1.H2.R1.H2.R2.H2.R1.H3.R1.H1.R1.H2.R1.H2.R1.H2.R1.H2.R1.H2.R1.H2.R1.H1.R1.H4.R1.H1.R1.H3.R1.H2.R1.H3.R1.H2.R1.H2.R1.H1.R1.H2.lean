import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1aa1742c855) (leaf 0x122894))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac5686d)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b897)) (.fork (leaf 0x1da1b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10ca17) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc558a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc738e3)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16224447889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x108a0f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21a432849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x15a29451825) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e434859) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x124898))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15626c45883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c470881)) (.fork (leaf 0x13e26c4781f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ea1d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb8569236)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1c61cc33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da3ac568ab)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d61bc35863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021f43d86d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc8589310)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21642a849) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23bc678af)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b42682d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1a433847) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1e63ac71863)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb4561234)) (leaf 0x1722d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619431823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13625c49883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1d439833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61bc3686b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4d82302)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c631461883)) (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4778b1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b23544c859)) (.fork (leaf 0xde19c2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc588af) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3344684d)) (.fork (leaf 0xd219c32829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x6704e)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de39c53867)) (.fork (leaf 0x1ee1dc39837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbd5732e4)) (leaf 0x1722dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d232462889)) (.fork (leaf 0xea1b434865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1be35c678c7)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f84e))) (.fork (.fork (leaf 0x103153) (leaf 0x121812)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1161ed)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b43284d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xde1a433827) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17627c4d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb255d2b8)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1131c5)) (.fork (leaf 0xce19431823) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e638c59873)) (.fork (leaf 0x1a22c448889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a432829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742681d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x87)) (.fork (leaf 0x1be27c4781f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf21dc33837) (leaf 0x125643274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xba56d236)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a232463889)) (.fork (leaf 0xd219431825) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b21642a849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13623445883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b45282d) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12b826))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f4768dd)) (.fork (leaf 0x14227c4d81f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1d239c71867)) (.fork (leaf 0xfa1d432855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb6565234)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619c31843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de39c578a7)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61b43584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3ac718cb)) (.fork (leaf 0x102a03) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc6d8623e)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4748d1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3746d8cb)) (.fork (leaf 0x10116f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21c434867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104177) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10d197) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1da3ac668cb)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043c861) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xce595242)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd159b244))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c63897)) (.fork (leaf 0xe21b43282d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb155b2b4)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe619c32863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16224446889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c437869) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21c434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1021e42c839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10c159) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de39c6786f)) (.fork (leaf 0x1962ac45883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b899)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x85)) (.fork (leaf 0x13e25c4781f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21dc39867) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb956b236)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101c7)) (.fork (leaf 0xe61ac31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1722dc5a8b3)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021fc3d877) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x120890)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21842c855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1922a444809) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2c45688d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce19c31827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x104139) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d239c718c7)) (.fork (leaf 0xf21d432835) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xb5563234)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2d4568a5)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1101e9)) (.fork (leaf 0xf61cc3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11f88e)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c631c61883)) (.fork (leaf 0x1ba1742681d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10e1d9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2c45788f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21a433849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x6d05a)) (.fork (leaf 0x1c629c51883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x11d80a)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d234464889)) (.fork (leaf 0xea1a432845) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118629450))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043e879) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xcd593242)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda1942682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1a433847) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17627c4d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e63ac718c3)) (.fork (leaf 0xea1cc32835) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11161b434))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xba1542681d) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023c4778ed)) (.fork (leaf 0x15e2444788b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a433865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5602c)) (.fork (leaf 0x1c22844f899) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c638a7)) (.fork (leaf 0xfe1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbc5712e0)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d232463889)) (.fork (leaf 0xea19431845) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xcb58f240)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b21e42c855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13623c45883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca15422843) (leaf 0x20230440841)) (.fork (leaf 0x17a2b44682d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a23346584d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f81f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11b806)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c63847)) (.fork (leaf 0xe619c31843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1151dd)) (.fork (leaf 0xf61dc39853) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622bc568ab)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61bc35863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac6586b)) (.fork (leaf 0x104a07) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc758730c)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f859) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x11018f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x10616f) (leaf 0x134838))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a433829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021e43b859) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b633c668cb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13225c4a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1de3ac678cb)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220430841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcf597242)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1aa1642a815) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xe21b43284d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b6334658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d439835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb0d5a2b2)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xd619c32863) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x110619268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a432829) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021e434839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc5783f)) (.fork (leaf 0x108159) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1de39c678af)) (.fork (leaf 0x19626c45883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a23346284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb8d6a236)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x10d1c7)) (.fork (leaf 0xe61ac31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc29833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1de3ac578ab)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3646a855)) (.fork (leaf 0xf61bc3584b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x420740c815)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d638c658ab)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe214426811) (leaf 0x120810)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21642a819) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x102139) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xf21d432855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb4d62234)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619431843) (leaf 0x12789e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16626c49883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c4f89b)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1b43582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f80e)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19631c61883)) (.fork (leaf 0xfa1742681d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e27c4788b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd219c32863)) (.fork (leaf 0x17e2c45782f) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21a433865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x6a054)) (.fork (leaf 0x1101a1) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1dc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbdd742e6)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b234464889)) (.fork (leaf 0xda1a432825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1de39c678c7)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043f879) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x108153) (leaf 0x121892)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1b43282d) (leaf 0x106605408))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b627c4d893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1c619c32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c436869) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de33c5788f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21e434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1742a84d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x114a27)) (.fork (leaf 0x19a2b44888d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3346284d)) (.fork (leaf 0xe21a433865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbbd702de)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232463889)) (.fork (leaf 0xda19431825) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61ec39853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d61ec35863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21642a819) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19623445883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3382f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1da2b45282d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4781f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1d432835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb6d66234)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619c31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1e61d439833) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x10e1d1)) (.fork (leaf 0x1d61b43582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3ac7186b)) (.fork (leaf 0x10317b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc758723e)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a324628c3)) (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3746d89b)) (.fork (leaf 0x10416f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x106a0b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e334658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x110197) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023846f8dd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1be36c678cb)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3282d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15a29416825)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2022043c841) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xced96242)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x10f1ed)) (.fork (leaf 0x18624c41803) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21b42682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1a433863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d439855) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x10f1c5)) (.fork (leaf 0xce19431843) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16228448889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3345688d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742a81d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x133836))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xa213c2684b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3446684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c53867)) (.fork (leaf 0xf21dc39837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb9d6c236)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19231c62889)) (.fork (leaf 0xd219431845) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61cc31853) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x17a2ec5a8b3)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc9d8c240)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21642a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac738af)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3582f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2c45682d) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21d42a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb5d64234)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2644a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2dc578a7)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61b435863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc658523e)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2781f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1141d9)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10de14426))) (.fork (.fork (leaf 0x107147) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2c45782f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a433829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x73066)) (.fork (leaf 0x1662ac51883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x128649276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11d88a)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d236464889)) (.fork (leaf 0xd219422825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ba36c668cb)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b435865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043c871) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1da1b43284d) (leaf 0x107607262))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a804)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619431843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13625449883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc3a873) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21a432829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4581300)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19631461883)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4778d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2c4578a7) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xd219c32849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x5b036)) (.fork (leaf 0x1822844f821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c63867)) (.fork (leaf 0xee1cc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b232462889)) (.fork (leaf 0xca18c22825) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ba354668c5)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3785f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xcbd9031e)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b21642a819) (leaf 0x124818))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac678af)) (.fork (leaf 0x19623c45883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1bc35867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba15426845)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023fc60881)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1942a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb7d68236)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c63847)) (.fork (leaf 0xe619c31823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x17a2ec568ab)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde1ac3182b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021f43d875) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc7d8830e)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842f851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x14224447889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6589b)) (.fork (leaf 0x10716f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21e434867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43a869) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d633c668cb)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1de3ac738e3)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xde19c17827)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc440587510e91106e76284b31d8d104e78785a11e21103e42d890688173c7c0e08f2088031e3c3c6819e87ff1e2c3c4819e87f7259448643f58dea27d21f9c74116ba1d0a1f8caad0e462d7439043ef88fe2c8c24043ed957208041f6432986522aca1f6c58d0af50f9655a896512910f864ff86f5143e21fc4f643b987862c941df43b7910e27b21d2c78715710e7e0e085c6873b0bd416043938aee2ae21bec353069e066a041c0830cc22aca1bcc47b090601b425781a286230d5c1884161920e05844854377836e1dfc35f86b886eb053424e437395721dfc1b6ca5d14990da60a0826686cf1d9c3b6831286c30b2410382bc86bf06dc35f86fb0d710d660fd82c08697215c483434985822c5c15d4347921a2dd4485434594ea241a1a1ca5b14062a6a1a0caab00fe0b24069433f9312262c0cf433d94ea2ae219dc457067316bc2b9433792be259c5624313922a0c4a19ac953129a2b12194c30111ee0c4e48c81a486230d540cd430f8b5e022c12e430d8e962d643a2430b8cc22aac06b83078202068a182ca6714ba15ea181c2671602098a180cab311e6058c47b42ff955610b403a80ce85fb0fac1f4819a84d309a455a42ed8876251455a42eb87920f3c0d142e99e823d42112c2251b410b961128d9e85c308946ce42d9844a366a074c0e919650ad60748cb0855f03a465742ad81d232b2155c0e91955077e0ef8ca4854f077c65142a383be328214fc1df193d0a6e0ef8c9c83eb07d4643429983ea321214bc1f519050a560fa8c80852707d463f4291983e30a2147cc1f184d0a3660f8c248517307c61142898226301a113c22717ed0a161138bf4845708ac5f4422f84562f9a0fbcbd9045e07dc5e54283845e2f1a13fcaa910c109f6552884484f7255455a4277956a250c5bd894484df2ad4134c9651281097e3a58b4b0e91095e34887f684ab2aac01e80ce849f1b343a442398e9e1b0c3944235800e20143ee882c845b06d432d8654844b36540008d96844701141e1805501e9087e4c6898f033d00a61c38029071d07d663d81b718f9077e64c8c9b029d07566448afb1915074665a8cb702fb05f437b8aac81d3329c0dc8ca881bb0374629400b8016318c62981d10016088460f8c6301d230646148c3b001631946218c4c83a330b45798c2e81d3314c6078aeb1821002e11a80e9183e30ac1108c1d045a30341138bfd03be07540fa821f044607440058f4f1e9a2e32005c00b173507460e88ba88447088c5d9421f843e2f020fac1f517a107560ea8be083bf08945f740e9983e08840898227045630fc6208c2d185e30a460c8c1b181e30245fb8be901d207dc0ef8bc917962f145dc8115176d03a65ec80e917a508d66218c50845f08bc5da81af176d08be0ef8bb88443044c1168c0a822708bc11a822103ee077c5ed8bdd17aa2f245e58bc51772044c5db423584562faa117c22717f108b6116822b044a2fb2116c22717f508ae5f1800317c9089e5f881b517e508960ea822117bd07560fa81d5179d07d610f81f5177d087e111821f1761088e11182251e9a3d2c5c5422580162e62111c1d1174d08860ea81f7179907560fa81d5177907d610f81f5175d087e10f82211e963d245c4422180162e5a10fc1d1174907de0ea81df177507560fa81d5175907d60fa81f71e923d1c5c341f780162e520fac1d11745077e0ea8bab03be07d47a28f43170507d60058b9083bf07445cf41d583aa077c7a38f451709077e0058b9283ab2e840e8caa71739002e5518b8e801300245a2800a838f00245a1800a838300245a0800a837f002459f800a837b0024598800a800f002458e800a800b001456a8006837300145698006800700145678006800300045668002836f00045658002836b00045648002835f00045638002834b2aa45528ac083472a9c5518abe833f2a945548abc83372a8c5538aba83272a640054191946a002a0b4ca2f0015059e4bf800a82cb25ec005416390de001a0b0c86b000d057e433800682bb20d4001415b9062000a0acc82b0015055e36e800682ab1ad400141538cfa001a0a8c653000504fe32780028247190400341218c4a000a08fc6210005047630f80028237187400141158c32000a089c6170005044600386150009042e003861100090426003860f000903fe003860d000903f6003860b000903be0018609000103b60018607000103ae00186050001039e00186030001039600186010001038600185ff0001037e00485fd0015031e00485fb001503062f58008814f171400440a58b860022051c5bf001102862de8008813f10f4004409d8696001204dc349000902661a28004812f0d0c002409586820012049c33f0009024619e8004811f0cec002408986720012043c31300010216187800080fb0c34000407b8616000203cc307001101c6182800880df05a4002406d82ca0012034c1630009019e0b0800480cb057400240618242000202fc11f00010176034800080b7019c000405980ca000202bc0610009015602f800480a70174002402980b60012013c0590009009602b800480470154002402180a6001200fc025000100760028023000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc6c22383148dcb06dc0c08149024900260048a9c8afb29d453d8374847308e45564499892e126412e435985920d6219dc33b157108b6349877b04590086029802101f515de55a894316a625220d6c2b9160e0af20d5caad03562bdc0d64491957215f458b857681f3124407c443f931610fa2bdc57b157115ce2b98ab88dc715f455c46e1800e20b236fc72b1559101e2038ab28dbb000441c41bf837e28ea2f1c1c70bc5034e0698aaa8db723e455946d991ea2aca367c00106291b3647b8ab28d8f252455a46b992862ad2220c1b7024910162028ab288131024559440d881a2aca0dec1bd08811ade0dc86ec819b033455540d781ae2aaa067c0cf155503460688aaa81ab035455546b5835e00aa1a6c005069905ae0dc816a8a9b06fc2a641b183622ab2359c1ab1559018e0018062834f069c55646b1836e1ae2184c00706111ab64a08ab48d571c9c55646a98e422ab2342c72915591a0e3918aac8d03071c54d467f80122a7233eca4b157119ee5288ab88cf3293c55c45f1949a2ae22bac575157112ee0da8654896b00242f84297896a12ec561428d955a1bd44ff872684570a5c1158c7118d2319c0838aaa84570a345558c43188e08ac33bcc2d015e30ba33ac1fb05e20b0a332ce530a2639520d4c1a91559198e1ad835d0335198655a894116ee157232bcce90eae33aa21ac4f90a1e285c21a465388a2066a328c0090ba617c2127c74f049d055e18681570ea60692327c92b125e2b12326c0550345192e50b89f116f227a2300c60117ad104e2098f148c93104c789428d851a31722fac5f5180517ae2f58c128c8f282c4f846458072015c1c445c184da068c19085c1071d190e7778ef10a6519061208afd048918fe2978519158518f609a863c86e30dc4175836b026a11e431ec06f048518ee70383d11c1118e669e87cf1a7d18b6729891b1ca918a61c380950711189e3b181ef034a00140d146259af60be46bc46239a96353469e8d3f1a622c6469446219c0e233c704461f9556033c57680cc8c3b25544a88351070d186e0a684a48c330e3c30bcad9071518561928ab28c2712942dc461194b6295c562460f94ba2984559832508f5183655a83350ab916f650f85bd13d1182e192859f08f5182648b891315890ce619c8ab88c0f0c84257847e8c0b1984301caab01ae2b6406943d78df61bfc0cf428f859a0ae2144c21d0436066a110c6d70e8107d609c854483bf106448d8ab283ab1c34387819e8227113427c847a81d306bc31340dd8e121c0c0cf40db9c0e0f5c70440bb92822ad2005c1d50c0603a40ef8227192e07d414782890016044c1108c1f18ee319c63c8c2d1886036c6168c6717fe02ec55540db980e306c06e8c2d18ce036c60740dd9852305c6138c3d189a037462f4289851230dc6218c4a851f310c1478c4d18c2002c63c460383a233020eaccd519a6180c66181d51989180e1138c93054e0ad414cc1d1197d089e14c8603051a3184113828f189d180e63a828d18b6314c6398c6915ea319a146c2271886312a115c1f71865089e0fb8289187107de14686030c0a089c115860103ed18162fa8c048c0717ac60a460197a601445ea45ff9b0e001c6c445fd9b8200146e145fb956a373c44d8dd08bf32ad4740896b1cfd163e772850f1dcd104e2098f110b1e3c3a209c413157117de79881c71e650a4679c80091e750a3e1448c3d052217ac1108c1885130a3c2fb85f5051117de2f58c168beb2ffc5558081180117ce6da8db3066517be55a819f111a25022f6cab907fe292a2f5cc0f011a30422f4c6cd0e8d179e4f88b7d13d5131676284c51d8d17960a7808d0f6e097225ccec509723b1a1f3c8f9156507c60f88ac282af1d040ab874487bb0f9c1ee81a28bc305142a545df83de069a2eeca4b1571176e4f58b6313e5176617581a3008a0ee22ebcab914ea260452545cf8e4a2ab22e4c89115691706135826d04e2068c1ec85c11585026e0fe81ff033500a61c78029090611ec04d806d034513d627a84fd1585171e42d890e826309b409882448b8b00ec55645c3860e068c01b80d88b8313d41ed838e8b7f07fc03545bd911e22540cf45bb89f6113c23d45b9895e12c40d145b7816202cc0cd458987822b7c1e24579800a029c052834c8adf0bac1c4456391e62aca2aec9451569152e13682648a9301fc067454792922ad22a2c23f15ca090a2a1c13307dd14fe258813308fd14f62588133090109f6559830111e60c9c13e453b85ea14e60b783488a6f1c5c0d68b05034d14b65558003006a069406b80d115ce0c02294c4a715fe1282292ce2b11c638b228fcab51106250a209cf0f1e22104c52f8ab28a2f1d245a487468a2724a449181a48a1722144c689ea8a0f167c20344f3930a260c0cf44ef99de3412139cd3d04e634fa275ca7509cf215c271c90f169e242226fc8fb15650fb622683ec89bb243c5a8890c89af165412144d39df206fc77d44d196260ae2264c2fb01f512f60d2884111f512de4b48346893f207c41180f489232ba407a448d8dea27ba245ce291c79121e37a8a1f10fe27b223ace8b037a3a32225cf1b0895119e17a80f488cb2cbc2bd44638a560efa205c40b1e49112e2058f22887f1bbc3698376887b111421244358dfa27c2207ca75081d109e29583c0884b2ae42d783ec883f) (ReplayFast.packedGroup 6 0x8ba463ce11118737946fd402581a6009406741d799d2075c67548c18626138c1a388510cd2069235ec21f0d7922fe2da85af0cf122f62508b25094922ee48c8669121522e67538eb890cb29044f542d390ce1aaa15ac2d3059a219214cc2990569048e11086d702452186205864910c11d8e674876319d522ae6898d1a915304dc11e48a78b1a15fa452c1370901228e4ff89ea912b0b4c1668aad13fe08e2447c20f0422066a441c203040a066a440c2cd02de0aea243c9ff090d1d76674875d19d52176256885c90f70b441628ac290f30c1c06846bb8d761ac2091c1230e91020e04180ce90ef1ac40cf487583c2153235ec19f0d7a1ac2439c2f501e121c67258e5c90df368c1938da490db061c15b433186621b3a354caad10ce1aa2435c9f913fa2b12434c28d10cf2d542e74865955a18ac4ff87530b9d218e0ef81a290c30a6422582b490bf287433f485d89562b0a29dc2cd0a7521563e581a4909b27fc37a8a1713d91bce37786f3033d212e68d8d308d531aa435582d302fa0d22424c65b09752116255851b0949210e15b8b05057912f655983290626197c25e483d8cde12ea147c6f50e160a3c556483b858a0b8c15e419189fe00ec1c34169931a087c0ea80e882cf059c5628169032227b241cc7fd106f1bc43fb46538b16194a0d8caad0d662be40d84835955a13fc09b883502fe06a241acaad09fe04dc18d883303511c063828701033d20ce0bb819a90630bbc161482f8892111c0cd446193222ae4230482d825605b4220482b8e0e20a650f89e890470e24590838c903b1ff437e87f68b4316842c5867883572ab40e980390355194e2d085f0889f113c329454995560b6c2a4460b826e1434192860b166611e203bcab30b2201dc20348178432085c0cd480f95560b6c03980ce8fe30c6c0cd812d08aa085c3f4c1470881117e22f845d03351f9e556850d026e1f8e0d38b0303511f860e781d303451f7e03f84068fbb0c9428683868fb711543ecc58b0afd1f5e17782cd02de0b0a2a5c0730a95062e018818b0d691f5634484ba8fa72ad4217c8990d590d0e4aa842f1565071e4ab81c7100e0d0a3e8caab01ae2b9c06847cf829612723e6cea51d750b8674d8e7705c11f1e72b8e668f8738c472447c19c62390a3dfce0d1c411ef66f08df6854737846fe428b85160a8a3ddcd431aad1ee66a18d5c8f5f150469647a39a2e34b2313cd171a650aae1558d048c4b33bc68541d183a23382300ccc919c117fe0e88cda8bfb332466d45fb8bee18946ac45f78b1e18046a2458f8a8217fc69745418a8217f468c4541855617ec68342ab85360aac678429b83a20a6c66e41d185260744665402b801e00340d7804b06fa00aa269c75d03ce189a141ca9310c907e62a081f883ef07dc62b82830bee31ba149c1f70526163c62c441389a6104a37fc6ff08251c6626987188f431bfc38c479f9d823b523cdcec31da51e5e7608ed28f2b3a8475847859d423aba3c1ce6f0bd51dbe7278e628ed7394473047439c9e398239fce291c7d1cee7018e188e73381470c47319c0a386a397c2d91bd908966b182248e57359411247299a76353a393cd391a9d1c9669d8d508e47343c69147219a223492005c00b19f91c760058cfa83ef1c740fb8c348e3b30c462442919e520a4215acf2705210a9e7948f2c85333c9c7964227844e3392142c22719c5002e113800b19cd08ae1428ccc844f1c7414c82b5054e08ac1138c948e3b0a14668471b850a333a148cf2b0521102e78e840a88273c3420947199e16104a324cf090c911c3e783864889a73b8c26946ff9dc2134a2facedf0be917e676e85f48be73b642f945eb9cfa17aa172ce7b05c911d673c84750bf23a1223ac4751d210b666d882d8855f36bc15742ad9b5a0ab2151cda9054508966bb8224853f35d414f46fb9ae60a7a14acd7105290a2e6b6828a8c4b3504300cd2b0bff34542fecd030bf733b4155ccd905370744663429398da0a0a0e8c5f703a20aac14d8c8d18d60a4a0e8c1d1197117de62a858f98623112117cbc5045d0ba65e1822e85230ba414885f71e6d0a461488f3e85d30ba42c785f71e69163e1488f3c89a7134c77b858f1dd9134e2698f008beb17d477a858f1dd517d62698efe8be717cc779858f1dd117ce2698efc8bd717ac2fc8e888bd711d474a42e585ca17e474342e588ea3a4a170c2e10bf23a0a170c4751d1d0b6616c82e10be636fa170c5fd1b990b662fd8dda855f0abc16c85f31b790b662fe8dca855f17ec6ec42ad855a0abc2f98dba855f17f46e442ad8bf6375a151c2a3055a17cc6dc42ad8bfa371a151c5fb1ba9089611282a30c4a3612151c5ff1b250a7e172829f0c4a360a14fc5ff1b210a5617082950c4a360214ac5ff1b1d0a2e16c828b0c4a35fa145c5ff1b190a1614282af04563244151428583a232f2141c283055a0a7c14a8c8e8507074465d422f851617ac2fa8285045e0a0c30046f7807a2aaa376ce751ce61bb4739842f1ce91bb613d8ab2830716342d18a4e824b06dc0c1814702491bae163813704851ba6000888d10aa20e232ec17b051d19560da865d0ca917a63a785e88c2b298452e861509051b9e4f885328bbf06dc224812d024901ae0da80a9011601aa2dfcaad0072177a2a5c1b50b7d150e2588542828305042a543158002))) (q (ReplayFast.packedGroup 6 0x2392550c4ab09052a7e55c8a5d0eee23d254eca7912152a6e4c08ab88e8f1d4c3a34a9985e20c0a54bca650d012a5610f8a8c8d8b1b1435d4a9388fa120c09c850f0d052a461038a8e951b29745464a8f85920902546c7770c2d2a2e47c819e8fb7114c22a819a8fb31f643ed845303352a2632d8a3091f303ac072877311f102de05b80b9033502be0578aaa8f0b1bb43c24a878536266c27781d719ad2a164a88ab294f725a42ae40f781ee2b7c07d49999cb211d64cc8e6908e910362068ab494e3013c23348db8ea6236a536cab5112225bc35647c79c0e2cb470442e18f8e0b82533c6950d2613ca530c70d130a27a252fc5330a4227fc37a83b694b712c40a288bc8e071c0c50b898513e1295e0cf88970d59293e17880f6949b05d40bc819a9497285c06e89e88233217408c85b8949334c46a34a478b3e01fc1234a3d9556310c1494a3b806a074c0d94a3986421f82004c827001128de13681a2946b2aac05683408127127404984a494671d3c36587488b633c642d88f16946319c425d4a2f87d228b618c834f11c928ae0c7800d06ae00c450d4a2980620e1a14bc103020a0a5c1834937956a1a44513451f956a254449b851f033d0ade15f8aef056d289e55a89690cc1289621d8660926b24d455a4a1b833616dc35a44bf897e2b0a50ccaad059a1aca2f7cab50bde1ab21c4c38b163e0e224dcc33f13710e7e48d839e942313e42b745c189f217020f6c1e903da2b0a506c0a90156066a505c429158519163148645034528264cb8eaa940f2ab40bb89d291132ad428f86b911121002502c14b1179280634a8693033d03ce0788aed01e527be046890693cf2594483461794f2294a2ffc4f906a20bac30b8028881b22342ff440995661034573840888c7013c23149e386861ae249ec43b1279278602280f88103020455549d3955a13fc4e945c1904600dc2e049dd8efa297452949d5806e0e2a4e9c03b035115be1a8856e93a3049c1368544939f00dc49949cd825e08f24e5c3250051216642b86dc8d2f2ad413789650bdf224c2f740d58d2e26dc06a426590ae2162130c26515d209824e4c2db047903565558037085a035242cc8590939271655a86ad0fa627124e3ca171385271644b84009387221c1fa49c193fe27d24dfc2df0479200e01b8388819b200c06680371555171e4b285c6937b00dc0d149bb8d2e26dc06b430982060c224dcca7514a526de0808aaa907b1a2c41e49b58b6a19e246cc81111b126ce6748ceb03ce07bc0d149a98352019c3594069847a01a4120499f863e0e3a464c103020a2b0a3c1c09d03451c6e40c88388dff12bc19084788def2ab409b803302f206a2360c6c10b1a044a149c13f052517fe4b786910d590ba61a1843b0d8d0aae1748cd71556232462185ff09de247415546438c861bfa376c6ed0f050b8637b86ed05c117ce32185f288eb1bb423a45f785d21c6a145c86f05150ab643782ac845f0ba411785f71ab90abe43782ae8e5f21bc397428585d20a12115c2e90455074611782e903a1089e17482268f5f0ba411787ae8b1f0ba4117858e933b08bc17485fe8bf70ba411785fa93370ba411782aa85370ba4117829a85270ba4117829283ef0ba411781f68a830ba411785411a651c8e00587228e43002c39047a18c861e82209c64308251c6632187188beb190c2fa45f98c8617e23cac6f70f291e1637b878485cb1bb417245eb8dda39c42f549998dee3a724cbc6f71d3d26565558101006a035a4c9c14b088126461788358930f136c28789ec92ff2ad434586ac92fb06040c2819a92f7068c2dc832108f925e60a6826492eb06340c7819a92e709cc6a5496d90321c1c3fb496b8db22dbc36647e7955a00ec16d87e692c700c406749618062208a4aec333121d256e1e780370719255e559807f0b3e10124aacab90f0e29e433e494f859206b24a4c18705de0afa4a3c2f1015a0af24a2c22f05d20a6c32b84ee92870b340bd82c092830f2c1e68ac2927b09b42ec893b85d60cb41e2493980fe02042b14937911224d64a886b892672aac0688ae501a924c609b89308a932aac01d842d0a91234e2cf88d2926300ec28681b2842b1df410a82ef058124b631d8e149257102c387844b12591c762c682070a89002e174871d1262335c497892b001524c6142800a925f075c66146f79d2e118474c42e9991204e4645422f845e1bdc174492d9e5e0a42495c22b044d19b6345866d0975220605682f511010ad616682b50dea2ab2492c17b12431484278491d8cae33120b1c521093900be0bc802e82bf058c0af890c8a6b14d429189ec920b061c0c489ea8a7702b429d490394ee260452940e9833e0374347863301d104fe634810718cd045609f8115033d240605a86b891f71a2c347819e90d32ab43a986f510d123e60cf84f30daa0d7a47bc04b005f00bc35a48f5957229e433c48f38a4613c21fac9ff07e923be42d89c091d714342878aad07ae27b2474caad0dea238235ec19f01ba1b1435e48e5865e1b3a471c74f0d961d2a12fc74f0d96097a460ca7511810f4e1e981a291c32ab43a786c304722d1c36f486d85de21b246dc74f034923663a8874491af29e4339890691ab3b3c20d48d380fe22a2468ceb91d95233e32b8cf2919b14242cc85e283ef310c0fb48cb807a033a464c2e9007a) (q (ReplayFast.packedGroup 6 0x214043824d155a10d430c848308f60f241e7806d03450a66056872c852701f455a88870ab20fd41268aac82272984500407d955602b4437856b02261cb42b8808700fa27541478677056a18ec6ee827319ae3ad46f98d29156a33fc2b285591c3a16c41f48ab30c5a39047158e6500f602140008ea30836296c149886f08363a8c2b581130e5a15c4043807d13aa0a3c33b813f056a18ec6ee827319ae3ad46f98d29156a33fc2b285591c3a16c41f48ab30c5a39047158e6500f600043488a0118a6263c3c68c4303ee0aac126899d0bee2ab466182270cae233c3d78d0d0c4a1c846908d1d0e4e34d469886231a8e1cac6b087b90e5e1bec14a873b14ae37942458dff1bf61d0c4968e110f0a389c71287971c7238d47258e471cba3964172847514123a9c75e8eb911aa3b2c2fa841308160a6422586490be63b5c29086c109421272149c2930bee089c66f8d0d15d21c8468487271a4234d44b9872b0e5e1cec24587430f0a1e5c3c5848308fa129c287850d09f214cc26a8aad19863b5c4f6898f0cae17f444c819f09de0a7c11985ff04590a7e68e8d131a621e8c6a387b91ac20a5414f8ac71bca37fc6fd8e151c22389c7128e391c6a392c7238e5d1cb20b9423a8a091d4e3af475c88d509b5195655a88990ca9218655a888712a215da3e9c26d028a0982373c5210dcd0f161e28adf0781136e76585f90be6136a3c5cab5095e16e44ad87898bb20d0c176429398860a4a2ffc08d153112860a786b0856b021c03e8ab50aca15642b8856b07d22acc03d80850002221c4a889350d8e02bc21d8aab051e0ad43968a01131e1e34250849d094e0eec0a784af008a17fa396c2f106c10ad655a8087110e15c42b583e9156624d4057828f0002159418289510f1228044c786950d261df435e84bd0ab201ec001828f05e20ad43f582c30f1627fc35f872c8f172ab40bd89eb0a1e0de2396c62b0ea61cb23c4c997056a225425e47038efe1e040cf46b78d861f243a786b68dab14c402783ba89b7104c43044a18a4214cc4438a5f13da2ab4287813708f509662198a0a84a32ad44438934849b01ec04381370a1a11ea089c5710ad6044c37a8aad058e0bc4126411382262aaa0eac69303a9093638582c3015a2aaa111cab511220f92089c001010e021403e807b07d215ac2b885590aca1284559825905922ad41118ab50f12263c36886b1027207d423d824d04a2143c26a849d0e06044c26d888712a224045654223833e226432a80ad05e219d44cb8a01052e24d43e986b908760d0c11186d507920bac51b813504851b561c783c50a1e136c29989ec8cab2ad43478ace89ab14cc26a89f08bff1ac451b81f4852f2ad4448826884b32ad4546821f11321ddc1828903131e096455a8a8d131e02bc50082f106c1096628f87d30d722b3c21d834314b602b4178802911d614242998259094e12d414b44a1956617fc4c08ab5155619c43c58afb0caa2a2436a888709411b5649a84a08bff2ad455586710f1629e45468aff156a19c453c878b14a62a745468aab01d60b244328aab151a0b2453c878b14a619c444385ff113229e40a78533093a1b544d6819f068a242449f88e68bff044c4f8850f0bfe221c014486590ca044c49a8a01132d2bfe57d865505922a3c4cb8b1910261f1212cc533093a096407b49d58a620dd2250ca5b05922a3c11e82eb04a2128423989d50b712bee07580af14020bc41b0486593d22194299850f090618f417585888bff2b641b8838a8227044c09a85fe91cf239c25d4a9d956a25944488a9d11be1b1a437cd6905be359a113c86f044e2bdc66f4227844e33da57bcce919d62c3466b445b83fa116c4c94af5961e08ea579c4f906360e1a1bac5af06e923de0bf88f695e32aac216803b0c3d0fb61f68ab895db27cc5b089e895d70a243ed844095d333cc32b84d095cf3b3c7258ebd1cba0b9450444d1998a18045568cf319ea075c66b85fc8577134415d4ae3956609ec3664a7f94fe19fa570c0af0d592b7606e8740906307ec4184adb859216dc15c4ad7942e236c37a874c95ab01fc11e4ad386260694428890e95a3207c1104acf956a25a43564729912e22641ff47258e521c9469e8d3f1a6a34a458c44918fb6162c2484acd913227aa565c2c91593081c16149978426251a49ecab90be22db433d468d8d121a3410f4795825e1b92376c965127917ae3768794855b17ac3ca4295852a0ab2142c28519ed21be1138cf88f2b265c3ca42d9932e3ab2157c2af10de0b646f74ac7855e37aa52bc2af1bd10b7e16f8aaa945f295c55a40b5940202d417a82ba91cb005447240e781ce038444c8a4a87eb285c4c083f491d713e4475483d8cb620f23efcab30b3e1f7a004ca1d001126d62d789b4926329e42da897891f30b6c49848f7815623da147c707051d1f563bd865b0fa9062e1ab818a8c3716bc30d44bf81de23e222ec45d145d12e67628ec7097212fa4b5c96b156500be059802e919b10ac46646f98ef21afc37c86b0919f233c300c5f70c012a862878aa095131dd45444ac1829e1b5c13382f0957f226444b819e957b29d433d4abb8a12140c5614ab794ba19e2558ca790cf12abe3be85f085cb39ac1724aa98b6a19ea1b9cab9131e0dca553c461130215d2026c04d0d692a9655c88991547087c33e48e588be) (ReplayFast.packedGroup 6 0xbc410988428f771ebc13987ba97672ad45d8c951110e1b1a319c6330e812ebe48d896a975b2ad44b488fb0ab92eae03987da89a3134442a464f8c9e1a1a59ece1316792ea6555803b059a03425d3c461088a2aba5d1c105174504b655682cd02ea04b25d2c693157d2e8e2228a5f06f12e5e6f28b9696871c1c5a14ba1973e351a5bbc2eb0721231e4638b768353207c0d44af99366065430340b989062be423e4033817200ca2b1c5a30b16158a161c2f505852e7e31c8d2897332e64145421780722caa0b6c16d042d2e7617d80f097370b6475e4b998be61eea3dfcddd1be618ec3df4b979bf62e2a5cacab5140209425c9c2731a8d1cb655a8951110e1ae20d4c6d10e590466556803b0351045e08b81189723357c37d453799e621520f3c1e70a6d2e3e0ba85de933f0f244cf4b8d8256264a269c4d319d52e0e32d8b829717384459e4b89957229743c085f0943300ec50c43af93c60e1a1d1c3a3075e18621ecc3d900f92e1e2fe84ee8417082c106819a970b25442bb489b91362ad25c1c7750cd92646056899096fb0f241a644cd899a3b1a375c4ef1a3919de33b89ec8c9307ec37545f389de1e8a225c5f30c92112a5bdcde71bf52de67088b77967a38d237bcaad058e1bda5bace4713312dce6ad829496df068c175834c96db13bc68e8d3096d728dc1234b6580720f3c1c54a779572260453b87290bb92d8e28789f096c32ae4381836c96bf07ec2ca82710dd52d764638b3c9637163409b850d0fb611ea2fdc5fb0515133e2868b3a899b133426781a28317280414b4049809202ac0c54217842e2c6a015c03100552d6e50086b896b32594448854696ab01a42e14675815a0b2433a4b53860e03da532c6d30df1252e4a888871295298e5328a6315892d460cf87d58cde1f525a7c98114ea27722c1c5830af51efe3de87be969b20fc42c47738ee61dd40cf40fd81fa0c4c33484b6969724644b54aaf957229745574b478da60d7a4e0c43b1219206e40d867e90ff21fc4e046b18da21ac25a2c303011a241a0abc24f034a18bc0ab4b4390261fda406c80d104221aa5a0ccd71681231e6f98ddd0c76231a5a0c99b168124ae2fa892a968313bc48e899c967f25dc33f445b8256116a58cc5b50b5e19ea0b5c14502d52a1e4f285f0807f1c5c59b402d805a00fa387c70f0895297e2c085851585267658c8a5f150d0aae52f8b190555251658c8a5f12891efe70e87be845f297c58c822e8e7f387439f448b9c3a122a0e8ca5f03a11ebe52f8b190f5d163e52f8b190b1d266e52f899c8bf7297c58c85fa8e47297c58c899a83ef297c0fb44ef963213ba2a0cb1914be1502311cb190e45002e58c800b1a1e3492205c6230815112e311844a967b38747124b159632343242acb191a111b8e70e8e268d6b168c2c685f0807f00fc35a457595721b8c58a85748f931f2442a4033806600aa59dc1370b1a11ea09ec13d0881028e23d80a308fd24ae311871912552ce64c0864a966f18dc50f87448f731ee414a412d955a00ec556812d035314340d44b35825e1b02598c09d00de068a597c8150ee22072596c34f10452ca631581a4963f2ca458f4b2b8a1a0e12594cab715712c8e09b86c0963f19e42d1813704791f1e3e38df28c473c5c2da8f1884ff34dc311415d8666057413f4b1d8e0220643fb46538b162ae42d18653170219e258dc12d0fd12c6667f82091a0125ce6948d3512e52bf62418afd08fd2c4e51b86409623014c0d14b0f94123af2586c88d1126067a514c42d14512c16383864a960710b4574483382fe20ca57fc7bb051528460d1803714212bee192858b09052bbe192838e95d300dc1c84adf864a11e256ec2f102f60b3405685d50585250e17880ad1285217e4b8885e8537297c629813f05352b4e36e819e953b04bc0924a61946e099a51eca3d14bf30b40578c2e947f347469885b09417295c6ff48a589f62292445c8851116067a3bdc7790ef6067a11fc135047d1c3638686b093eb0c843038afd090526b60d1832306f121b6555810110d90f7670383dd1c11252614a8d471ab50ae62b8856b057124b647d8a6c915722ac33e4903955624cc06b8343127121be096847a8bbf052c2ef429590de0a52145c86f05151bee43786fa8e5721bc395422590de0892473c58b088a120a467cab314ba158a455cb690cf522560cd812d105e16e41f74873868622442bb45878b0e178a2ffc5d50bfd21b655580350fa121962da8a528f170534254474f858e20c21b6c36d15711d1e02788728e5b03bc075863715b91c8609a84b109011b7e6a586230c7222aa360c59f047919de287846108f518c61a186b88c4b18c43a345ff92922bbc43645b184e6351a2b2cab512a221f42a341539232054c48543d391f6289a06dce071c12036c1e945598dbe2d1c3424329947e0ca226dc6310ea61d12250cab501ca038434a8696884f1d443aa833687eb1df438d406585e2098c032825c856b1484254429f86262b4c3358346853309b4121429380da120a147c63315a109363a786aa810f0bac213407d84e209ac561407b80fa0004043808500f60fa4559824d156a15ac4488269155602bc396424d956a15ac2b8889104d22aac12683e512a20d0c2ac8a01131e287c4fa850f00510936057828e80fb15ac5558299052601f44c0855900f6)))) (q (q (ReplayFast.packedGroup 6 0x9a62d7839284cf16e419684a6811f110c0478ab504ce22441344267955629ec20682f5009e099c29584f1011e2ad4443893489e313e4024861915d2023c2788ab90a5610ec60283970afa3072574c3bb01e60cbc5e148df826a12c423e408f88862aac206826709f2237c55a8565155602bc17d804f09f214ac57e84b115d2023c44382e891bf18641e785b915f9187609c81370d55138e03980d6881b110c20684f1156a2fec1338aab0d222ae44b484f90c322b3c29583970afa3072206c4f1156a2fec1338aab0d222ae44b484f90c322b3c295840d073215f460e440d956a2fec27c8aab0c320f241e78a370d222ae44b4855d0c3a00c4567852b05de1034199832f11ae026c4988b44881b0eec2be840d094222cc271840111be19e260ecab9138a27942ee4c1b85ae068a3caca370b720cb43ca49c9826e272211dc13504752ba625882eb15d216e260cc4b315f9023e07a808f060d305e097854488c704bc0cd4293852611ea047c08f08c5029623980a50a8913c62ea852b089a061c278408f811e0eea60ac32d0951304e0468908916b0ccc45a83ba982310dc07c4c0f826a0baa278c4f909e12ee640a8bb8965f1a445974c0d81160972605c32f0af930262458742980f0f3430c4c05887602ea140c3c9079e0a02601c1390d5530060b987e103991a0647b819a850f20043404281850e0a022c4c3330b112e7e5cf890897ff0e041c1861e937f0b7c4df4bf18ea61aaa558c333094d099e1a88266953b2ae43be836c950f2ae43be8a5d170129ee0fe8a9c92b32174251446f95721e1c558426795562fc455c826714ea2adc190831b12b21184228846d08de19ec2ee820905ae151451b804714f60124506830717fe066a4accbf104ce0c6c1908ab914ea2adc4ac8a9d18022fc41338ab50d2225a45434c01809e0bec0248a0d0336022c2648101060e28dc16b83690f0e060a5ffc08b099129ee29582090a8a28dc02382d705d62fbc53a84e311be2ad43488a7a950f2ae44e285d692b308242eb436f808e0efa133c44317e22ae455a852b04ce1df452e8aaf136a050c175885f06de1a54349821e86df2a1c05d42678a5602241b7804905f6013c5f88ab9029a0c6c04d8a9d141a066c04584c9060e09b416b893104ce168c3c3867886df2c841908443156a1a444b4855d068602ec1b789590886168c3908a1092b325644f28b1892b3050c508436f8a560dbc55a885f17651a064ac8680956f2ae43be8ab6937f2bd44df4089813202243ca468194b21a023cac14d094503260648068827704a409d879484eb09d44a04bfd83460bac02383c695131a4c5444bfb956a25a4348866091a33ad420d88d086ff0dec1bf8932850f0a1c0d144c3898615325fcc2fb17d92fde3498a01157e1b720dec10503792fd6339831310a22a0c4884bf38cde241a5f8c44d06a217542958187164213c25f7c33310b60f025f6c5af029a09723c5c5af0f1525e62d789789493346c5248b7297d7180432b853697cb17540568be497d3022c07b46c98666241a0a1c143096222f216bc26d05ad1aee36486ba812b022404a83c497cf0c1c30142d7826a1512122c2d704892f960c382f5159507660ec81dd03452e0633c8b810be12f8e6a386fa97c311844f44bd394ae2f4a5efc2df0fa12a065558c430535286670a86e293e7286455646778cee27a2410c67312151d8618987610c1119fe4b38a81104219fa384c4b311cd0a9e4f989ed0e12087a148c2a705212f7644389ec96e3242c5b8890897b71a444a54b9f811a03ca117c7b9173e08ba5ecc6fb055d2d2e32f8b4a858702b41614633903218ca43bcac71bfd1c06214807c84330864035445b8e0221da0bbc17708b51d6e4d481a28eb31d643ad8ac497af197c335868685870b340b782c297ab07dc2fe4bd39bfe2f4670a8b14979f39043e04b97972e38d25e6c59100fe09022c1c5a50b052f2e0408ae28acb2ad44b28564979301140314b939a26346c3138b92978f393472e4b3f95022cfa0f5cce903d633aa57fcd130b1e2bfc1394bc584322f125d1c10302022e8a1efcab512d21a442ae418b83162ad21ecc07d07be0f62140c2eb050225025e2c2fb061d2d6622284ce89a7134c674417582ea2d62575c45d05fe066a30bc7290c2d28ae31787448f2b005c0098aea8e7f112410187948e5700440078a2a855f1cac1574225844a0aba397c72b0e5d102e112872e854f102c15346e38dc61cfa5c6c6e31c752c563718e38850b0a1458a4227844e2c5237dcd610df5215667a8854952702e4549492d925a2ad2248c491157103a655f80e88d7b1c0c35e4b5983fa2e3256ecb59156923961098adc90e721cc55a485f92ca10ec02783be87eb1a441fa47bb802223920b6c45502d900ae055802a8ddf209c42f46c58dde1b1226ac50f09a900ce0bc8032806b00d408081d30086018a145c7bb0515278608089e09787022c0cd420d841a01cc11e4bc180e601aa5dfce5d1c82392a195c32b0d9d212633888488e9f05bc3a744cd899a3b125dec89113d12eee4098bb98ee21fda40dca7d10352ede6a387b897432e8451f43d987b228da14ace411c8d08be117829487870bac0d1832b0785252e4b4894a954f162c17e8aa69153163445443ad87520eb407845758fb615d2085c4ef0c4d03f608580fc976b) (q (ReplayFast.packedGroup 6 0x344c13985fa832302c42db831106320642401c803146d325e55a83430ab92f3e0a68bed04ba16d433e493b979e2ae23e4c50f09fe27c236ac32f0da90586339896902c11f160d287c90cd61f12232cab90b5e1192416c14710590dbe175853106de24ea64ac2eb065a0f025fdcab300fe16445fd40db9be6036c39d4c93912220aa60ecab90f1a30723dccab90f1e175a3d7c7af04e61ee21b4c26d06d132464938e54991f0f241e781a2853304d414c4c8d9122224a08ccaad026e0462645c7071913285c4f44c87815a2aaa632c5a30b1a2e02488c9ff1221248627c892095df0c941c78aef18c9321628784f913e1009e013838c8fbb168c2c585f0865710b401d87dc862f0c5c1954b478ef226145a34c839572260455e4613829a184a4c9c27b070d04f655a889118a104a6094813c8de704bc4c946b18de61ac22e2caab05be1ff42e280ce8b770c6c2dd4c81815e1ab263fcaad0a1a06c419083c9070931f609c86bf023131ee00e835105d60cb429083c487e304e409b83f098f3111442e848098ef06bc4414c758b4616345c0462f8c5e1d4c1864b29955a2ca41694bd78f920c4c5eb81a4969b260c5a64911910e31d2059c66b12322442026c0b30062013263ac6fd16fd0d2e3398a83069531ce1eb84f313e131c655c85ad15721744109857a94db29b43968df31bba282a637c081097519de44886f5143e19da5b0c89711322d82636c981142e27c2635c9eb12fe087a612c6f5142e27c2326c64d1045178e16885e2891b1434287848d15590b4e55686f511b60b4a427c6650006218a26ec313109e1372191c323095e2bf22a1c07f188902e62a180b891e7087c55c47d78b6a168223cc4ff062223ca044c1fb0fe611e43eb82a1155605ec04447d7815e1f5c5554089888613ec2918137147602243f08c2488f331ac2ea80af02f60bd423c4c6b956a1fcc3498ab90d2a0cfc60e4c69839e04cc0d94c39913621f427f803b0c5130ce19181df080930c655c858b088a09a25a9c2f116a5308e2d7844514b524ee49d81a29783143c27c8b7e8d2f24c4483411f823e039407086969127260450a89e8823f224c34a811f17812f3e53a8abd16d219f25e0caab130228544f48b4a88eb11d45e78e5a96972d1458489909593111405cc1a30b7202e223cc2c71591025e04b809d08f1073617d804f039902260a68089012626d42d18c3291a70b6c46948f382e623ca5a0ca3d168125164a2899d1559237e3908b2111bd2cfe3c38b42961714cc2908aec94a32b8c1938386830716340c18ab8881f02342074285850a33a4113822b198a330c5858cea88432acc48d842083e72ab43ab81f2845f08bc49a4a2181ca30c2391c72318450136008804c94070514130806f117911c63918c38814b11c4052413b801e04ea2c1c5831571206e5a58ab28ae7288440d4465957211942b948f794a22ae210cc3eb04310c561a78314850f280c14348b5887622d20ffc1ff17810d761ae88f6904b209459f486390c6394a5f5cbeb09a12af655e8ab89667006c5884adf803a2c42307c5a314ba183c5598b3315bd31962878b7e98c700f406748cf864e233a62fc9ff0dea27b201cc03918bd1f8e3f18aac97f72fec5594c61864e24e24d4c9a91571317e1e7882298bb06e43324c5b8a6627c25a0cb41170d2e065c08ab898b329d4487450795660c942834b019556009460d492b9d963c0c4954597894e2c0425141f580fa165c0fa40b9864602e262bc1370b3e2bd459148639caa218a3efcab3064a1f7a62ac5b915f92fee18c8406822f045c2dc41d383a62fea18ec31d08f9090e100807d048509e618382791191314655a869112de02ea5deca1514ce2ef25bfcb7f13d9313e0578548985f14c40278c2f0da927ce55684ff13e5086603a821895df13e45774c4d811a0c0a18ac32f0629312e19689d491471bf445147e983f6060409787e88f2b14c44178794989314dc32b84d0970f335c5568cc30cae2e1a07dc0fb01ea023421d8a79120d2b561648591040e2b52623ce551ca620144038926988b081c2c880688b1316244844927923e249c5624a058b5e281210bc3cf042d310604a83c90c3130fe50b898113850eee290832f077530f63168e2c84cf099c0d14c3b83460c841bc4ba1955600dc08080d097272e845c94c3998462dca26ec96509b9103e4b2840e93df27bc07d4277868609da016c02d03450d2e4b4834a986f2aac21680310c3d0f6e23b887487b309b41ec83db07c6068a61ac1a305d60cb41e246e9867e1ba40cf46818cc61a02619c4fb06f130c6369845a8b7704dc2dd426984d22ae2617cb27077930b61db8b7f96fe27aa615cab5157e15da29cc2cd0a7130a60cd837d009b25f402646df9a3625cc69b86de97632ec455a4c27955621ec3e84c258b7205ae0d18a3702d5308e51e85f719be14dc68e8541174224d2470caad0de223822c7c08d121508be2c7822e973b022c5ce4c2180e6272260fcc53027e266a452c4430b722292410c96910412c464d98657155926a63c3867c836306c44d48b10983b2ae453a867c97f7078c2e74b45859207ec4a34ae9955601fc16d8af094f7310c5558c53027e2bfa49aca3d0bee337c29b85fd09de2e4c689858f04e61ee2278c4ff124912764ba8674881b0ccc24e408f86a2023a1c9c6911771) (ReplayFast.packedGroup 6 0x354c3978d13034208dc37e8d130ffa20543d38a1f1776348413f8d1d16e606a434686890b7908de3338ab5165e314c3a7826903422ad42058d53157202b439782c90aaa159c3f8803115ba0d0c5d0861f046e237c4bd47f1957202b409f87f08e9f07dc056813f0e9e330c5f58d2104fe347462189448ccf2ad459786671a4220b23f8c2b318a607dc2fb8ab515ba310c1a18cd91892348413f8d1d128a330c01d880f0fe120b65b988279a3a09fa40ac0ad0592344c40a8827151a26344c7818a904f1f7c559856b00f60fac4134815815a1bf468987710ffa0b2440a482792fa20c240acd13153e2acc216807f0b3e0c9440a8ba104aa11842dc8a92902b29e433e469d8592344c37281fb102a1a7455a4815815a1e9c3898cc3147a2faa3d3ccab147a17da3cecbe511ca32ac661822a8d3b18e45978c5303ee17dc624822700161c943938d1f1a52344c40987711886337441c46878ee21ff43338a3d17d6330c04488368ccf32ac51e85f68343068455a42579a5209cc41341a1834208ac1138667034208ac113800b04ae344c68f87250e5e1b7c51e8bea8ccf34a451c82730e5e352c69a8d21147a2faa327c32f07810aae5f28cab155a23920afcab302be245436d425785562ab412b813f034208ac1138b2f18a607dc5f586e51a421cbc13f8d1d18862512155c13f04ae321c0d0822b044e28f45f586e51a421cbc13f8d1d0e0e310c2a4899d1566314c3488b2f17721a1c3ce87ff0f4e1f9c66b85fd09de33a46758adf09a62c443b282eb0cce0aac4b8869d0c9d0aae05d889b110e1434144c3210c31095e0d0822b044e354c20586e5147a2faa0d0c1a1069e2c6c6628cc304ae2ad444d8a3d0bee31246218cd90d2225a405d42579882255409f825719a63484372872f04fe1b7c68e8d13156a2cbc629834f15720a24643889b00761114155882d06fa20545ce4c419882089c51e85f6963731a46a9840b19a6223c3728cc3059a33140568713195628f42fb41a1998a28f42fb822700162c6c0d08cab1a421c9439789730dbe09fc6898d1d156a1dc466287fd16861a445b94c69844e28f42fb4a399a52002c139872692ab089c51e85f6902b0ba44074257902a25546698a391a26002c66a8a391a2609cc6a58c43147a17dc6248cab19b2095c68f8c6899ab33543974c699a5234d251ccab5147a17dc62483f5188633624aacc69156a28e43c3816f0a1a19d409b88f90fc229e4190818308f611842b4895498d32054620cd210dca25cc3974815844e28f42fb46e58016348439242578f0e0d4455a889b0dfa321c1a7803b0d22205412b86310e3e203c4f58883026e0df423086e49473335c142800b1a421c9439789730dbe09fc6898d1d165e2dca0d0ccc302de321c0d041cf8a1a31a20e1ca3911f106866618549156623e455a8cc51986070c0e781a10fc20bac620885f176133763488cd998a604fc0e84b1b947a17dc113800b198633146a9840b0e4a3484655816f19b11fc63f88b1a99b70c1c06c4cd9815a0bc41ac4b3d843e2cf2669ca3d06a600cc6694cd59a3e1c92669c5f7044e002c0068cc317d63484392872f04fe01345c38d1c99a3007400d85b51506099a667c4430a2133363e581a291ef168c2c688f68ab31564556415382a61b6a42cc69314022afc42c4ccb84020b5a26dca2309b6093c0d249ef81ea10ec4f740c9860e03140644cc9864a28a25cec04f1739082e00a800d04163082323c9f90c8d331e55a8335066e151a037c06f0a89026604c847a914f08044534cc1811e2aca370c8050dc132fe381883c948f27945b04889815a27823adcaad063e13fc3ad4683807a00ec34148098c56173a3e5c135146e291a360c7f311111a1e3b887f91011197e32f87cb12321a1a02ac07f0d81008e011805501f109a655c858d088a08041344b3d833e1afc35845918b22175422b857e893b175424e47bd97162cf43e387bc97f72fec55947df956610b43ef4cbd865e25d265dc32f13a932e600a831b1635258e555807f085a0b244b1413185b604c265bc33f1571177e44785df03350ffe53c83ff0cf92d5e26d8b570c4932d616f87fd057932ce19284f908860a4c1bc82eb16050486090811d06192d6e55a898f131a27945ad465185e2148421c85b30ca132c66f9863b0e7532be19081a297f710b45fd4c0d8b6a29e46064cad833606d4039821f0d6a2722389c16f07391c46389871113d5197614485d50cb932ae66b86570f3132a636f8b90924325d449043fb811a0fea653c96f12fd2d065a087a28ac311842da856111ed136644d850f09b2176a648c85715a5317662e886296e7314c555813f0555279e6488e528b0f216c4f34511865a12bc2cb42cf859e172c288858680ef2acc1f580768e731634222857a8e631cc439c87c71bfd2d8e51e85fc8f5b285c3838b628b6316c45b9479999be14da25dc7990f5a12ea652cabf09e6322a564c59f05ad20de409883686af0d5c514464d803a006c2c58ac88c530344314864c960b26045824a5394ea294a179c2e305e62b0a651c1fb05920af20d8c0d10361328655a8a0104dd327e50f889113d932764b28853120d2b161a88920904f34d46a546cb9022209c56246b78d961ada64dc0ad1555119655c821308c932666748ceb0ebe1d94562480990121fda2fdcd290633))) (q (q (ReplayFast.packedGroup 6 0x231226bcac300fa135a3bac52318011d6e1908b7c88fb1204590847c8e9f2bec14987828e7334a413987339a622f8a0fbc1f70a6e215457b8bd48e631e9c66f8855195633145ea472f8cd61bac32b8cc482fb188c0be44d18d0e1a24392897309a107463d381d08e47385c58a471f9c2e2e32371ce170dc51c4e70a8b8c8df72b1c39846f3958e3802372ca570e611a7652b8e00850b0a1468f468d850a3482005c2850015089e1138d1e8d13089c6904687844e002a313c9450c4d19d64a287a28cd7251468e4601947a18022fbca3d0bed07de0fb86008ccf1c0c59e465f86a232ca307c7230f5d0ffe1ff8ab88bbf29342ef45fd98662aca117c723045d16265b885888b9f03bc510457f8de2202c3fd87f689df329c55a44dd8e722ae2269c1fd0de5123608884dc809b0d4c026447989f21232237c8ab157110ae335865e884b004465c42cf88560b3a205c96917e50e4e4428b4c8277060409d43058eea212211bc08d0b0d070e0448ab9046e0c140b781c316b10c1611b8089157202746ee80ad05922f9455a8aad0dfa27fc3fe888717ba228c23087370b9e156401e88ad0f560c140808902846f0e4c11b8c87013a377455a85491566221c4a886b8872708dc1668089190e2ae404e8ddd0fea2ad434888e50a920e4c1598ab3176210ec4f08119088a0c121c9cab9088a1092182c91113fe2f742d785331846099a11bcc43147a17dc1138cd719be31243728aad19862e1c3fe86570de2199c68e8bd9147e2e4c694823707262ad211bcc53027e150210ac305097908462d188be834322bc2ed417d8e4a102a09ec0530eb62dda044c17d0112260404e8ddd027a27fc4c6898f0dea11840568ab5076e08446a98089013a377455a817d130204f46218a3d0bee089c32b8461131e263410a8a3d0bee2ad429b81a119b1085637286f513fe0edc2998511015a0854661850d0afe13441668a3d0bee089c056866703f608dc16d886d199908de3898ab310c22dca10aca3d0bee089c55a8beb0dca08945c8866709de068454042118a6604fc04e8ddd0efa0fd42bf8a0118a6143441c873d0421068647d8a26816b019c2a64089816a2d2c1508215156a05f404e8ddd034202241288ab3046d06860d086950d26087a0d0c13d147a17dc1138cc317d61b9455a8b4b07ea1ff43be8657106e34a40d082af0df628fc54084ee842b2d2c66b8285016a2ad409e813f07ea314c0fb85f719561b941088b730cce2f6455a83f518a607dc2fb8cab0ffa1bc42ea8a3f1a522eec6278ab314ba11ba108ccd7050a07dc2fb8cab0dca195c66184d2816b2ad45a2809d1bba04f40be85fd016a1bc43be87fd131e26344ff8a0110721ccc39e85cf17ba22c45ad40b5815a0b340b7888105860854378816f059a11844c7898d13fe02d441c873d17ba083c10884788bfb05f4230813d015a02746ee85fd0c1e05ec33a460f9302263c4c6888718be1434299857f168917f666b82850cae04fc661822b19561b945a283f518a607dc269457f8efa0fd45008a2513c214440d185b91846296c30a85b50cf1134e5c386671a3a0abc37d8b9318861502268cb910449102e654822486471bd41554237864a10b427c80ad08862e8462a417d827a02b404e8ddd059205f43788ab5055613e411b85d5153a2acc216807f0b3e0c942218293064508de04e8ddd027a05f43788ab505560fd411b813d02fa02746ee86f1143e21fa11bc35108161df40568aaf13ba1ad422682070b6a15fc03d823700b62a340328c7b16a5102e559859f19650c8e19185c2855727fc0d9423786a224820bec991027a02746ee817d169627fc55a81b3910e27aa09ec13d147a13420cbc4610c0d04f609e8d53198a08ac1138aad015a1b941128b910342199c178835902de335c0d980ad05e20d64651877719d206540cb860f046e11842b485f0846f181c4d941b389de28f42fe41a19a4225ca09ec09d1bba24dc662822b044e314c0fb84d10dca2ab409f809d1bba06840b78c43027a2dcc66b8ab30cce347452e82af10361bec26985411725068655682cd023104f65748aac813b068404e81b308161cbc6a98cc50456089c51e84d10cce1f9c09e8b7283670274662822b044e1b9451e84d0813b02741138a3d0bed02760d0800b0366068468982ab1a261a742058d53046e1cbc343868908de02b455c82c90b46297455984f9064a10b403f84430c2a1014149809d0b850aae51c840b0e5e354c12b8d21055628f434642ab95721e7455a86fd0e9e07dc2fb8beb1956330c64f844502de143c59d88f906421f820d9cd1f0e4a102c39786df156a354c12b81b30e3e1fc40fb85f705551c7e6a98ab50dfa28f42fb8beb1956330c64f844502de143c59d81c283672ae438f8ab5059206cc55a8c530d2225bc64b8a3d0bee2fac6558cc302f6314461c87e111f106ce0fb85f717d631246558cc3030e00ec27f8089188633644b78c9718a230e409b81b28e3f28f437e878717d6330c6498c9f131a263c38f8a01168506ce3f081b28fe32ad44488d5318a61a444b786ac8f4f07dc2fb474f956a2244629869112de1ab2346c5f718921a346218cd88d1b0fd455a4689830e0b242ea8c8710611a1e55a8689156a1a1c1fa8d2110591a2655c8b2f18a61e7447281f71a422e1c41346679a42209a11bc69d0816) (ReplayFast.packedGroup 6 0x77644c889715122a2a0a4caad156a03d401080bb0a8e299c5768a67135626bc4d8890f0df2237442c40f5956a00845d3853113aa308c625814d0b5e186c0d18307108a12b407a896511220ed464089e081eb018c21d888480c7013c5d882eb006e018c0ee80f5087210dc1d38ac30866208a07ac9e106de226c6404043934208dc5fc40218fce010c55a83f500861df455a8ab3004210b40a4865301ea110c1a884f9156610b44e540f59302175c10c80f5009a226c3ed84351395052617a80430efa05340a48461088a19f4223804c82930bd46438ab300420c9421680430efa1294298851100320522252ca3f0b7226d430a85030a12101e298804f147e16e42da85a90b6614d42cb4395809a2acc17e8406829313240a4402180862ad461f8020839b02343a34021872a14ac2218ab305de05346438187086219440e681db13c20774010843b086e023442e84a483b714440278a3f0b72068c2da85a90b2e076c29ac33316110e56021877d156a1bf44ff82ab17ba142c4c78a010e7a20720dec3ab072a06f21c6cb7311aa17e44298b8d0521074e4978798828f214c148404395722f9455a80430d2225a43568899112e1dec38d404395662ad40218911085a2ae410c87df07d203d444d81470fb6258409d82ea828f2ad444d891107d20864192842d0dfa162c3fe89cb0a1e04ec175838d12c21a0c17e88170272051c4be8440827704ec40d40f5809e0bec559821912220c9421686fd0b162dfc28781d30a6a272c2028b27070a02f40618c8b01ea299c4574535864a10b42c581d30e9e0dd601b83cf0709074e19284550fb60df45144093974a28c455f404392b2321c55a87fd1572111437e888713fe14d430d85b9008612c42d7814d01260c1c1ba80f908760e5c36380371162074c0314959990e2acc192842d157216bc222853118462754133895b074e27820a4c04f0a620f3c01b895b0202018c1c2837d14e207742848149087210dc1d3895883a307dc49781d0924f2874493476790e21d9a5c6c413170f1e6c20d4b779d4e2dca504c7271c8e1e1439287678f2e0b943d08b0f05223b3c2fc870e8ab32ab433287670ab1215666f885485b30b6475f479b94121e6a5b9ca091d7d1dbe7268e5e8e4f392c3b747259c96397a311c6230e4d1a1e34387248017002c3924b718c461c923d0cf030f411c6678187188e1f3c0c3874ac59e0a1e82446cf050e31214e782870e82cb1ab40b286b88f9732440cf470580321f2a2e7c7790b9d1b2648987048d63223442941cf82de073a313c0eb01de1ac22a0c4431589141633585408863173421841e58a0a0792269c66b0c4d112622484d2891b0424246404d801a0132335c6010cd5129636484a496d72adc5d385b5147d28f66298cc303ee310c51e4b658202010c4f74201840216345b54a3f8a6228fa481c383126514de162885c83a3074429b48c589161daa3b4c50d12051d9e33287670ed10176045805d06051b262da86c90b2d214e4b28853118913de0a68bc488bf117c65d819a888f111c417888f18190d5e1928356886313dc2cc84310bc51dd60218774906f310c60f427584ea0baa38fc713106e1c7a01ac3cf00692d4e5b18738967b163459e8c3a969b1c1c5dd4b438b1a237a59ec58d0e41073e166803b039d2cbe0da8abe9637117440d417182e200aa58ac03b085a0c941958b2716552c2646489ee95fb2a0c338858695ef2ad434987a28217042c4a249558f7a38d23b0ccdf0ec11ce6694895480af1e9c3d78ac703ae330c3358738804f015c0134639958e18e45f14ac78dd61ce253fce2d17a1295e5c5871e94931bf44ff89ec8aeb2ae42c58574947f050c1334a3d928a19ac69847698ed21992203c81b00eb2acc2168075080d28e643b899c8e47379439149558dd62552513c6eb02151da63b489e68e67346c39947238de61c8a2acc6c30ab1288631d8bd290df1154437440795660c942c584068b9f1afc2e7406584260192407c80f033527ce1a186c693bb28dc498421796ca22ac10b44ed88c21c2c27689e88fef16e43fb43fb86260fea4e9cd2904e62e624cec63b17a125c61398a4892ab34c44a2c273129121a631588688b4b16ac2d28ac2926f1b14189492188762782481c325072123b62908cce91c31c844d6426385f2204c13148af913610ec35648ab91360d0c35c4885990e29c234ecde50d391d66028875891032ab43fe88e0843b08744ba4611800e1842151cde70545130e5098a7e83cb079426142bd85822c2415e41ab955623240568c2682e72ab40b984ff035521fe3008cab1989212632b8bd50be508fe729886307ee09b411f473199ae1cc2391cbd10e4620de3e38dfa906328dc530808d0d2d20b62248510905738ac4768e2c8993022c027830701521322413cab50d222b3a40dc04d033520565c58bb711850a261e4828883db10a40f6438b87920c841c5480b84f615da271caab0592138a3fdc21f105517061ec85c08fef110c57e46018c0214dc42a8af716c51fd629e8c3a82af22ec0ab45a78b4e16b44a047f185d61f8601b88228ec314dc49781f682c71164197816280cf27cc03389d28eb3013c3a04705922e1d643b046338e0a18ca3d7c68912e516462d782010b211eae5b185f28f472ad44b286ac8f3b023433882f1042609723c1ca2310b6)) (q (ReplayFast.packedGroup 6 0xa63a8874c800f00d455a896900860ed419a800701de03b444b898310ae139c15b8c2a800f00d410982ef000e02343398bec800f00d455a89690086241c00380eb036a1a2c5d686ad04f6226c0658021009a084c2ff83350fb6044c28789910b1a00a44be4113984a2692003c0430042032c55a803512d20ed4177819f036e001c01d81130a71001e01a8021156a25a4021813b042617fc1da8335151613cc2c38907066612dc48989170b9617440a189910392072c0e28a4b0dde226c43583c1000e0f642d38260856f237456941cf8076044a014c31b0051050e0cf86bf07ae13cc3238c7303aa284c0e7413b80420bbc0568ca2822714341d740cb808600d455a89691761010e010853b15660084177858b0822013421683250086143c1ba811307d20fac4be813b0fb61d3c175840501960e12089cab3064a162c03a84090fb61d3a021c043009a2acc3ef85670fd20bf2065c0bd01960d22021cab3064a0084026858b042617fc1778aad006a2ad44b4833500860adc0a18aa705fa0e540c48a7500ea1024000834f08a6191c4f88acd07861f641988a130e0603ac2d68c590d7626e448f86110225104601082ef155a00d455a8969066a221c4ff84110cc202bc1ac43c395660c940268ab50302241417e839511362afc22983c28823061c0c48b7e87870cc420543b58d1e10ba1d7c0af016216dc2ae837d0636264a19ac0ad00420cd41d78b1705920e721d7c335009a11142e585d10a62060414e82b10c36117c08b80730c050e361f08df2866b081c0568021129d08de47d866084373954438414384260bbc55982b70086061417e80750ae904ce32a821e82372ad434587a28227105409940438302086c15b403580420bd4056803505920d2201ac0210a762ab401a82370baa2ad40c482c30302050c08d80431122225c44c81dd028618b4720863b1bba02740108d5318a614ec66181f70f4e1ebc5c886e51be6282c50c87431cca3a8c3c28d29027e28f47518ddd1cca175476b8de516ba1c7c43882e502263a9c4cc8e471c6a38ac10c8b1a83ab254c4038a968087008429d8aad006a08dc2ea8ab503120b0c6ee809d1aa6314c66181f70f4e046c3d78b910dca34a431d81850302050c7328ed70c5a390409f8ea3008616d453a838d1c56122c3a1878503aa2ab450a8aed134107566f98a0b17a221c417281131d4e26647238e35147a2d72021c0210a7608dc2ea8189006a2dfc287811b030a06042e88b17039a013c0568043066a05b40ea810102060ebc21d8b9d06fa206c3ed88b506360f0c28e8a5f05250ebe58b8035068e02345fc438d85fa08642484335804214ec55682370baa062401a8b7f1d4639940a1862d1c8218ec55a82c31bba02746a98c53198607dc3d3811b0f5e2e443728df3141628643a1878513f227f428781850302172c2e8804f015a04fc48b833508760cdc5ce89e1000e0ed219acaad0baa3a8c6298cc303ee1e9c3d78b911a522ad41618ddd1cca3b5c3638a3d0a4a2d743918e3510e2391c17289991d4e044c4c08a1713d1010e55a8aad142a2bb4021411b804214ec5568035046e175455a8189058606140c08143097e2a0c1c6850f0236226c55f81b5060a19c440d87db127e0c6c20b89068237008429d8aad071a27e42878237006a050c54184bf030a060402782f5015a0ebc08d80210a762ab401a82370baa2ad40c482c3015a0bd40a1804f071a27e41d7850f15060a740c281810b96174419a88fd0d8e09ec5d0844516790cd65b289ef020e040c19a843b173a0ed219ac91715062ad4363890700c61ec419a411b82da07544288857020e0404215811b08762e741be881b0fb60c6c1e184110661046e05d83470ce21edc3d9819f02362b5a20bc61906620bac208c55505250ed61be881b0fb60c6c1e18619052616044a043af95062ad44b2885b0b8e161c36389ef00c6245c3d88107066b130c19a83670dc10e360108237156a00d40a18a830a762ab425f85d503122dfc55f83050ce224fc48389a518490b0e4ff8887185908de01082f5015a0d820eeca5d13021c0c52941d585ea29c407b843b0b1d073e0e78aac806b008405682f505920d240c281810069073e304880506ce1a1201ac4450a62144461180348167216c4b280b2839b02b421b810514e105c60b88b7c82670c942c58513083a000c09941718822105c561416d921e242421d81cc82872acc01082f5015a1f7c1f483eb12fa0b241a4413395761d3a089cea3071903d63c2876680c71ecc3da8906806b132422f4021806a00840474035956a008401a89690d2202ec44d83df04f62f6c0318035156a25a434880bb112e22643bd871a80c72ab4286803b059a1f8c0998c870c5100d6010803515722a7455b8a8706e6263423085b5029a21145b581430a6222f4080857d095a062c031843b111100d607a81d50a1a00d4089889b0512073c0d1411381ea2ad40ee81d502e200ec286804f02da0bec11b843b01e6022c1be819b00020c6c1d78a17022508de55a80bb14ce322a0eacab5004207741c9872d14ce075432541dd81ea00845d38035147e05242a8854f0585052628687f481eb2ad407a8965009e0bec21d80f3011630bc196832f190e119c09d830681eb2ad40108aad01ea05240ee8213046e02345fc4237913208b455f84f30b9d) (ReplayFast.packedGroup 6 0x1c62263cecf1119104e7678412898b3b3c01444c39d523ae2260cea70f9912de6f386f288973b5c22544ab9dae2b12252ced70f41128e76b8642892b286439344938dc61c9a245c48b0e4d124650c8742890f1b8c3b5427f8dd609fa240c7bd1c6d11d65c58e3688a7318c555410b88a6042a1c9c771072507360e68ab8887b25ac21e41cb83962ad2233ca6710b1117e00e870486f70dec50843e38baa0f8a168c2d115710ed61da8ab4841f083c5c7400992ee00220eac9fd03a9114e0e8872e82eb00cc0ba819a886b287433f43e9864a162c286886f00660bf21f1c457086907c628d83e307d107ae6748ceb03d607c218fc2eb0ed105c618f8170888f25d42a044418066177a0d5cab914ba1ddc0d5443d94a21b6210dc8ff1c82086a0e8c1d1038910d61a884f0885f13ec2218924883b006c3ba44179572087c07a44158cd634c20a1ceb508361e5c0a14409933230f42044411956618242084215956611142d7821487272a0c36b88130f890d9e1c980dd06cd104653186cc88131f0c23a4295852a1dba087c58d021e133a203c4c1098e2b0a1a6c33306990ffe097820308810fce00c836e87d312ac281887487b30cbc1a783c0878732540d143af94f220821cec4f90fed0e6e2dc8c1503450cd63948aa48663344c66184d306610b2e16588cc86632524139410d9d8a3b1c26284cd09960434198422997de241a087ccaf026a18f423e40b78a1a16342228137090210942e885cb066a05d41148045016e043c60843959342269420543839a5209cc1218bb686f713e41a8832107920e3a1b3c4f30c950b0e37a82c28047011401183be80430b9401040f187620eac078435f887a2ae219ac4450b1a0522198c10f15850b661bd838108f5090e66b824285ab22ac1c242d193021ee46458c1d157d0ade18d85de8563167c305429d8e0e27dc5078bdc84c3124c24a8480812f025c3ad425d8fa60f7212acbe304e5090e5568cc30cae1eaa119c8151c6908a6255885d05aa090a0edca1f0dea2d5a0e9ca230dae0fca0e7c18d0891050e751841b0285073610f83fe80af3b3c02b41c99d520b62085c945021624742694021961e00820e2c5f710fd06ae55c8a790cf106263468972830f32fc09940219d9e3a9c75c8056800f0084003816f05de02b41ac40578f3624aa003c00700ae118455c846f05de0534026844682db0f3c58141439d4e3b3c46887190bea1c3c14840f5957229e423740578042015c4c8400994e6002205acc53027e134a02bc007038a2a7c3168ab91c8206ac0c08cc3156a071c1b985310a2206244c680b500ae006402383cf01ea0d0c5d684c912fa0df432740f5803200dc1e7882311360df40e584c880af001c55c80890c76390454f862d06e606244c680b51be61cec7518e65038e14c42888021030a29740a1814d08363ad46ee81871dae2c1c6a9861301ea16d44da82b10f022afc0998c5315022c44621813f03ee16e402b87390946282c5ae8333065e2864389816d12fa28245ce8e350876149436340f5800e071c2988ab90042184c2d985a9136a1e0409981cd015a251c2dc883b05a221ec4a08abb03b6153205acea31cca001c0e385310a22106c75a8ab90112377401081871dae354c05a892d188638ac6298a811622180409f80570e721b94391848b01e906260038a9f0a62061455c8a5d02860534583846f163215f412e832f011625f205ac007038e05342988511064a2ae42168b0703122244056892d016a14c428489870a0622dc2038b6512b627841d3857c816b0dd40e481a30b72166425183ef080e0e6c05a41c986ea0de20e3cab9130224ea0e2cab3064a001c55c842d160e062405682c90b3e01fc01282550b722a4c23e87a90f2608cc11489310cf106ae55689ff03122ad44438187000e2ae45bf89ed0a660aac4c7850b03562544480814d039e2ecc21d89e1173a16e40e9897c83572ad40038ab91c822ab44ff80210312221c0c38b7f08363ad44f685331d460aac4c7850b038e3b5c661822b1aa638b40e48df30a2239940e58c4318a60a6c300813f16221a24335868704fe2e441578cb109160714010800703122c1c0c38aad15722ad44ff888716fe2acc155850b131e072c0568ca3053a07343bb8a790b4202b42168325174228fc1bc85b30b5214241c185030355071639c8a390e4e1e143cb87a105221c3c5078a1d0bf2071457341d3865e128a0e7c8fb1295072e47d8ace83932ab40c3848681eb1d0c07a41c5955a311c4f385590eda20220cfc70f0521050e55c8209111e302c33c413b8b0a178a08bc96917e902ce54180b2822724cc4de40cb822e1f42021c0ad073900d60e9860080533b5c2fc4007806a008402180cb05de2ad44b48007155a14e4556812d039d001e0108ab5042617fc19a8007112e260c50b8aec800f001c01080350086032c55a833512d2084c2ff802901d61a2c5d686ad04f6226c54185b505de04ec2878289015a0b240a08112827730944d04029866a001c2da803500422ad402182130bfe0bbc01480350042032c55a89690086084c2ff83b5033e06dc19a800714d629f407e82ef0276073c29c413b92262454279819f028621ac1b386d310220d7c56b87910d361b82014c4b70bca25a41da84f307ae191c5358a7d142e1a9434f86a700521832089cba10345))))) (q (q (q (ReplayFast.packedGroup 6 0x314c6a98cc50456335c5a58ab316c62154268868d12e62e4437d850d00762ad43168ea31a5238ac7328891143e259433f8be10d8e310c6ee83430e46034446281050f0a390443882e50a9a26647238567051633a458881eb032a0c84051410d9be618ec51c88c50f0a3904134810d15721232086cc43051500fe7328e41156618b401f863b1c56354c029800719ae2d2c0dc85f5038a25cc5c88df3156a25a40d386570e722d8c66182cd0aa22ec46ee8a0b17a221c41728ab90b96174475185f709a232c46048785015a0bc41a4819d033204343cd84ab0522214c2628b0f1d6a1114178850d042610942c6817504c20c3a2a8c997157100fe0038b4b034e354c029803f0373069c003865700a6354c66b8c530e621ce46218c1e821b04341ab84cc834f390455980531c562d2c003862d1d46354c7328ab519ae154437a8ab50c5a3a8c6a98ab91cca335c4488a1f12ca19fc0568c9f038a111436389e91bba143c3468973068602745c886fb0e463024438878505ca15344cc8e470ace06e41da811b09e6069a0dccc43143e1bd432b862d1d4634a46a98ab9156a335c629813f05e20a2c66182cd00762e841a480d1033a13340598eb5134e181c42d862503720c1a2a8cdf30c7615544b48bb10bee07142fa8ddd09a225cc461873b17222de451c85508aab18b455c8e6519ae314c05687a70e62139c26889730e762e446048a390f0a21c4172854d1332391c5bc88c31bba097c2d745519c8e2664123438d93fe18f41c644bd888a237a01fc657156a335c448896f038a02ec39c8b6319861a8c01f42479c8e3a8c245876f0f0a15420d3ceb50836161a04bcd290c362512031ce650e7628e425e405380c62ab4286812d00760b3455c8207023216342128137149a16dc0d3807309c6091c0298a37095e0cb404b44bd891621c42c2448d99d21114056850d059a0bc457c834884d32acc3168ea31c56399425b8bd110e20b942a6899904d2391a1c6c4bd156509a62b38b791bba1a245bd403f8dea00fa12fc38d1569018e5598ab50c5a18ec5a580070dea195c7158d531cca335c7518b4500c63ad420d855512d22ec40e28ddd013a390412f85f504d1097e5c886e518121e143cb84ab0522214c2628b0f05ca21c45e88a0b14da37cc34c81db091a097c5eb45559d6a2acc3168e2b1c82310c26d438d910e2ec4490841084d32ae4222827f04d22d8c2aa899119860e340a444db99ae314c39885f909ce106c55c84451d4604fc32b8d53183e09fc5c88225016611c4661850d13222cf41c6c199021304041ab40b39cca1bec1c6406395723a8c559862d16962ad400380ad027e18ec37a86571c56354c7328cd70586190c0848ddd0d1a314c621809d133609fc5c886e5088a39040318c091be61e145058bd110e20b942a689991c8e2de44618471198600ec019820f0a1a10940cd8b3d0202138a031c96510b602cc246806309b5085637a8ab313fe254431588e90429042650b86f5103e04243238ad10c5e1a6c5eb438d98121e143cb84ab0522214c2628b0f05ca21c4391838d147100fe01f8c9e871b0e346ee46438dae285c37a865719ae1cc43cc8c530456190c28b8cc30e2e27c22c2c7850b090d5e01b83cf17910d5627c835706560d5432e41579506207c4b4810902ad093655686c304991ade4da86a68c97160431f44118dea27fc222884d0d6e27b208ac115100a1042315caad0c561d4c433864a8db32f542f44341859207ec1a0845f060d1aee44486a68d6f14cc353468f89e22de434746a794b6099a352c41b1d6a1c8c462878507f60b9472088708d1f0a542cc40b9820202e2344c67f1be5192e3258aac8acb15946f94237956a25a411b467f956a259443e89510d8d194e41c8653138519ae41c83230ca71a4c327c695043d1056629873119ae307c20a891d16d9192e3158bf0897b254425e425f903e097a323c6f5142e14ea321cb83051e13ca31ec8691559186e3988cd7155a330c32b8bd516d9185617286138c5a2f1a19fc11f067d184645888a10d8d182e42e8596896712c425986b7109d18262278833025117fe75188b880170a1400545f98d1a002a2fac0350d19139e273868c8bd3289c4a242338466391a295c871052a18b4295457392ce15ca2e7ca651949045e52b8ddd0f7e120408b45ad90e216622d3c6d7142e2a0c38488ee8afb1e6c5bb857c8b43226c5e045858f2e0b942c245998f0a163e17283fa8b0f1e6c2c2cb0f0afb12ac26288530521067e5bb8b870836067a2baca570c75044652b8495028e1e1471687970c5a0442220c213186211741f58440822f0a5417284951c8e1e1420481168acf0a8c4aa45599d4615322a8c2e50a99121e316848687f72c3c3cd819e837306e41fd85af00c915365bb8b8709561534148419f894a13140cf454f93e227b444c84f28a9b214c262841a822f1e6c5bb81168a7717a45a4824e8a7320643bd881c8a6b390472345139d961e7c0148512828f295c5bc84f1052a051a295ce2d16f1146e19685788a27112c251829089a73b2c26944f19c82124a12aca2704a9051e3c282e5028d044643884ab05ca0444148410b9a26042a0a3cb0f0f36045e26384c5028d044658784c510a504260848111022d00d62fb80350389139e39887a70ec100a6768802889a73b442fa44cb9d9e) (q (ReplayFast.packedGroup 6 0xacc19c84b500b2250459685de80bf00fc383805d156a285c55c844502462d1c0d38ab5007e017402f82f115661c1c0ab8c87157216bc10981b5045a02343ce814b01ee019424c837d0339069e2a78abf0a1e30144448b3c833b040461a419986fa023414480f700ca0c1a091c6950d26299c2e740e981ce269c319405d807e2acc55c845704262ad42ea88e5155a048c17885af0af60cec06580e90b0215040cc865106a213e41788ab514ce29942338a01064e000430c844704ea01720ccc29703320514258830f197a0ad20ccc35109f20a243c4837a82cf2ad40b386b882f32ab401d82cd000e285c3838ab50d2a1a4c3f787f314ce0d9c2a78ca50f92322c369870d11361d2409c82890b7e079c0d1417580761434144832105a9059e1a1856e82af2ad45de829682772ad4348896d12d21f543bc83b5145d048e55a89c714ce1cb2074c007007e1bc44098ab3156a285c5198221024601440ab831315060e4c14f885105e210ec5cf40cb886614242e5813a80bf204c3b8881d0d261a5425f8ca4807f03a4694803f1696354c0038cd71d46032c5568cc30cae1bd4115879909a21a344b98b9100be3ad420d8e4102ea059c55a896919ae330c1158aad0cae1e6437a89ff0c222ec431e824d1c5a2d8c3328b6d128a02ca0b3cab9184618ec66b822b0f321a344b98b9109a23774372844508363ad42c583251d4610b47328ab50236143c64f8df31416059c0884175957203a401f805f1c82106c2d7800719363ad46a98cd71696032c661822b155a195c3cc868d12e62e442688ea31a523994629813f012e1bec0868ddd0d3a18ec08882a318860a2a0b3cb531185046e1ba8c3a821b0bc455686f5156a221c4ff8411020227841ab843b0eae1844354405f956a2d2c55c803f085a032c55686f5142e028c02f8969021a226c10c81170a1e32142a78394822f162c4e58cc90fb5043650b8aed1306261447d86ac80bf2ae45a285cb0ba22d2c01f842d064a001c07480cb155a1bd455a80a3021a354c66b8cc30456195c3cc868d12e62e442688ddd0dca18ec7518d291cca314c09f82f10432025c72084cd0d3a045c056842d064a1bd4051810d0b16224402f844517820d24241829313961d3c16281a3037a101a08bcdf31186045c621828a821b256c2d0837480bf028c37a858b064a224433b84451782017c1be89ca820f143419282ff06fa1da41e482eb036213b414940cb8a1a2ae4167803b059a162c1928c9b088a239c63880ca81ff16bc22285b918461a9c50282eb0a660df40cd83b712c103a601f842d157203a4556812d059a00ec22e864d0b6e2ab42868aeb02f206c2074c007007e2ad45a580ff020e046c64d8ab9088a0434074863b085a354c0b385330329059e55a811b1d6a106c66b8cc3045632ac2fc8df31c821bd440f8e2d1d462ae4732816102ea059c66b8cc3045632ac346865716c609fa0b3cb91044a32c460487850f2e12ac1488853098a2c3c172887117a2282c0b38ddc832b14441a0416793fe0eda0b0c7531455046e37a881f142e1b5c541834b0c8e18bc147877302c21f12086c03f15720c942868445167503a60038b4b01fe1bd440f8a1f035218dc59b88d90c6e287c55a88910ce610d437a8c9f023627f438a80e9193a1ac42bb8a6f02cd03fe01f80ff155a0ac207fc00718a602b409f81071c5a00fc55c8b4b1aa6335c32b8e41021a065466180ff1aa6001c66b8c530e6217e432b84e7156a2ae45a5803f020e06546618bd504fe2e44112810d196237cc31d8e410dea04fc7168325085a399450b86d7034e226c443895b1bba282c6218bd108e2230c5bc8e47048e26640cc8863162e06720d3cab9007e111437a80ad0b160c9421682070592117c03f85c300362f041bc40ff81fe310c23840ff9572106c75a8cd718a61cc42fc865709ce330c5ea827f172208946f9863b1d46018c0ba80ff109e308a0cec2c908bd066655c8445015a081c1b084dd0596160c17c82f705ce125c247849b0eb2250457d83bd086e2aea086c007169600fc0838e41015a38b455c81db032a06640038ab9007e2ad45a5889112ca2bf4222810d09e618d40e9878307a2119422288910dea02b42c58325085a17441618c9f17822bbc55083b107562e8c24f41999d6a05d462184da821b287c192810c832b162c192842d0076143443783e9088a01d4149837d063d05d622286f50966199462e8afb006e04042878bdf0471043623c85a6820f00fc08680ad1572162c216821905920d0403f8963146a2e8400284530fb6041c21582d30a1e2382086c03f157200ec16680ad0a1a162c22280b90fa1028e443884c80a7335c5568cc30cae2d8c39c403f9572014c6a9800719ae00fc5568cc5059a14341158b6310aa028c39c8b33084a046409b858d149a01cc10086fe81473a8c7328ab30c5a38ac6a9803f198a08ac029800719ae2d2c5b1885509a21a344b98b910df604346f98a39118a1e1431d80a3156a25a45d88ddd11862de45e382e50a9a26647208e46821b2ae401f8aad01462ad4448850d007604b405685770686109437b880e8147354c01f8cc50456014c0038cd716962acc5b1885509a21a344b98b910df62ab43168ea31a5238ac7328c53027e043400380ad007e2ab41668ab900a60bc41a4870b0426251c2e585d1027e) (ReplayFast.packedGroup 6 0x259c5078114832b39943524155971216f4191815482f3399407a813d02ab37746f98723118623145bc8785178e163a0a5c4430a422ad452d86a713c210ec1748bb306f5025e04b82b081d32c54216803b0a1a0c9407440f5956a221c4b4897f156a221c2bb8133034103a655a8887059a0c8c62f84610a6614fc28880ad10f1025e55a81c708360c9431d842d1d6a00fc6a980891cca001c66b8aad1986195c0748ea3027e03d4003803f0112354c31d81c7083603a409f8aad1d46335c661822b0cae1e64192842d1d6a39943bb877f0f0234a40c48b91012e335c11586570f321ddc0c48b91156a1e0437a8ea3038e3ad4732813d026637cc65883231bba2d8c50587391186295c278878507f60b94720852a812f314c04b86fb0296335c11586570f3206245c88ab5157e34a437a841b1d6a399450f896504460f8464f85bd17c2310c6ee850f148a0a2c34e83a306ea0a8c2dc85750b2e1a3c292895c829737cc43b817881eb06646f9873b02962ad45568ea319ae330c11586570f321a340e38eb51cca03d44c6898f026608dc47d883d0cde37747168b6304fe2e445058bd10d1e230c0aa873881eb2ad45568ea319ae330c11586570f32071c75a8e65064603d41b68ddd031238b45c88a0b17a21a3c4618b630e71052e629814b08c206a40d58e2d034e06540ce41a99aa6001c556865719ae330c11587990d1a314c5ea827f172218ec01f80890e7604fc75181c71d6a3994694809710ee05e20cac0ad027e195c6218471118637744438c5f0a6606520d3c22b0f321a345ea827f172221dc6218470833b2f4434741998dea2ad450f889107c2327c5f0850f07460dd4353821106f105e6720815b16f6310c145415b94ae13c4295859882ab12ec47a414b955a195c66b8cc304561e643468bd504fe2e4475181c71d6a0c8c07a836d1bba025c7168a0b118628e4347413d956a287c44884ef026627a2074caad064a071c1a8852109f2110c0b6813d05e219440568351064a13e40b684430862148437a842d007e08245b482bd05be0b1432f86a70b72164c58c83ef1282276c09c80e8827b197c3eb86a6827726344c789e5039501463598351027a034201fc03f00a21c1c55c845d015a10b42c58445042608642d784651862110415982a1155a00ac3fe819b029604a41928ba10b720e6c0d18a93164a2df41fb8452824716e450240e98d060e4202fc04b0e5501765568cc310910146028803f156a017c072869101de14e455c8aad007603ac3bc8b1d05be321c02e8c230a1a03a444d88870c520d0c1ef40e9956a1a444b480ba80bf2acc01f8051156a1a4402f8899112e2d4202fcab512d202ea028c05d1572014402f8533143e0196556803305e202b42d78445025a14443538c23060e0f3c02280f707b22f0a02fc051155a00ec5598ab500be0bc4056805d007e2ae4003812d0a1a03a4611803305d6019444d88870c320e2c18d830717d2066a032c2eb0e0e2ad44f4815500ca1fbc3a4812303de0422091c50d088a2cf2074c051155a14340968ab3156a017401f8ab9184600cc17580e91136221c55f8619036a0ada074cc2305d600cc06582f1015a2ad403284450b5e2804000819b011603dc4db81050206052432586a680cb1cb460281751112068a028cab9088a00fc091877915662ad417880ad00ba2ae42d7821300a2226c443889118460bac032853313be30d41e286f90d8a000c4f083330bca0c4c4e04065956618b46f9803f038618ec39d8e2b00ba39046048ddd08361ff4003865700be314c398813f1d6a399466b8ea30f0a1e5c255829110a6131458782e510e22f445058065024600fc38387ef1886001c32b8c530e62335c2738c1f04fe04fc56386390da214143a48cc30eae0d7c15988f880cb2d340c48ac71886266a028cab902461afc01f87fd156a02b402e85af0e0e01442998c230a221a9c18389e102120ba43ab806517521a12028c03f00be1c1c0748007007e048c55a805f15da055420f870713da27e45598ab901960754056805d0b5e1fbc3a0805100ca0d0c21482e90a8e03e419b89b70206070431f86a682472ae42228ab3156a017c17880ad00ba2ae42d7803f027614cc61185110d4e097c1758307006e278407b808d011608b455f82e90246208a09dc03f1566017455c80cb0ffa2ad402f82f1015a16bc3838213027600fc559805d1572032c55a805f015a16bc3838a01174a27b4576850f02b601941a1842905d2308c44486a7187614bc28c85810ac621ec464860482772d3450182eb01d2226444b8abf0ef608b441c808d04c603dc080810502060c1c353863f065a0c842bc412386fa0e9c3e740e9957227b4602850f11122cf2032c50f157202b41648ba11679017e55c85d50b5e0fb202ec007007e1c1c55a8ab3142e0174643857300be1a4409d83df12d21f5407487fd16ce1fe43ff83430176153c65284f3155a171444d850f0da61c3401d80810a2e1e94364843c80bf00fc02f8aad059a019407280eb01de1de4369898508b631f4159835e80cb2ae42228ab3007e2ad402e805f02f21cb4556803300760b341788c87157216bc10980cb00ca017c556850d025a2acc01f8ab500ba05e439682f1190e2ae42d781b5045a2a240cc4065957e301435c888906860524068861f0b0204140818c7f0c7e))) (q (q (ReplayFast.packedGroup 6 0xfc55a83f518a604fc31d8e2d156610b43be80ad020e0c940cc8df3021a02246588ea31a523994720848b0f0a025c17288710a56394c72a8929124604b4556888113fe2ca2096cddd1186310c307410d97aa08ac3cc868d04fe2b1c6948a391886183a083cab5020e2acc52e8a47136a052a083c52106a2110c27c83250cbe05b42d186b681a30bc42d784f908ae17540568acb039e229c59e818f00f600dc08084e30335014e10c859100f61272004c03f156a014c06880091136221c44c8897065607745594009821a04b4004803f00a6041c1098a5d01a20b3450b898114a623943c089e914961c2c00085b705e20b02086c009007e014c0688a17130223945764107956a00fc004805301a22acc28683250b1621bc086842d00760b3450b80ad020d043650b8981187e2bb4216819106a90346029803f156a285c4c08aad0dea321421f8c3f0012034444d8899112e2afc0ee81b5156610b408b40d1807e014c5568a1713022d2c576405380a600cc166803f156a03442168ab314ba0d0c56c80ad001204ec2878445021a226c4438899112e081c4ec818705121c0c5468865140605245da410d8012111401f8ab501a210b4559805310160ba4086413b8276226c029850d156a221c144803f0012061c2228897113200cc16680d1085a2acc52e834315b202b42d78bb514b605262ef8557060e0c2c0da8ae30d7a052448c852c827700fc55a80d1085a2acc029813b0012202c2ed82e908c204360568bb511120622029ceb508363a8c73280d1085a2acc316863b007e022455a8343044637cc39d8e2b1aa6001c66b8cc304562ab432b87990d1a2d8c13f8b91021a27fc6ee8a0b17a223143c287970a1e002409d813d13b22a34029413d888a16bc52d842d15662b6440582e91112068c3538123071504360038ab501a210b455686f5007e2acc52e841b001211147518d5319ae330c11586570f321a345b1827f172218ec0448343044637cc39d862d1c5604ec75a8e650b5e04344438899112e37745058bd1118a1e143cb805314f2185c54a865b0ce20c14180827d127e241c423828302b9014e1118df319ae330c1158aad0cae1e643468b6304fe2e446ee8a0b17a218b475a8e6500a6230c5bc8bc705ca2c3c26284a30522112c76588b90a6a2662086c42d1566202c4f682e90a661aea068c10d00760b340568009007e032c2228ba101a2040c08281490aae154c2c0855b108618fc17b826714be25040f2410d821a143c004803f156a2ab44ff844502f2297409e889b1132225c10389d905121c0c546886514060bac0d3413d821a2ab44ff80090a1e06a40868aad13fe377401f80891aa6001c66b8cc30456195c3cc868d156a00240bc8b6304fe2e44372862d0836111475186f50c7604ec75a8e6512d2195409e897f1be604cc54a8a0b1616014c28888c314ae121c3c2879703262f1c1728b0f098a128c148844b1d9622e44cc8e411c8d06a622285af14b60bac0d081230512069e4de882282470bc422280ad075a0ea4045888902460df20d0c5af088a032c056818d0d4e278421c8437074e2e8429b84a6832702b45bc83411c5505e64ff8178821b002401f810d156a221c44d80ad03262ed42ab8569007205220cacba11869064e00485af156a043444c8887113600fc55686f5088a061c52d818d05d61b9c4b08823043e00dc0da85b9140a066a0c6c5af088a296c3f886a6821b00fc09d85db131e26340e5803f0276176c23080ad001204341668bb517420622086c13b0bb6118400485af14b60bac06580ad155a043437a89ed0a661a9c01b89e11742208c21c8437074e0b1430541898aae05220bccab3064a162c21684450a1e0dd414989ac827700242ea803f06a2061c2a0818d0b6e05e40c489e5027616bc0a541898012175401f8351030e111c0da8541031a16dc10e817907c62ab437a8457156a2a342d7821911da296c178808b060e32d418780f7042a053c1bb8c2b06860dea0c3c07b06361eea0bcc00900eb2acc22e85d5088e0fac03a415598121c8c07ac78510e203d208ac78501eb0b9404bceb508360fea004c03f1d46354c04b8ab30356001c66b800918a61cc40c48b91027e05540e3841b1a5218b47158eb50112399462180f5082a37742d8867f0df637cc51c88c50f0a0fec1728e4110e103d666b8c530e6206245c880890dca04fc0e38d291cca310c20a85b10d49038e66b8c530e6206245c8862d1cca2ad45058bd1118a1e141fd82e504362f1c3638b791886254c4a688c3183e326439c4009812e2acc01f8ab50caa00244c68186801300fc04b8115059a00ec751800702aa03d46ee80891aa62ad455981ab19ae07140c48b910dca00244b481c708360dcc7158eb508de2e240fd8b610bb629a4615880b15c2064c4a680d1193205e44fc871710d61b2c357823501c62a620bcc189172203d431d862d198a31fc5b1870b0e7205e20aac1150a1a00ec166803f156a025c5598a5d038e291c0aa844306a22ad44b4813b170a202c5708b1914b618a20aac0ad1286052c10488be822b00fc044800719ae330c1158aad0cae1e6455a8097156606ac0c48b631a522db431c8d530e721bec0ea86f506e618b452e8e2b038e3ad4732841b0c762d2c7518155131a06546ee8887071a2ec44a8872d13fe317c474824d12be) (ReplayFast.packedGroup 6 0x54e18981530349052e629813f03a1038e55982fd17f503765558657155a074c06e827b01c603740e989511569038e01d8657155a143456f8ce9162219141908b2b164d03760ed814b1572074c3b1875d0626195c556813703aa33ac674875f0eca077464186cd09be0c9c0718841107e06944d9865901ba079433d8a69156a2ec40d989fb066d038e0de8657155a0b1c08c870b0a1a00ec6ee814b1572074c0ea81dd0ec61d7418981db1906106c26f83271d6a38ac09b8ea315be2ad41118df30c76062458882eb0716065c1c28175113624f44f485f10cf6202c50e87f314d2354c07141e5895e11844c7847f1116143c15385330a2107760a58ab903a6195c5568ceb19d21d7c3b28a5514b207940a58ab903a633ac674875f0eca07720f2c03b0a1a2ad419b86c711360e2c58841dd94b2295455a83371761076e32b8aad000e234c0fd414b800e195c55680f581ea2ab4212814a83af168c45241d58cae2ab40bd82c70231074e5598aab00fe001c32b8aad058e315a0e7c0af0d220d220e3c50f13e9070e2988510838313e461d40438592010a0dec1d70cae2ab20dcc0af0d22253a0d8c2eb12c106ae0038c21149906a61a38ab11219041e513810680df01bc09a847c834f2ae453c89a8827b09cc6948d130f4e089c12b813c8343167c230821f063a31da0cccab50332001c55541998b3e06644c6898f1556280403f8135167e26fa0ccc199034201fc55541a194f21e1c622867c83330b2455541938d261a5410f8a79135106460038aaa83171bec0aa41899bba18ec04e873a82f3220c4e6819a82bb07dc66b86570db1052e1648aad149a04620a4ca0b00a104f60fb873280532e6c3cf84a500520a4209dc007110632b2096c0730049048e01281a2822f2ad44f980ce821b080c59a410797c609ca07fcd130f4e089c39886df19ae2ab4661865717aa095207bc13f0536314c003810a81eb1634105406f80da01ba074c2670b72135424140c181620df2050c07f05ba167412040098142030400440e7955a0b6c01d883481a32dec05340b994721f1c5e840a78c76295a04fc63b0921017666b805c811330242d6408384f6088a03ac2e70611019e5bd80658c762de2029ca0b08363ad4461863b02b501466048bd101e900fe2818c0680531c3c2ff8028806726642f98232804f16d42f04009813e2b0a003c03f000e00240138b4f1565009e004803f000e009c5828033156a002401f80071302009c645889b0f5a039c582842d087e32940da8117038d00ce58a8aac804f10b46438027156a001c01f8c3f085a0c9400489810efa13e41bd84430fba0a4a013caad059a00ec27f817b00ce0142003c027007e2ad40048083000e2a345448075131e1fac55f8630800f00240138ab501060d0c1ef803f15ba10cc0298ba7000e00cc52e8c870efa0bc44da8a5b0112084c032852f0a322c9409181870bbe022c1878a9901ee122413c88c9014e1d6a041c009190e001c166803b004e020c01f8ba714ba1df44da8a5b05d62e8406782670b72068c59283210eb62cac2018bae80a7001c2868009007e2ad40138ba7059a00ec0298a5d190e1df41fa80e9136a02e452d834305d6022412f813d11360e2c30c830b119d02e601f8009004e2e9c52e8c87000e00ec166877d136a296c5d082eb174e099c0d18533064204b45954089956a0d0c56e82eb06e62abc4c68b95140205d417688ab0bb101d65468a890c9e2d32029cab507c614841a88443155e2adc5ad85b50686254401c86a6804f2acc6438007059a00cc01d850d05fe1f44578886d105e225405c83fd1459001e01f8009156a2ab43fe8007169a1a543498027152a2ad455680090ffa00fc5a686950d26199c44b821f0de205e403a89ea804f2ab455a8009000e1ff45a686950d26105a003c13b020e00fc55a800700122ab41fa80530c5a022466b8cc318a6195c0688cb11be618ec2d78d29015a04fc75a8e650836097c6ee8ea3021a00fc0048ab5155a0fd408385af0276111402980ad04be308c378842d064a08642c5811b0a1e03fc08489e1004e0ea40d040ff88ba10b407f410d9c56043446287850f2e390443882e5161e1314209829108963b2c45c89991c8e2de44618c430c1d04ee5568107007e2ad400483f501a216bc10982f1015a110c1a885210baa31ec5018c35060e0bac02280f707b2022c223405380a6002455687fd000e1bc455a803f020e0fd40bc823919ae330c32b8c53027e18ec0688df31c5a04340448cb10b5e34a475a8e650836308c4278e41118a21c417285eb0f2e3a8c58784c508260a442258ecb117226647238b79027637744618c430c1d04ee01f8ab500120fd4056877d110e19ac20887ef144a2782029cab3007e041c029412d956a1df439687ef0ca5034655a8891007e00242508af701a21fea083c03f156a001c0048aad07ea335c6618c5317aa08ac32b87990d1a09fc56380ad027e1df40448ea3020e04b41b98aaf131a2e546ee86e50276001c66b8cc3007e2ad40048aad07ea314c5ea822b0cae1e64346827f158e02240968373155e26345ca8ddd0dca1df4056810708363a8c31d8d29027e3ad4732842d064a06647208df31416056c4618c430c1d04ee7158e650c5a062c6f9810d118a1e1404b82e51c8221c2096c00719ae00246618aad0cae)) (q (ReplayFast.packedGroup 6 0x20c10582070062007c4f5889b18b6179c55582c90b1a019c13d837100fa020c105858d040e003c0188aab01ea007c62d89eb1136225c566840100ce09ec16480ad06e2179c1e2820115b210b45d281b7088a237c0c3832d186a032400180451376138c50d8081054a27bc362832880fb0bb41df8045097a30d2033c083041600c400f89eb1136316c2f38aab01ea0aac025406180de2eac034404b8b1a111446f82eb0fc230d200fc0830416081c0188aab015a0b242c68461131a263c037801f010600c464f401f85d6007c5008b9500ce18c4597827b05d6163445582ed030e17641dc801b00960182033c067036a01cc55f80250b86187c4f68c3b065a14cc1b283c480cf118455580ad0b1a019c1be812f03aa25ea033c2eb0b1a2aac0c3882312c200dc030401f841616340418aab040e1184037800f05920bac6f9898108363ad45208ea31c8203746a9801f04f6019c2678c611151007e6a98df30106260420d8eb504161634555820708c201bc31d80f50c5a3904689800f18a61e9c11382eb00fa26042308aab015a0b24103804f035a14c41ec855f003d01f666b8cab0dbe05f45c8873b1be62aac103806f0c763a8c73280ad0592037409f8c531886075460f8c3b021e042c6618877013e2bfc3c28b7b01a21e5c43882e5161e1314251829108963b2c45c89991c8e2de423a8e2b0f7e01fc5ff40679cca2aac2168e2b0c5a18ec6898c530f4e089c09f8c4303a205f439d8c090f0a1e5c36f8b9119860cc443b899d10e20b9458784c509460a442258ecb117226647238b7900ce230c53d8ddd19ae2ecc1b1853110bd0186231897a80632aac1648118803f0b2451f873f0259004e08c8828801f020c1058aab042a0b2443081190b1a332c0658207001e2aac10588610592081c2c680131136202c222801f01062aac10580f51136111416481190b1a332c0db8061006214cc50b882d034616bc4b48655039631ac4c682650a1e1b7419383748063226c0418aed131a072a00fc37d018201cc5808025019e0c841b283788027218400f81b7002607ac13d880b112e2eb200fc083042a21846ee8aab013a354c1058d130176335c14280f5040e1634164811919960bac0c081ab198608ac65586df17221b941ee8e6501ba16dc03e81af0062007c4b0842d10e638ac6f98a0b17a202942878c6d1d6a106c1dc843b192e07043458b631186087c5bc84870dce184c1e082e5066618b472082ad11ae391c4e989990f7e2e6c3e082e10986144a052c8611556202c44b842d04f6082c07a858d19960bac144861904162aac2c68ccb0346000c19382c9175a073c18380d680fb0854555886104160b242c68ccb030216dc0cd81b500e62a4413582710266180c03e808315560b2408c80cb0a1e140c26a8c6d031a10a40dc407d85120c1a007c00f155601cc10c8a90801f0874216842915b2202c44d818100fa0b242c6800f08aa076c1ff8179049202fc1ac407d94362b6c2db819b0ba2157c2b4834900820b8c60d82890642143c2818abb18da01f405280e9151e0e7c5208bca843b11241be81ea84372604644421995560b2405882b90692092c2a541eb84162aac16481190b1a332c1758181040e208c0f580371302285c60d8c850511073e4c78aab010224e41f38a43126d07263cd81c90982131476584a308960a420dcc25905e617441b0418180f60c5208ccaab0e161bd408c40bb95561f9c37a89690302226c05d81ce8303082c43089691556163466582eb030200dc4118c97039d060610a820b10c225a40c085690fd2157c555858d19960bac02682190592081c60d8a3f05120c8418b898109aa066c2db820d0a9611cc04681a9068a246c1a6418184162aac2c68ccb05d6013410c82ef0592081c65182bf037202c40c08c9712fa0df43ed8823062e26f210cc2ef155615ac03d856d19461fa42db41cf90c22aac10582ef0592081c0dc81cf0ba2157c2b585690432226c10e821b00e625f418d86cf065d08761058083155616341038c1b147e0a242878c6c8433020c55582ef015e195416481cf0302081c0dc85690ad625a44058c6b0a1e086210dc58d19960bac01b88230852032c1648207152208f4135827100fa2aec28e83db007d08661648315167a04b6096881a81eb03d4556421581062f6c1058aab0b1a332c17582151302322c3d6889b0512068c01b882304f60f7a10acbdb041616345558ccb05d61c1c413889b042a209c44c889717b6226c0c3820b0b1a2aac66582eb131e087c0da81eb04f62eb210ac21504f60f7a10ac445031a208c26a8037167907ae22289611046066c01b85b91409020e55580070b1a0b241038083156601fc0f58bcc8427013c04682eb10be08a2108ccc319ae310c49a420b800e2aaa101c7010b81080644d833311660f120fec3131825020e55580ad0592115c2c681fd010606ca0fecaab059217542a08351030e25d40398457168602b463d83070c0507be4b488c083d72acc2168351089a13e41928afb02da2cc420241e780320c6c1ce41df92ae077c48741e588022ae20eec6931695076e0fe8c1683af02bc0eac101139d074e556865719ae330c0e08d530d22314c621813f045d07065568657198608ac6558cd716c617a20decaa3157106ce5d088df0381069600c81d70cf1065e10487870fa5) (ReplayFast.packedGroup 6 0x8ac68982270d0e0484751805d0176035c1d28169157e095c4b48c5301e604f404582af19620b2472080411556009c55680070dfa04840338a9b00be0cf44f48ab30a6601fc5648b3506fa084a033c63b155639946f980e3156638ac128862d1bba052202ec1210a62001c55580cf00ce00641f9889b104e0172088c26d01cb0bac3f083c281c701fc5648b3506fa0dba067c32d07920ef2033c1e90306306a020c08f1566167c127403986b61b52013c12715562c545598027024e2aac116803b0e0e010410480bb01ae2afc10d86310d72027c071850d041e04441be831b104600e403383990742306c23682328083049c1168aab01c6321c0fd80410346306c2d18c650d6a26d42308a5a8083083c28682db0076085c18d8041001a06d4039813b01ca2afc31880ce8083083c2ef804100cd049e555825115660b3403f800718ad009e5748ab31556094416d803b09fe059c0bb80270176035c55f86310ade187c03981e70d01009e555835101c605ec0fd8127085e23e42e982a90b9a07b401381a483db00ec27f856f03da068a0b3caab04a200ec27f8221074a069c0d289e502cd04ae55682db0256281a090c89104dd03ee07d81210cf105d613d83de8237046c55540e3879205d200bc34115550046008801701c5027e04f8aaa843b0b240038542843308a410e84ca833b08a410c84a482b709dc55a411184f625441c28b27070d003e0ad800f0221051e0ce800f028d02de00380b680cf00ec033406180c22aaa089c113155505e60038178842b0f4c55a419f842a067a127c65f1555093611085ec803f006400f42238442088a125c5af155101d61648074821b001c08640298052003c2ac40c981923072124c0070c91091e0038a908473001c38e41d5800e2b52093c00716bd04960c88127024a27442d181d4846f001c68985f7044d041e6898106846b05f465842338b72165a117cb970105042e66b899b021508a61148290800f001c555422d800e2aaa114c70f001e214a02fc05f1571086e10d8ab8832f065c55c419983322ae20c9c193157106860d08ab884470cd455c422194f22ae209dc13b1571018e00780628167003c059421f867e2ae210ec00f098d086600784aa842b003c2a6420d801e15f20fec3af157107be4188ab883d7003c1af41e993ba2ae20edcb5b157107562b08ab8839f30fc55c41c9991a2ae20dfc697157106e64498ab8823f047c55c41af98b22ae20d6c40f1571063659c8ab8830f1ba455c41818e522ae20b4c9c51571057e0b48ab882a713ac55c41338a162ae2096c00f0af504865348ab8823b263455c40fb94aa2ae2074ca591571035e3c78ab88193262c55c40c1931e2ae205dc78d157102665bc808280df17dc12b82270322344a02fc00f00be0b4455a405f8176003c555800703f62ad4164805f04f625441bd82990b46320a02fc00f14ea2aac02f84f9156a321c04c82870d8231d45c0867d088629544c4898b142e280428f86b905da15742bf81b5113a227c4f08427066e01bc0df831b1831026653a84f905e22aac00381fb06a2321c14480990b460b5c60d830705d601144f78bef0a41026653a808f0de207ec643800f15562af45c089890fe61fb450b84010d720bb4127811d024227843a08753146e2b044d181fc80df220c27c80070336113c097847d00de02640d140bb90321bc4047862f0176023c3788a170a7502ee0f78ab4814b282c4318050801f003c55a403384561e644258e651c8218b45b18032813f0b2403980b1019d020e720862d16e901f603481a280f701a42e1406786fa293450d404d941a336a007c20b001e2acc55587df00f615c41f58aab00fe0b2461b8b350335010e61a801f80361762007caab04161634007801f0a1e010c222820700de018405680670036011407c80ad0099019e2228b3c80c3040461d405d815a0c1c538804d85d2044a021caab041603d400f89ff0a1e003c056820711360a2402e804d00c20c1c538843b03460bac01b861910460c6c64b804315561322021c81b12fa06dc5d2804280bb2aac00f850f041603d44ff889b0512081c2c6805d060e01bc222405d8106082c555800f01ea007c75180311cca019c62987a71956335c55589ff112237cc0c4850f11360a246ee863b0c5a390405682c901ba04fc6898139026a04dc17581a3198603fc30c8003006e2f545058327064a11dc4118a27092238ac762827b0f0a2f4443882e500ba27644eb8a790c2e1ca43138a55157e19c406b8c6f010224fc1f3815f02a6244c4068a3280bb34a4139805d176e230c5bc8e471332072417087c10f7e310c18c40679556082c164858d041a1c74103800f01ea007c28789ff11360a240658c1b03d622241358429087231e2030c2c9040e1634030401f8106082c018801f13d6226c62d85e7155603d4155804b00ce354c0418aab0416003c103803101ea007c15585e71be606244f5889b1bba316c31d8ea30c5a39040658e650592344c62987a7044e1634216842915b20dc47158201078a30243c2807d0b1a2aac037844480fb01f40418c6c80fb3ad420d8187065a176461a879701920ecc21c810900fa2aac056873f05ea30a407d84f680fb32ac36f8b9114162f4443882e5161e1314251829108963b2c45c89991c8e2de446181c1026e14340f48c7880cf)))) (q (q (ReplayFast.packedGroup 6 0x287c26c86e51be60dd405240418082069c3f982ef179d014e1158d13044e314c0fb86df01ba0bd40788df301b62a0402881071415011e5558065156610b4192859f00fe118446f80e50236011c1be8365013d011e2308ab5045a2acc2cf806511be2aac216832512ae0b240fd811b05d6033c29880470442047403f895b10be01f420c81df0b1219c461a8201116e23aa023caab156a02e4164846100ce2ab41168ab30b3e019454d88df1aa63904216832512ae377404e8cc30456344c113807f1d4634a412b827303f62e4402a824102361b9428784730a061424029826b064a10b417781c3029a03a40d188bd12b6011c0eb800911362b3c079405399561bd44258c9f129237cc7328052819f2ad405c846100ce2ab41168ab30b3e019454d88df1cca2aac03f80e51aa604740608e411bba027431d8325085a330c1158d13044e3a8c7168cab0dbe2e4437280cf040a0df44ad886302aa01440ae8a0b18a624b46f940cf80ca2aac6ee809d156a02e46a98067198608ac556822d1a26089c65586df17221b9437a84611566167c54d88df1cca0b24720842d064a18ec03f8ea31c5a046c2878c9f1be6282c0288e550bfa02b403d40a3910e02e44514065819e081c0338aad156a2acc555888713fe033c37a89ed00ca1cdc051813903a9028e55680a3045a221c4ff85db08c21bd44f685330a222aac03f8685051a0b7c01e8b131936038408b40cf80ce2ab44ff8ab5110e1bd44f685330bb611840518ab3045a2aac03f813301820b240fd851116260854056888908760ba43638341150901960328c9b15662aac4b180ce80cb019c661822b155a2ad41168d13044e32ac36f8cd713fe221c05183e11be6176c32b8e2d0172354c06c8b911cca01940338aad110e27fc2ed80c10dea04cc0e5406598a6057451c887714f62dec03240e9829a094c45e40e585920432071c9af035d034644b80d10445010e512804281c310ec4b489e081b305f411a86210e75033e559807f0592043417e87de80c737cc03140659d4638b403280ce8173047406080b881a3038412640b994020082033cab3155602b42a44057865a14c4257878a804f2edc06e85f28043310c0138aad000e01745558021041202ec06b8abf0d720d0c02b805f039e2acc564837a80af019c0908df3004202ec06b8abf104e314c06c8d29004e2ab400380410cae335c6618aab027e0c645bd8d130456089c65586df0d0e2d8c08382af196221dc06882091c82124c35c834300ba399475a8ea311da106c3c2805704a22acc56483071469015e6ee87bf0902391c39282e5161e015c20488b88043009c556800701b209cc69481211be6019c0208657198608ac6558d13044e1b7c66b8b63020e21dc34382af196239942eb8eb5004201742cf824e80432acc71582510c5a02e46ee8ea3118a18ec461841b0f0a2de4019861300410366555805d04420e941648c8711ea19f40ed85a308c20d0c0d94069955a330c1158cab0cae335c5b18a270705019e02e8067004e2ab40208cc3000e27943568aab0cae335c62189690125019e0138aad198608ac0208cab000e344c0d38d2904e6212c1218bb680bb009c55680071a26330c1158227008232ac36f86fd1cca04846f98aab00ce2acc03f859f00ba009c556800700ce2acc2cf8ea3155601fc7168d13198608ac113804119561b7c3438e65024237cc2308a9b023a3ad420d80e303ca0b24072806901ca009c5568041023a038c0f2857f15363a8c03380071a26330c115822719561b7c32b8cd70d0e39940908df310022d8c08382af196238b443b80b908363ad47208053011237747298e55110e292414e892680d325b46438c5303f603fc03482af196221dc1ee8147118637743018bff00c1017615581a71bba0624694863b085a09cc4258be305a201741648c870032006c01b830701b103960138aad000e2aac08e80e303ca0b2454d841b1d6a3a8c0338ab300fe38b46898cc30456089c0208cab0dbe195c66b86870dfa39940908df3190e03943f28c4316c6024c08380e9055e32c444389df1bba058431d842d14162f440128e4118ba0222074ccc319ae2ab432b8aab1886209c04940e5804e2ab40208657000e25b4629813f0421038e0138aad000e2aac1648067156622644f180e108c2167c03f86fd190e114c012815f11c216e428789ed0e6a1aac09c81a10479033e27882950229024e629813f1269019e751812104a218ec5558df3031237740138aad00be001c6898cc30456089c0208cab0dbe195c66b8e6516c6289c0838a0b00ce0e940b48d2912d2310c13985f318a62edc09f88c30632295c24387bf0f0a11d4071406784a237740908df3004e2ab400380410cae330c1158cab1a26089c36f8cd716c6041c5058a270c5a3a8c31d805f1556062437e8e650afe03ec03388f5034e10d407480c10126277c5078cc68127033c04988f11c56390402840e38c2a025a067c16510d627b2033cea30c762aac6f981891bba344c69482730be62edc4618a57090e1e1404b82e51c8221c2020c04f008101765558ab300fe38b45058ea30a0e390402881fb047d01060fd82ef1556001c0908041087622bc33086ad02d2157416483430a62017407581110c8202046378093189901762988223154a16d40a080e48083009c0038aab1986) (q (ReplayFast.packedGroup 6 0x4f40298ddd04e62aac6898c43016a04fc6948675176e1a7404e86e5002202e43f985f100ae0f747518e410c5a2b74415805080bb37cc461803d14ae18b43c2809705ca39044384057845a2aac001802101721fcc35a81fb05ad014e05180028067004405c8aaf155602e435a8032801f21dc007404b8c5a2efa01eca57090d00ce09b82db15ea2722018c041118500160018a9b00620014104833d0bb900c61648aaa80131a440104005800a0b4455a400580123774555809d1aa6001c002823704ae2e4437281190436226c50b8a9b190a264475182731a26037469480111c8218b455e85a305320f7455a8e65039237cc14482eb141600c40d1861900a638ac084831b0f0a2f440dd81ab10e2335c66182e50066067a018c07f064a05b4589400982320632002c00315560b2454d8a17156a29dc08c89e88007081c55a84451686163455582c90196027c04c80ad0062000c080806112f6143c590812f014a091c03980c501860df44118067076e14cc0ca4003956a082c0188aab015a03d42228b43000a0024001804b12d2044c0d18343021215743ab86a10d3e1a8c3a2830d0e96242c4868533029e00f2025c005088a2d0c0d18ab50416344c0048cd7050a314c39886df000600140558e2b00622aac056813f01ea0b2406e844516863a8c31d858d083604243ab8c430c06044c60f80810686041c36d832716b2330c0498ddd13fe0b644568c02807b16d420640038416344c0048cd7050a106c720863b1d4611145a18aab01ea00c40558e2b000a000c62987310dbe03746218c1f0346041c55580ad156a03840558e2b00622aac09f80dd1d4618ec008841b03d602dc5d88cc31bba024a001c011122a246446d8ab50416344c66b8285155602b43168969022607140d1834302ea1b7c001855d1aa60c4c35086a302fa2e4432388e3166e3ad40208062801300140048aab015a11142c6809f1686068c01b810903e201c401e84ad04b224ca01ecaab015a0b2423e82310c050026027873f0a622aac55a84450b1a027c04c8b43048e01cc0d1837d00f601f401b832f1122019c41182e917f900160558aab0592082c2228b43003612bc19089f5065a043c2818b7d019e001406f80c700ea108421181f903e6015a002caab156a082c0568445095e27d400d80cf01a6377404e8d130592043c661822b044e310c30086df168616344bd812f048e01cc1be801106420cb45be891b0a06071c0558e2b006204fc04f80cb01ba3a8c31d862d1c82399420d800508521694004832d095e006c222853105ea25e42948c3519a2171a004ccd7193e2d8c6f980db020e282c604809317a21e144b4817510e2354c17281c100b900165558ab5041602b422284af13ea006c06780d31bba02746218b430b1a25ec097824700e60df40088321065a2df448d81390a060b2408780f5038e00140558e2b006204fc04f809901960374751863b083624cc01e86830d5605640348531009e0bd44bc804b078e33442e38009147d01a655a820b1a26330c11582270c021b7c008862d1c822aac66b875511b62d8c083809312d203f445d86691d6a16d40d480b30a6601a40e9882514de1832069c3811205024e7328e41002218b41058d130456089c30086df16e20abc55580930df630243c28c530e4621c4172879b041a067404184c516f2159c58788c315fe3ad46f981571aa5033e00d8445168616344bd8aab059202b411886028157082c55580ad088a163404f809901960b245a1807f085a0c945e680d3014b01840818105060e140c28d8ac2813f081c2e885ab0259026606582810472303a03ec53107b201ee39f881a80ef38ac04c40678cfe0042032c0af126501767328ab500220d0c21486c7097217241068df3045d016e21d8bb0801f230c007402d955605fc055802c80a7124424a862d14fd011e7168e41091501066948970804f212c013401195562acc03f859f00ca10b41928041002201dc02382c901ca05e41be81b0808f0104555821d156501061168aab156601040fd8ac8808307ec1168aab00ca2acc192842d0082011c4ab859f00fe0b24056803100f60bac4cf80910a1e13542f383c48083019c55a822d15560194732889b1c822acc216832512ae377404e8cc30456344c113807f1d4638b403e804112d2209c5708d530592180401281230dbe218c20c8b9103fa054c3728d2912e20552020c047156601941928aab085a010426c83748083019c661822b155a2ad41168d13044e314c0fb86df15562acc03f859f00ca1f7c732804711362bb41a9834f1c82377404e863b1d4638b443182c901ca16dc0bc805b00a639941168d1319862aac02e81a70fe6010409e85d703a6062a029cd5317221b9450b815500a6057203ec07d00ce2ab455a822d15560194732804711362bb47208ab3085a0c944ab8ddd013a330c1158d13044e3a8c71681cb12d219544bf8827036e07346a9837d013e34a412b8b910c0200dc13981a310961b9443189490832038c0aa407d80ce2ab41168aab00ca3994023889b15da39046ee809d0c762acc192842d1d4638b4629807d15560b240338aad045a2aac03287df1cca011c44d8aed069e3904559842d064a255c6ee809d0c7601fc7518cc31c5a2cd41be8a0d00b6170c00d841910c61d1c029843b01c501f607f86f50436) (ReplayFast.packedGroup 6 0x135c03c840b015a03e200bcaab000e07ec164864116261bb401b83cf192e208a00ac01114ae00f45bc8785052a0b9406c400d9556399420d8eb50c5a37cc1128cb100a2022443b806710c2310c07b400b81de03b407a85bc80132aac2198016800300040048aab0416082407882d70b6a02e447b4009805e002c0008019114a02e435a40019556002c01d8009002a0c1c00d8aab0016002400a830700761a4c0328343000206dc58683e48003002c01780150d2a0034188802d033600042dd80a301721ad200dc15b190e24ca00ac01b005d0036005802f04162aac0398443026e0b6c27d8607001a2aac0548be6801b00540068110801302e4004802f0886002c27d801d14b616d447b853c803b2aac01c800b005e002447682db00c6068c00e8077004201cc054899480432aac017800b02ee198c022868100020eec50082ec803b00e4005802f001204dc22184fb0d6a11ec5558059005e021c66b863b1be60c8418383251c5604fc1398eb50836390431681030d221a543498c4306fe39940378ddd045a0624604802701be025c07240099556002c017803301720d74012801d155600cc05c800b005e00241ae8025004202bc29084fb0072016c01181a3012a1fda00ec2eb003900ce1a8802e804b00bc2908443001613ec1058111028a12c419784a90b6a23dc390400b8016040a00fcaab0b3e01fc012801f03450076555802f09f200cc30c40178b36178a005caad0072017c555801d19ae082c689800b050a330c1158aad0cae1e6436f8b63020e0abc0e986fb0d2204fc6298c430d261a543f9801701ca037c2fd4017807212dc03080a7008e012c7518e650f0a1fcc75a86930d2a0b940728b0f0b6a037c06b81fb04ba2aac0178e65015e23b4038842d002d00e65598aab007210b40178aab0886167c16481b2807302bc081401f946e08ea001c303011a000c0df401d955601341048191005e0bec03a8ab300fe10b400e8523029a007c555804d005e012403b8093161a022c6508001003601a200fcc7b06a200e400c803702e6040420e801f00a603540668109079e010c378843903b2078c0f083890a0213f427a81f50d0900e6555804f18f60534291819100fe01241048069034628dc22c8039065e058c1ec80a10872165c2d4806d048a250200ecaab00ea2acc216807f05f6013403b8093012e082400e8b0d020a031c06d80c30f9602ec2d1832706d210142e384190346022e5558075156601fc0268077012603544b285ee80eb00bc04740699556053417d80970412068c53080f1011603f40cd404d805e023c559804d00d20bbc0478ab301d207ec0a04069805e26d42d1824e809b2aac017808f156601fc026810301aa068a026c02f0037006c190839c8067040c3498695013e0c9c017804d064e0324019404d809a0d44290836b078a0ccc0648bf6804f2aac0a58cd70bea344c36f8d29004e10544618be300e201d417282ad17361e5c10c84d31d4622e202cc0af020500ce34a8693016d00ae55580051696032401580011402040a015caab009a02d45568007000a2d2c27c802b06a2026c019812f08a2017c034403395560014015819b03fe01640198aab009a02d4556800500be2d2a019cab30b3e00ca034caab156601fc2cf816d00d21512019caab009a00141a880b5155a024407980328123001c04840b5955600141a884ff00760e44175404d95560014015832506420c6c05a804d155600145a5832500be2aca026caad0256039c01d82db009a01640ff40b5955600145a58ab3016a04445568aab1566001402f8b4a82232aac04d813100e618240cd402b9556063c015401d803a2aac0028087169500760028aab009e2d2c0478ab312ae00740fd8aab06a213e40b681911592068a048caab0592321c0fd8b54810f0c94660401d86a20074048808680af000c02b400980060022087c00303710416001833c8043000c01041038006008202fc00300bd03f600181248183000c06040fb80062a6a07ac003023902e600180b881a3000c06840f38006073a078c003032d03a6001819881cb000c0de40e38006088a06fc00304410226001808880a3000c02840db8006087a06cc00307f5035e001814281a7000c0f740cf80060732065c0031905032600180c8818f000c08f40c380062af205dc003035902de0018186816b000c54340b380062c7a055c0030301029600185d68147000c0f2409f800632da04cc00311e5025e00183a48127000c06b407d800619ea03bc003017501a6034840480eb2acc7158723009501c603b8ab2808f121c02340279a2634a4139802680df20dc555406996621212033cdf300b9018e13d895106f501861518b7b0aca377202ecddd1441000e00185d503d5014e1ea8045086e0ee2019c4f9051100be00180b9192602e410580211886069c03782731a2634a4311869118a62aac09f81d110962f8c15780530fe600cc03f8e2b00e62b942f885a3000a106c75a8e651d4637cc658850d005e28e402bc0111c8218b4044402f9a5204fc0e8884b04e604dc5db8b4102de1cfc124804f14760df4017879480a73a8c0088aab155a330c1168d1300a6377404e805707ba001400180210012064c6298c431a5204fc09e80b50cea09cc3728bb70d3a399402e8e6519862ab41168005000600840c9800918a6))) (q (q (ReplayFast.packedGroup 5 0x144400f4009955610b40fd800715920dec002800915560b2403f810d06fa02c4006836505fd00365558007059201fc0fd8ac9085a0dec008832500aa167c08d837508d22c4c1968b6f07f201aa004caab000e07ec03f82c90c8209ac56482eb064a0154216803f001a256c23584730a122c4c0078510800700244438891002e38ac55980030a62106c66b8005003202ac0718aab1d463ad400080071a260a1431d8df30312377406e8d531cca00d436f8b911416005446185e900de2aac06f81fb059219b40408b630166330a00ccaab0002005c7158009110e22446f98003083614c4751863b031237746a980071a26335c14282571722282c0028eb51cca0714018801480132aac00080030a4e145444d800703f60b2427c84e5110e13a4270800904060aec32080bf017a0dec57981290b6d005e555800700fe000c44d81fb0592221c2168055159219041928c8f04d600fc4ad861916261424239800f964a14bc0b840039122000a006caab085a267c40140039556226c44c8887001a225c067800f156638ac00b8eb51be60624720862d1812000404c8019000e344c6a98b4b040208dc12b8b9100ba012c00e8aab078a0cb417881fb009e217c0a6800301a60efc1358271006e07c421c801a803b39940e282e5008217ac01488c70105006e12c8822802f2aac0008b4b0009003e5558099019e006400381fb059210b458a832500aa2b24556895b071e068c1eb846b190a285c288400d955637cc44381891bba18ec7208001000e344c6a9800d03ba1a2c0a882370022314c7328c43014a18b409f81d11d6a3a8c36f841b1722282c0288e2b162a0cc4007400d955603ac6f988870312377444b863b1c82226c00080071a26354c00680d1002e10b41a18c971cca2acc7158bad0c5a30246298b4b046e095c5c8805d00960b942f5801910be1cc400280411d6a230c0388028802f0034068801700332aac1e583c9079a0f3c00381fb18360bac2d1859b0b2a01f417985b50bc1005e555800d110e226c00381fb002e032c2d182d70055005e0da8aab03f6001c4b08823105e00dc2888c1b0d4e168c125400d98862aac23080fb0032001c44d88870a22005c03f8e2b13ca00443168ea301d637cc0c48ddd112e18ec7208d1301ba17dc1138b71001a09ec64b80bf018a39945d6843b01c2217c5278c6700a2314c0a586a719ae096c50586df13362b1a006caab000200440da88870c76390444d80071aa6208c01b803b04661a9c6618333065e16d4205807b18a603fc00640199556144400381fb05920f3c1e683cb05d6306c2dc82330d4e04d42cd816b06660e5c1cc85b50b66) (ReplayFast.packedGroup 3 0x8d436f8b91000a3ad46f98e651c56042c51c8056802b2aac007800d000a106c0008d53000e344c66b8285006a1b7c5c88eb51be639940048e2b0312019c7518056801b003c0028aab00020bbc6f98e65001e00245598e2b000e344c6a98eb5001a2aac000843b002a25a40568991173a25f404286d4802b10ec0008969155614c4444899103fe06144be882f065e08ca006c00d176608dc1ac81891d4605bc20d8cc300ae1804654805c80232aac1648118801f2aac0008b4a801b000c05786ac80132aac00480ad085a001c03f800303f60b242cf805516462ab437a80f313fe232c1f8861d049e1c4462f84610a66)) (q (ReplayFast.packedGroup 2 0x1c68982c91aa63774008809d021e3ad420d800d0016004c62180c11d4624b40a586df17221b943918056801b000c0008005001e2aac00880070592354c0058013188603044968c53027e2644198816f0215001620d801518862aac0048ab3001e218409f8c53001a3a8c00080071a26335c1428d53006a) (ReplayFast.packedGroup 0 0xab500122acc002867f155600040018009000a08dc732800f1c56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000810008400000000800010000000000000a00440a00008a0000081000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000810008400000000800010000000000000a00440a00008a0000081000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000810008400000000800010000000000000a00440a00008a0000081000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 31, 53, 55, 59, 77, 79, 86, 90, 101, 103, 156, 175, 210, 215, 228, 235, 250] 0x4000810008400000000800010000000000000a00440a00008a0000081000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j3.mp hpred)
