import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1816fb2a8)) (leaf 0x1762bc5582b)) (.fork (leaf 0xde17c2784b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21d439865) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1a432825) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e22c456831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2bc5588f)) (.fork (leaf 0xe214426811) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x16e2cc53837)) (.fork (leaf 0x1021842f859) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c2344678cd)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b3)) (leaf 0x1da2b44682d)) (.fork (leaf 0xe21442784d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1942a835) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822f45a89d)) (.fork (leaf 0xde1a433827) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21742a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744888d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1942682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde13c1780f)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1622bc568a9)) (.fork (leaf 0xaa14c22815) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e460881)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1822e45b839)) (.fork (leaf 0x1c619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61dc39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 33, 113] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1568fc)) (leaf 0x17a2c4568a5)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1762d459833)) (.fork (leaf 0xf21642a819) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ca38c52865)) (.fork (leaf 0x15626c45883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de2fc5782f)) (.fork (leaf 0xba1642a853) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023045f8b1)) (.fork (leaf 0xf21a433829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1622bc5388f)) (.fork (leaf 0xe214427811) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee19c23827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ba1742681d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1622bc48831)) (.fork (leaf 0x1aa1642a845) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ca354668c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5602c)) (.fork (leaf 0x17e2844f897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x184f022aa)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xbe13c2380f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21642a819) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11620c05803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15e29c4782f)) (.fork (leaf 0xe615429813) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422744a88d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842c851) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12e25449883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233448851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2bb)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xe214427849) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x10e1d9)) (.fork (leaf 0xf21dc39837) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde19c31827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x16a2cc52835)) (.fork (leaf 0xba1542681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744680d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc35867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea1541a815)) (.fork (leaf 0x15629451883) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1622bc56831)) (.fork (leaf 0xba1642a845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x2022043c871) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f22e45b839)) (.fork (leaf 0xe619c31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39853) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(start h 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1578fe)) (leaf 0x17a2b45282d)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d42a835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d893) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1762dc59893)) (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b472865)) (.fork (leaf 0x15a2744688b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43282d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f899) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1aa1642a853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c631461883)) (.fork (leaf 0xf21a432829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61dc39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de2fc588af)) (.fork (leaf 0xe214426849) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43b859) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea2d44a835)) (.fork (leaf 0xfe17c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x15a29451825) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1622b454831)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023846e8d1)) (.fork (leaf 0x18624c41803) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61ac3184b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x6b056)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca19431825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15587a)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xde13c2580f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d439835) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0x19226444809) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1a214426811) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842e851) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16228448889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c437851) (leaf 0x130830))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b452825) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2b7)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1a21442784d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d432835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1a433827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742681d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1540e815)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1d42a853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f879) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61b435863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238460881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c31843) (leaf 0x123896))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x188f0a2ac)) (leaf 0x17a2c45682d)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d432855) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642a819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b63346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f89d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xea1642a853) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d86d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21c434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822e45b8b5)) (.fork (leaf 0xce19431823) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1622bc5382f)) (.fork (leaf 0x1a214427811) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x107131) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc33837) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x10315d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822c4568a9)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5d03a)) (.fork (leaf 0x1be2fc5089f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x17e2ec598ab)) (.fork (leaf 0xea1b432863) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762b45582b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x185703604)) (leaf 0x17a2c4568ab)) (.fork (leaf 0xde17c2780f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc32855) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca19422825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1762d459893)) (.fork (leaf 0xf21642a849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e63ac71863)) (.fork (leaf 0x19623445883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19e3346588b)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de2fc5788f)) (.fork (leaf 0x103153) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16625c49883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x10e1d1)) (.fork (leaf 0xee1d439853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(bitC h 40 0 1 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2bf)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xc214427811) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3746d89b)) (.fork (leaf 0xfe1dc39867) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa2f45689d)) (.fork (leaf 0xce18c23827) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ea2d459835)) (.fork (leaf 0xfa1742a81d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3b4758cb)) (.fork (leaf 0x15e27c4888f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1742c855) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61b43582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc611421803) (leaf 0x87)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61cc33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18c7112ae)) (leaf 0x17a2b44682d)) (.fork (leaf 0xa213c26849) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xde1a433863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762744d88b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1762dc59833)) (.fork (leaf 0x109159) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da39462865)) (.fork (leaf 0x13a2344580d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1da1c43684d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1341680d)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1742a853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1722dc5a839)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3746a895)) (.fork (leaf 0xee1cc31853) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22c454889) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de2c45788f)) (.fork (leaf 0xc214426811) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e434859) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744d81d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc59897)) (.fork (leaf 0x10aa13) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822c456831)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x10d1c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13225c4a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c63897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x181efc2a8)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x19e17c2784b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d439855) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219422825) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1b22644b889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d639471863)) (.fork (leaf 0x15226444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746d89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1021842e859) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c43786d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b5)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xa213c26811) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1822f45689d)) (.fork (leaf 0xee1a433847) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742a81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227448821) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822c4578ad)) (.fork (leaf 0x1aa15429845) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c460881)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x123816))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3544a855)) (.fork (leaf 0xf61cc31853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1887092ac)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21e42c855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1962ac45883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f89d) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de2bc4782f)) (.fork (leaf 0xb215429845) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x104a07) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2844e81d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xce19431843) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2644a893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61d439853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1a21c42884f) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea2e45a895)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14622c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x5b036)) (.fork (leaf 0x1be2844f88f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219431825) (leaf 0x124818))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1857032aa)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x19e17c27847) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439835) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1d432845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21842c855) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12620c09803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de2bc5382f)) (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x10218428821) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x104139) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625449883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xf61dc3a873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2bd)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1a214427849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf21dc33837) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee19c31847) (leaf 0x12781e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x15e2444788b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3346284d)) (.fork (leaf 0xe21bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629451883) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1622bc54831)) (.fork (leaf 0xba1642a815) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043c861) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822e45a839)) (.fork (leaf 0xe619c31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x15e2b45582b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(start h 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18bf102ae)) (leaf 0x15a2944682d)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432855) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x108159) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2744688b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xba15429815) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021fc3d877) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19631c61883)) (.fork (leaf 0x1d21e434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2744a81d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722c454889) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2c45782f)) (.fork (leaf 0x1a214426849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e43a839) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2844e89b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1be17c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d638c6586b)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de33c6384f)) (.fork (leaf 0xde19c2782f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1d61ec35863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x79072)) (.fork (leaf 0x13e26c4781f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1558fa)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x19e1bc2784b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d439865) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2bc5382f)) (.fork (leaf 0xe615429843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e821) (leaf 0x121892))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a22c448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233464851)) (.fork (leaf 0x1021c434851) (leaf 0x1308b0))) (.fork (.fork (leaf 0xda14426845) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2b9)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xc214427849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2d459835)) (.fork (leaf 0xfa1742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1da1b42682d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844e821) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1aa15429815) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043e879) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45588b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15787e)) (leaf 0x1da2c45688d)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d432835) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1762dc598a3)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2444688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43284d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xb215429815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43d83d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x19631461883)) (.fork (leaf 0xf21a432849) (leaf 0x129822))) (.fork (.fork (leaf 0x10a13f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61d439853) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x720dc1a833)) (.fork (leaf 0x1622a452889) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2c45788f)) (.fork (leaf 0xc214426849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea2d452835)) (.fork (leaf 0xc217c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa15422815) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023846f8dd)) (.fork (leaf 0x14624c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2ec5989b)) (.fork (leaf 0xda19431825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15687c)) (leaf 0x17a2b45582d)) (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642a849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da39471865)) (.fork (leaf 0x19623c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2bc4782f)) (.fork (leaf 0x108153) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1422744681d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16626c49883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1d439833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x63e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1a21842884f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1bc33827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e22c457891)) (.fork (leaf 0xb215422815) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x20220430841) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x4f01e)) (.fork (leaf 0x14227c4d897) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac31843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(finish h)⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18ff1862e)) (leaf 0x1da2f45682d)) (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d42a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1822f45a8ad)) (.fork (leaf 0xee1bc34867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e62dc598a3)) (.fork (leaf 0x10c159) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43284d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f891) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xea15429845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d85f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a432829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2744681d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de2c45782f)) (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e434839) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc6b877)) (.fork (leaf 0x1ba2744d895) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2dc59837)) (.fork (leaf 0x1021842f85d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224447889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xda19416825)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1622b448831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 107, 59] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd656e87e915de262c562437388322fbc20a437193262b121b7c1f50c850c165ba834706090db61828b7486d72dc43528add10490da61d883ad03610d9e2888519016215140e4419f9402067c503436583c2224c3da87ae86c70634299436196ea0c44122830086bf07843da87ef0f5d0d7611b830486b70c145ef82fe86b3247c4938b8686af18c42f9435594ba29945c3434994220d221a6c32b13d20d2650a81d0867b18c40538294867704cc09a81c886632f8445d432f966e2c9c2fd432d853e2f2414d432b96ee27940d089e88653112422381b0864712ec51b4321883a108c0e4430ba03e40ba143c2871cf10be61438e7685ef0a1c73a42f5850e39ca178c2871ce108461088d8e85df08446c642eb8422362a174c2111b110b961088d868447088c6c042df844635fa16ec2231af90b6e1118d7a85b3088c6bc422f845e358a16ac22f1ac10b4e1178d5e859f08bc6ae42cd845e356a165c00b1aa50b261198cfc858f08cc67d42c1846633e215ac23319ed0ace10d8cda845308a466542af84523322115c22b197908fe1158cba842b32b411f8215193d0ab611f8c9a813b2d9c04e42979466313c51b429194c628c2147c8610f7a20aa146c79d0f3e2e1a145c12916dd0a1e73680011cdd00b65b78125005a04aa13fc08d010509c65448a8b038d09865b8882d105626cc35383de83e707cc416404f87c2013c1f4425f96e220ac607882884bb334c66a809b8dca026c5bb42358df22de2117cd5703c23562111cd751aee063a110cd651782359a10ccd911b2606ee0dd87eb16e108466c181e71b09082606d8b7483ff350c6a08bb91a2d041e69581071a59002e0058d3d1a5634b4100800b046208cc69e81ff19da33f4687800b0466086c69e81ff1a7e348c6928d171a1633ec12e8cea840334045db8d0283ff34b46958ce3175a3392005c25f041208cc67f823119e208bc670822919a2088c1008211043208840ff800b205a40ac630400b801631ba0ffc1ff18f908861108c868433086464a421184223292100c2011969088e1118cc2841308cc118821b045208ac6898d151a02340c67e8ced19de338c6728cdd199632f411a82150412327464f8c99191a05ec6454235995a329c654810f0469097e11982310436349c6948d1704a6343c67e8cef04bb336c6698ba719a9094e68b8d011766340a11fc23f1912074c645423f8412323211ac77716dd08ce67981e319e908c610d822f19bd086e1188233043608541048caf196232a464e8c9f193232340b48c8a846708ac65f423184523332117c22f0456088c660422f8452333a115ccb7000632e2114ccc503b2331a111c201043632ca100c2110402328a108c2190422324a10cc22104323212110c221044640ac8148c5e8447002c636422183fe31ea10dc201042a3282100c21104023242108c2190422320a10cc219043640a48138c5c8437002c635421983fe31e210ac2010412323a100c21104023202108c211042a409c8128c5a842b002c634421183fe31da104c20118fe082410890232042315a108c00b18c908260ff8c7284030804104902520463162104c00b18cd080663a81ff96d631c2005cb6718c500260048c0d001507de0048c0b001507d60048c09001507ae0048c07001507a60048bfb0015001e0048be7001500160028b97000d079e0028b95000d078e0028b93000d000e0028b91000d00060008b8f000507860008b8d000507660008b8b0005074e0008b89000507465b68b69170507265b58b671701071e5b48b6d16fd06c65b38b6b16f906be5ab800a83532d3c00541a795ea002a0d2caf10015068e53c800a83432614003419f9302001a0cec97f000d066e4ac80028333254400541978fae001a0cac709000d064e37f800683231b3400141878d86001a0c0c6bd000d05f6348800282f71a2c00141698d12000a0b2c0070d0e00120b0c0070d0a00120afc0070d0600120aec0070d0200120adc0070cfe00120acc0070cfa001209fc0030cf6000209ec0030cf2000209dc0030cee0002091c0030cea0002090c0030ce6000208ec0030ce2000208bc0090cd2002a08ac0090cce002a089c0090cca002a084c65d0011041632b800881ff190400440f58c7e0022078c63d001103b631d800881d7171400440e9898e0022073c4c5001103961d4800481c70e9c00240e1874a001206fc3a3000903761ce800481ab0dd400040c586e60002061c36f000103061b68000817f0dac00040bd86ca002205dc363001102e61b08008816f0d7c00440b5834e0012059c1a3000902c60d08004815f067c00240ad83360012055c199000902060ca800480ff0314002407d8186001203dc0c1000901e605f800480ef02f4002407381760012038c0b9000901be05b800480db02d4002406b81660012034c0810001019e03e800080cb01ec000406380ee0002030c0730009015e038800480a301bc002404f80da001201fc06b000900ce03480048063019c002402f80ca0012016c063000900ae0198000805300c40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2dc2028cb7506220d72017cb6f00a200bc097463f946630a451d430196ea0bf45e783008bfb17f45ef85f6825304a4096419f833e2de2063c1e3018d18f600389548c7720b45b8447b88f62dda31cc00112bd07ae0f58af68c6707d45a941f783ee1962315c1e30e19188e4f58b768c3f28245bc461d94162de230cc9e716ed184600083768c1727a45bb44cd83c2058a23cc47916ed11f623e8b7688ff11fc5bb448389062dda0f4c1e9099912062408b768bf3079c3f045ef83b2020a2f6c1d300690eae00283aa8b9307ac2e44205840a2dc203ac00300e907ee0fd8b708407080c5b845df83c21eba2eec82916e117464118b708b9f20ac5b845cd904a2dc22e5c1f716b1171e5038b788b8b28045bc45c380122d72093c12716dd04960928b6e8b830c045ba430386062dd21adc35b16e916fe3c38b6e8b270764368454f8f162dba2a5c78116dd0b4e3c28b6e85830024331422b8a96153c5c240cf85a6033c6a581ff1a82350c6a6879716de34b46988d1b045634041048d02840334043998d02819f164c1608d2d1a5608041608d2b0b26033c1158d1d1a0a0ad4295825d055e08fc2b182ad192e2e6c64c42019a2e346c100822a819f34040678d02860f0d0418345b59e5e113479841fd83fa2dc22d9c3b7077206c22d5ca31189628da04ec09b013916a66e288691b8d169e004864f0cc504ae0958b6e8b3b288c5128b868ac7158c65542c1858234d229ac5351fe5166e29a8ff08b270b0469b425d84ba335a295c52b19cd162e7e685bd1f9d09ee13b8bc304f5161e2dc85ad17090f2e0ba8586878b0f2c19083c502ea143c2c3c0b504f1160e76e84251dbd160670a88dd1c2d15fe7978a171e6115f65bc8a6716dd15ee438822d03a215e600281c88ae3394c1298e508ad7388c7128e151c2e38245f18e008ad3063429d456787d22e641f24565870e11ea247c29d052a14ec03784c6886b2c9c5958b77070e14421a2c3870c421442165c3830a8a1452163c3870c1a1442159c7ef0fee071a129cb75068908ce12d8259036108c60dc82fc845f05e42344223891e285c5bb42218d6e1ae420b421b89ae1634288421183a61a52083c8030ff6071a081cedd086a3b7a005c2210aca084411182291ae608bc16382b30016086c11882331aa635046aa8d0104a6040c6818d430e723352081ccdb19de041c6818d011a8635046718ce502061dbc5b7410799fa33ac67d8d111a46041c69c42b38566342c16581ff1a3d0b1e16581ff058e348c69d800b1aa9159610c8d9c844336c46d785651b3e08846d04565845235bc16f82ef05ab08646cd422985aa15941608d3b04520b1c69245659aa20b0469a8d2b1a5a353c6a18bbb1a810b061148d211a3e094c115c2151a0d08a610a82b31a19085616085650ace08a411585630429159e12e8cd88acb14ac67445638ac62dbc65486b9194d158e653805f1951156e72f80071cc1155674c80051d35154675389a71d51113e7b0844f1ebd15367e185a31f8914d67f786111fd914c680781f720210b2680b800920310b1e1598d11059214ac1188cec85670b1c298825d056514c62958cea843308645ba452f9d1a0e54745452d812a29245bb452b99c602a467245299a82350c3d187a103a1149672083151c85147e350882c8a3b2b1c6288ac28a031c4434c8694888b1b6c368443b888a10ec0e4449b830a126a27dc06b00de09d227cc07f00f209d227bcac318722b2227ac3210392014c1b944f394fe2a040e344f1904e2dc20ddc1bb16e9064e5b78785032613be3c881d089cf08e411d81b089cb0fa402785190a22038c05881c889c30cec0e480410201136e0c5829489b308ec04144cb8b1e136428844c989a6144c263c5450a8e0722262c0d101a606c2261c41708362e7c1ea8b6e8983001407f80f5075512fe5bb89e9188e27aa0c9cb6f0f0a064c3c044b186420f8a24fc9e516ed127630684d70bfd126e152829c89330a5414d80ab092f0a9c0e4447595ba2b7c1c383e088df0c8420c446d95aa2644561446984ea2e8c13c41738a8e05cc28a44678a8e05cc28b446596ea0d1c0d6835a856f385415b8e1688c31e943d38b8688bf19445ba445b931e28ca22bc7151479115638d8a32889f29a45bc444d944228740e8444b940a2de2219cdcb1bc110be70a82ab1c2d04b60968b6e881f27b45bb42fd85fa2dd2206cb6f068e04ba205c7b70f5d101e5b8883d1086209a201cfd703d63f621fecb6f068204ba1fdc34f025d0fde0978b6e846b07444b689ec82532dbc5d58128815302a411a8b6e87e73bfc78a43f19ed607a47b643d99ff20f621f7cb6f068e04a21edcbf90bf50ece1d9900287b30ecc80043d594ea2de21cbc4d1072d0f4e1e9878685ff2dd417f8bd905f50f3e39f874b079e0f4e60a8788832f2dc4413819710490f3e39f874b0f0d0f2638786d0872f18c41cb43c796e221843d8882c8787218c4338b86877f3e8c2a48fa487673ff40fa8ffe874b0e945b743a996de1d143a88786874f2de443388610732067c0e843a58f0230843c143a39142227c0e343a18e361d921cfcb7504a20bea1cec8551862215a0cac19503a10e6e5b888251862208a1cccb3916822e1a1cbc23d072d0ac670a82b11c2d0d361a68b76872f183c2fd42fb85f62dd21c9c8a10e361b421c6ca631475)) (q (ReplayFast.packedGroup 6 0x1ce604b87188c373e5c7d4425d8b52373a10ac59f0c3607da0ffc21503fe097239bcee70e6b3af476847319b8a21e46e3472f808e040210bcdc5042e371a395c53717de14ea393cf871f2d1c4e56e85a30e262dc2391c2d505dd1c866e288711b8d1c766f58df28e3305dc139470b85661c2a389c1770a2d093e19b834b0dcd0936126824f03611c3e120824303611c366e2886b1b8d1bbe7c983bf0d3a3e6c7d686ee8dcf150c373470b8f62177a384c33b02611c1e2ef81c68b931c1c5b7421f843e1722383c34702491c167938f3a8e0727d43054085810a17ba380cf3b1e951bfe73d83891cf90c765b886fb063a2dd21cfc341073d061e2e681870b9d1bf65688adb170d1bee61584f08df3088c0e446ef8d6219a41d9866d05aa0f6417746e78a822e12372c34116dd1b863f187e7038d17466f98e08863b17442ee831d03760d6a0cacb7916de1bdc2e3819f032a16fa2d7c5410b5e14ea36bc6d90b251b565ba82fb179a1702169c54f183a0b4a11acb77069a0d2437082348da32dbc3c786ed0b7d1b3e12286130be90cd65bb8971166a127a186c6f30b25069e5ba830d066a0d6a0d2cb75061a0ccc2e041a383462e1c0d281a715891a6e34d8210836b06d40d844d389aa134c0d846cb8362139c36546cd82d6062426646cb82d606ac266435187c62fac1f3433986720d445c246c982ee16841c3834517fa143a363cb770c26023c23d46c5807a1afa361c4eb09d206c2107c20f04260722360c09708f51afe1c385a107c11af630685fe8d772a1454381c68ce726945184667949612ac5bb4665831614ca295cfa70a55198e7c28f988cc33e147ca42f59ef63d5c17a465f9e663d1232ecf091e49196e7848f1e8cb33b8c77b455b9d723b322a8c55b0aa1195e70d8e308cab386c71b46539bde38122bdcdef1c150b961728de0843308646de45719b4a36f22aac2191b6d14be6d28db685e30b6c3338f3485b70abc3328f20855f0abc3318f0a855f0abc3308ef8855f0abc2b88ee4855f0abc2aa8ece855f14bc15782db05e23a0a297c52f1d750abe2bd82af0cbe39222bdc54d0cba38ca2a6c5350cb6387229ac5310cb2381a298c5310cae37c21d3c86310ca0e9a298c2e50caa378a172c2d905ca373216cc21905b236e213fc1d900260ca413f4219859a08646d34035801e00340e9805906d200d225ec86b044a15ea1e4c6d903b2225437983c8813f12f404f41578ca6055a10ac2150ce5097610a8d3104ba15346a442cd842a0b342988d328807100c29a466b8cd614d2337c4030cdd1ac6335866e8d5f3e847d946a99f3e3eca34fcfa11f611a767cf8fb08d2f3e047c846959f023e3a349cf4f05f11a467968f408d1f3cac7a0468d9e5a3cfa345cf2b1e7d1a2677f8f168d0f3c0478b46859db23bba341cedb1ddd1a0676d8ef08cff0bac76242879c7a0a1a33ece3f050d19ee7098e268cf3384c71446779bd237ea005c00b1bb119d60058dd68ce734c416642158ce6085468446739a0a3472164d00705910bbe80282c885bf401c80542d5a00a402a067c0cf1b810ab60678dbe8017033c0058dc284530ab46d440cf8ce60b5417782df019e08a46b84673855a36b2338c2ad1b550b2680482c887673fec1d945359fd614d2337cfe90a69166e7f3859a8cdb3f942cd44039f82100a335cfbf0805158e7de85628cd33eec2b1452b9f7214aa227cfb70a550be67ae82f885ef3d6c17b43f19eb20fc42278f6487e30fc47b846679e3a199678386639dea198677085719d9615562978eb685d73a2417542e99d0e0ba216ece8505b9154674082da8a5f0bc42a885551cfe14bc74745558aaa3a722a8c5511d550a1e7278286859f393416742b59c960ad22adce47055d0bc632f82f10ab639142b88e548ab7156c731465f9c5e197670c865b9c0619666f686579bbe19566e482e59b6a0b6610c8da2859b351c12e42198a9a086417282d91ad235141664219843236522a6cd2f0a63341468c423f993208fa185cc97047d0b2618582c90a624052164c2c920390c2e185854d0a62404a2a6c2c92035100e2018fd50a9a3f2a201c4031fbd158e2b18fd30a9a3f222b1c4031fb914ae2958fd10a9a3f1a295c4031fb50be617c844f1ed10be61f88f7485ef0bdc2278f6685ef0fc47b942f585ea113c7b142f587e23dba175c2eb05ea14bc74b42f58aaa3a92175c5511d650ba617482eb0a5e3a52175c5551d450ba62a88eb085bb0b74174852f1d250ba62aa8ea085bb154475742db85b60b742978e9085bb155474f42db8aa23ab2143c28705b615c472e42db8ab639aa167c2f9059e15c472d42cf8ab639a215ac2f7056a15c472c42b58ab6399a157c2f5055e15c472b42af8ab63992156c2ad05d6033c6b682dc855b08646cc425d84ba0ba416d82cf1ad5097610c8d96847f0ad4295825d055e08fc15685628c9f2a1c3dd88930bbd12ee7aa8f5309763d4c2558f548977292c5bb43d587aa12ec5b744d983b2029c26c464b861e05dc13c408383b2022c04146498b7a2b1a0b1c1e109aa05b40b1451f96e2219428f464583b2032405380828c872dc456b87c5105510d65928434888b0764222450183a61402205c1e108150dde000837d09a60dda320c1e1037e06240b1400980122d721e7c1d907910e4e0ec8392851f0f3c5b7412f851e) (q (ReplayFast.packedGroup 6 0x16f429e489b88a628dc2be452d8b52374a229c52d0cce174c5ba86470c9a293c451889b06120b5c1688a4911322ddc03884890922114c5c28597113a28c444083d50255228e296807d113122764d3842107d1226e2f385d30a5a09dc03f88998cce29245bb838708f115f60108019092e031c052857c8a4b14945ba48979e5e125479848919a8635040a087cf16dd22065188a6716f113ee039888089f313e41ea85e70ba613ec448807300ee09e45ba82d705a204ac5338b789123179c27c83d50ba613ec139827500f62dd416b82d10256299c5bc47259662172a27cc7250bce174c27c8a370a5a174c51b866714922ddc1c384788e033c9c38082f68e4b174c2f384fb0e4a174c2f384fb00f601dc1398b7505ae0b4438a889116dd1c9613c827500e61c9438a8b7516de0b44448c3f7173e04aa447c99d1099110e76e84431dbd2236279896b0c7110fe76f843f1db9222e76e8bf71dbd197e32f82f4910709e41878b74910301ec13a487d949228f2102cb71040a2e74101487b8a8e06143954879838e268c5184873910e1bd436b486f8e4a340c0ff8d2d1a561f3c0668d17059921b65b783410255217638d86d9110e211a0a9c1b3036e06c20a7c6e7029e054c26340e181c2072242bc27300ee09e23e3cb710d4a1f1a428c621012e09f240cc7251031213e1488c250719081e1098206909b28ec6128a308f072c9c3c1453b8f062dda15bc271134618e2004c94f00110ac615b82b11709125e152849681bb14cc06e853a909721843e5885c9093268c51948478dea164a422c44706f60eb43b847b3826e04e4115833a88b729143d9845b038d0bee1818bb105f50f4e1e98b6e8fcf0dec1f546b58d6a08463f386990421210e5248a328a031f9c28043e387ca2fa41f144b18b1a12c22b2c667149215945bb40cb8192032c0d84841894a2e1241dc667146d20e63f98f8a88ff2fa423f483783161caa41ac6df03a120b65a18b1490571b6c4b581c69053014c094482786420f92412ca37052e130a258c3af0961208e0b7827282ff05fc26680b10a6d20861c384e4903f0a745d58298903b01745b7481b864a09ca40cca4f146520560b785109027121c5c2481180820722036c28b00da0492407cb6f025604a40528053098d1d2e394830c845b24dc3a542259b8a371c112822d039113be3c784ee901b293c51a480b84e602bc13b4809826e04e45c2416782ce05fc266480781ca0722400cb710f862b5c2e647ff8a8a1ff61c1850e8ff32dc40bb879f807a06dc0fe479b8c1e1d62377c66707aa28ea30ccb77164e1e12207cb77081e1862349c30b0f35162e2c586ee8cd7162c33544bb89761a4a17ac79f09760bd2295c58b0a55113e2c5844e87e312ec1f84671861619c22a8c6ff0aa10b7637f82dc85d31bfc174467f8dfe19fa156c30b055908a61858228843308fc1858218819f0c2c06742af847e1bfc18582af1e3d14d6185823f0a690b6e11f86ff06160b6a2aac23f061615522a6c23f0616153471842e5861608fc17242d9861608fc16c42cd861608fc16641ff861608fc0ff4531861608fc2988e0a8cef002c33b46b18b161ac2201c58b080519be2c5866e8ac7162c2b146698b1619a234bc79f0d2d1a563cf869485ef12ec17b42f989763d4417c47f58f3e3df23f9c79f1efd1fc60c584cc8fdf2dd41a080508fdb1ca451847eb83fa00fc10147e5837e070c0d847e18392131c1c185128fbf063414e47118e22200c10847dd839607340d847d7885e388a0c9cb6f02ba1ab40c9451f96e2147c35088650fad1f6e02c81b08fb32dc431d87d7985a13c23c1ca490f051f5601d8350858b38541628e168c3b0e5430e47d3884601041f347d196ee025c31084788f9f350c3cb8d408f8f24942e644ad9f4612b47d247c596ea0d0406685c08f8308fc18582d90b5210ca3dcca490e3e28ca210c41f08422e1223bc38908ee026c24f4099812e026424f47b3932a1ec65228a328e73188439c47af8b063baa3d5c79f09763e0c7648ebf1da23bb477e8f111e4e3cec7a582f71efe3e2c3d58f871efa0fc47a38f371e463c3477d87ad8b063b9a3d5c58b1f3a1cf4357866f0cd21e761d9866d07b21e723d4c60f048a11a233acad51591002e18586750f5236cc3d3879b00151ea6156800a8f4f085c6cf479f9eee13b47bc430b9aca05e46b3423f8f3e08fc353830a8f3f2dc41858049047d1e7680682c88f3708a406746f18e521bc42c94039819a06dc01c479983721e462d88584834316a46d0419d8342067430f44ad95562aa40e844a3894612b45c2478b838e041c39686b304211e26394872d038d00e602c80388a9729f458a4039807217b20bdc7b50b9905a60bd81690a9506062df81810a951e1e3c98795170d1e165bb83890f071b8c24f440f9832103a375cb6f0f1e1bac2df404d806e01342f6471395aa1c4a1e7c6f1079d1e065ba81c5068e0bfa3bfcb7115c61f0c1cd47778b42168c5b882b315891dd61bf87708ee72dc43f480a28ee30e4430844ab895629645bb476f81ca1d9624a81c8874b2dbc37b83a48ec31e6c3cc8b868ebb21843e5885e885710ac0e447598c6217fa051cb7110c21ef40978c130c75021605180848e9f21840e8474b90c621623a2cb7916861bdc2e2473f836207840e3473d877e3eb239dc9630c71) (ReplayFast.packedGroup 6 0x31406180bf088e2de42f485f10bae178446f8b7716ea116c1888b4311c6227c5458b1516461f342ef8179045e144414485a30ae214ca471c1c7134a1ecc5b786968f671cb445745718b7a15845634291933a0a4222dcb750bce09c44d28b4311120cbc2a58a8b08b61ccc3968b6f06820d8222dc45b0ce628cc45783d50cce2dbc43d80cd0682238c2b8859f0b7a0a4c29e82c10f65238e5b7851909ca04cc40748df96ee0bb45bc42938b7a14cc149829691bb16ec1b148db85da0aca3f9ce43064e3902067c7f3019e23646dd40cf819e374a46ccdc51b8e2f546d947078d761c1a1b1c63106c5235636d85928a6f004c00786c30c62062c29b48d18392125c04a88cf914a229c12e80c6919b2b2461a8ac0842f36841c98b711b9e374410b8db30a5d232e5bb8a4b0c150e7e1cf8b749193041c42a48c796ea0c4426282fc8d732dc443087bf0b9d017e35c805f16dd231604b8272917b25bc20748bb96de29c41d248af94ce28c2455c6990ed912065bb84811752120a446c9a3134a0e8a33dcb7505fa2ed418146798cf619e470a8e171c1a38045f14845934a2b0a34bc2510f8912ee0b7864085f312ec34b42dd85f21a5a15ac2b505b90ab61568dd28fe7033c6ea46978fe61a5a175c7f31f190ba617486ff05d63b1a3bbc2e91d851d2e1748ec083e71a9c0f9471784121c5c5b7473384121ccc5b74327864e24bc5b8473f89e622ba366c01511551b0609e888c8ae316343bb45698dba1d2a280cb770c421b02004caed0011064e0ad8192835706ac36644e98c6215a213fc00d04fd11ce274884488e31acc28042fb85f62dd210ac4a704290e4e338857085db1b6c170c6f507250b465248715146d0b165b780a5058904ae5b780a50255036e03e807116f222ec1ea88c501b60b841768a670255036e46288bb16f211c4239807900fe01c403e8459118e0f5416883d514ce1cfc06d886c8e7f0f54533812d00b222f426988bd0e7d0b4613b82d705a2299c09548c794ce2dba44bc5a3112d1cfe39f8766913b264c45f889c8e7f04b402c85251492212451989a7134a1dc439f4525910e1492462c8bb16f211cc03c807100fa11641228a6716de0f540968059117a134c2ff8630918726944d181c6825b2dbc0968bb5024d230622a8270917f167c2cb8b8481d703ac5c248bd81ae17ba17bcf4b05ed22ee03e8071058a1c5428348b980b617b2459c31306122e12162cb6f115a0b12457c1c7020e1f3444287aa915b082428348ab8d861dc2451c599112f150428c484796f22d0c2e347f58d4a1a9c1f047bb96e21a6440047ab8f76177a388c6b30e211d9e1a0832c8eb32ccc2e5469584e2179a349c5130a3205e42d185cc8d0f09443ac457d848a15f22f3cb270a5915f618882768a5b222441644dd89ba137c0d845258dba211a283ca49146d13e606b80d9036112d627984f6896712ec34a4105820a2dc40bb84f888a70b641728433042e36ca1f8c89716f215fc5bb439d9e0a29245bc8a67146d0c561948b7916ee299c5248a36858b21b45cf83fc852f2dbc0958b9f07ed0976035806f04ed094e79b81578fea3d1c1f84155954a3e92082c1050ca22dd2082cb7508a60e74129810509f2098c13585e91fc617642e985e70c9a0c54188830905ae0b4471687e91466264c7da8a37052e269c0bb8d9f1a0605e46ed857d02aa1434283850915ae0dbc45185cc82ab22a43b386a702aa150c1b7415591523e0c2c18ec91d6a14946f586930a5a379c6fb82291122345c166857104ba37946f98e0f0ad638e416782e91d823b5477582c50cee19ec143867f0d0a3bcc77e86871e5e0f5400c8ff51e8610841a880e9170a165c1f18f0309663c4425a868d02ae12ec0aa869516f2299c78c8d2d00da1f0402e857b1b66387c2d48e350a6a0ad432b82dd0aa21eaa454c1410f2e2dba451c4210d4e0f9244dcb6f00ba0fba1cec25308a628dc1ea807d00e22dd416b82d10256299c5bc42538ba6179c45385e70ba622945ba8f431e5e226c04a8f031de6114c14b8ec91466264c2c18eb50a4a0b142f38ddb1bd619dc27c81771b3e1a4c2968de71bee19ec1148d031122024468b82cd0ae209746f28df31c1e15ac33e867f0d0a0fcc2ec8a3707aa01ac7168e39059e0ba47608ed51dd63bf4788868d0976026c0bc81e31fea17a47f186511f6a094c2298a3714ce2de2129c39d04a61fa46f58d9f04520b342b8825d1bca37cc7818b770a4a3bcc5b78d2d024e1f0402e857b1b662de478c8e1f0b523c9c71a85351e760ad432b8f4b05ba154417b87f30d2e1eac56b84bf1146097a453c07900fe09da452c07300f609da3b5c02100320d0424c47698ed2303c3b548a394221d3e432874e873b19447da85e70bb2114c51b8a33113601ac0488e2d09f2224404a8f0304ce019414b8993058a3d0c2f48fe30bc60e742298a371146299c5bc48a385ce114c51b83d510d90e767978ef31d92160c75a85251bb637ac33b81771b3e1a4c2968de71bee19ec1148d031a2e0b342b8825d1bca37cc707856b0cfa19fc34283f31c720b3c1748ec11daa3bac77e8f110d1a12ec1ea816f1fea0e745338b78873b2dbc696812b024e1f0406c805f00ba15ec0d88db31c3e3c6406185a91c6a3c9c29a82b51e76195c16e8f4b0aa20bdc3f982a10d2e063c3d5839d0a0e)))) (q (q (ReplayFast.packedGroup 6 0x1eb237fc16b036119b63b588248a9f21ac43881d089df13bc0c986ad183a153a31cc16b0999012e01b804a8c6f1c6c439453b92d614ea300c3b307b21c8a2c5c66d07b103ae1f083e501ce03aa185ca490615114e300860717090c2e38a8a6714710bd653382d0848f091c31c42f18c6e0bac2c54201848e0804229423f9de6080412387f305ea1bfc11f830b05e23d123e0c24704021f0232ccef30cb11a26779868887e73bcc1f9421984020862157cef30402091c3f982ae8a6b0804123853485b73bcc12382010fe60b6a2aac2010aa9153610082470a990b96100824705c90b6610082d883ff08040ff4433848e10ca298c247040214c233bc2470ced002e123800b1bd237f21d9c63707650f6631b83d892833bcc77d493f848e379a49ec2471bc9038e7798efc809f0fa402780e3092d0cd652a83348bdb05dc307851a8097012c2f6403d807a00d2093c0a5024d24ee0bb860f0a211e7631b866f0f3908165b88171040a02cc13c4939800e2e12499ca6d133a28d227ec4fd07bd24c635b8aef10b1195632a82b482db2dc4022816c925f2fc41ef416d96e205b4495c5a103f9235e0b788d692532b5453e8ac281cb039448fc0b50391015e03e805701c124762d083de9117222c76446379fea18dc7fb491b9c1e15aa48cc18f0c6e1caa48bcb771492182a123cddb048e37723ebce011c1a1f5a123c24716e9145628c8bc30a292456021842307c5244e41c8f9a922301241f041bd96ea0d0427c85c0836b06f40da490f949227ba485c6570aa112c60e4804109611a9e1c3890a80931a9c0248b70921b2dd41a084f90da9242e30685188d6b1c7c4cf86b48a1f0e1c2874639840216a45b882251122114a166c639038d0a7e24b829e84130b34100cd011a0608041048b6e921337d4704842a920f1d2c76a49059322265c0e342bb86420aec21042cd859a07fc3e78d2c90572ddc207882b097d240e01e8b710d4e1f62320c6c30c8108c65ba830f16ea0914118490187120e1c3c148ff8066015c1f248fd87060b2c5e1851891831ee446048fb83920e141b3469b8e3e1a6a21dcedd08763b7a47cc2b51c3e38d21aecb75061e0d7247bc4d1058d23ce52488f28ffb2dc418781770c961fac10188570166131c3fe81c88f071e0c5bb48f582da144203cc47b00f2120a479c6e313dd23be5bb86e311dd058e0c58162856b1fcc15a45518fe61542167c7f3059d19f63f9867c850f1fcc14348f18c1a134428c48ef96ee2c9c24f48ed8e2a293c51e41d5949e11540ea8a3291d32dd412283110cf5182630481f691cf18dc58a48e5831a14fa471c6a516e117265b7805d0b91237e0bb830f0e1e023c13948c9827e04ec35b88c88f572a043d548db82ea151c28b471d9c4615ac2c0871c91af188413948bd8b462a3c276851090ff371443f8dc6885710bc70f41039dba3b7c081842a912b2c6458f8354910705e42884825904a2dda42ac86310ce0d52427c00503a1211e048810081570d0414d80ab052902b6056853c8437086c2c6883581621462412c83506991dae5bb8a11117918ce090813b0fc61edc3e6870687fb2dbc052834107fa17e603d829a88172a1c20545d7814a1daa0ccc2a905462e1204ecb79013a267442740d582f2247c43181f28187029414b409d888e2ddc42380d5018602742f085d70be217a45bc8447017e0314000856d03320c84052876b16e906660cc80a50ed62dd20ccc45b11ba1ec42b685f90b46116c2de8b77149215b45ba8341104a170439988ad0646297427a8373003a017c08783670ece0a545918acd15a60aac0c7852110aa216c1d5819904460d541cc840f152618ca2fcc5b10b7a2ddc52484fb158a29f454589a51106071c2a2871b0bf1220e5bb85190a2614f42d185a102f215c45b8825f15fe09c443088650db60d32423cb6f16f2299c16847b3934a1eca412c30f16e22b5c28c85110a42098c40f47b1900a1fa45ba867b061e2dc22fcc32309e915b61528185103d13ee2d8864888b7106c5cf8416858b02a43b34293959e2ba45654289912622540e342838f7a235c43085f8845f16ec02e841083ab1c7c13841cf895e21020bec7cd0bbd027e4c987b0813b2de42eb85f10bd2111c5bb8001013a236c5b8809f0e6605f40e7873304e21ca43728b74839f179c0bb888305061b5204fcb79108e2dbc46d8b7116ea0c3c1a0845a813b2de45a18017002217842eb85f10bd2111c5bb80bf0186031406a800111be29241c6882516f2111c5bb8a49071a000406a80c5018602fc2f485f10bae237c5a187330e2a1c7c5ba8b6f04e20e8c0e38341073e179c58a85c116460c2418987cd0bbe05e428885130ada168c2b88ac3145e027402e8411082e12e4211841d0842125c2ac8275064201cc162409d802e004400080d5018602fc2238b790bd217c42eb85e111be08bc38f827116ee2d0c1d18b151646179c0e387cd0bbe05e428885a30ae21ccc38a8b6f073e15b45638b7506821b5400a81cf03aa14cc149809f051213ec04e8274904b141c519831507aa26944468b6f04e2071c2f38b150f9a2c8c2ef81790a22144c2d1859f0ae22dd44128411068200c420f841d0582125c13c83090dcd1b9637286d4908f2de45a188af14ce1bdc55c888d146e211c4e88b1488b72014181438d933a0e32117c00101aa) (q (ReplayFast.packedGroup 6 0x3804318834112120ad475e8ed11282265434680ed0a6e07840d9818b13b21fc41ad829d07aa02dc0f681ef01ea0fb40758b85080a03a409440ed96de14945b78bef0b7a3ed422981d9067a029c2908185065a0a5c03d80bd06422544074858701da03fc260895f09ea23fc37785a3134626944cb85188a4b0494053836888a71e740d842f9836211cc78c8f031e4e3c3479d8f2305ee3cdc17c815705d61aba0b9c5e70d2a269446040e78b4205cc5b785ad0b720fb41f280e707ea0fe4190806d049e0cdc229450790ba2cd44e787b90c6e25ac315888488df0bd45bc429183b20cf405384f3030a15c42b3841d07ea0fe4384417f96ea13447c98da1045216ec6d98dbb16f215fc7da85831d6a38b4067800b16e20bcc43787330a5e0a4449e8ec91bf219e41d9868508de2de45ba87330522368411485bb1b6636ec437852f127a13445f78fb502fe13445bc87330a4a2dc45248a33139e20520bfc17f019a0bd45b7446f9bd637cc707856b13421d2c76a8eeb01c611bc17a8b7888df2dbc69680cd048e15ec52489bd14660ad44d38ebd1da225044ca868d10b218e429086f082ff3b242c18eb51c5a368411480cf001637e433c83b30d0a1f5c4d0874b1daa3bac07186311c022dd4173873305e63e4c2bf8a4905ea141c5198b6f1a5a0f544d3824712120ad475e8ed112822654346885902fe062c14a810f014a11ba42ccf4309f21e7623987711e323c0c2f48f271e1a3f8c79d8f2305ee3cdc17c815705d61abe7cd83bf1f5a1abc3ce46c1911a20b2356c6ad10b1190627c82f516dd18ae42686e313e2243a1d1c1d1069218aa09ec13d023a0e8a12cc25900261902344c015001a237a33ec1230d810ade091813d056d18ce09f889f0c6512ee26a824109750ba633e82e8850f0a1c174467f8cfa19fa1d9c2870cfd0b7e1d982de85ab0ecc16a40e381c61a224cac0e31e2524fe0718f10855b0ab449f40cf819e24fa167ce3b059d24f66e8893c8d271464349478b91861e2a4c5c2391315207653183d514ce207420a46978d2e2dd2442c1230d811b3600886cc8f5722143d54335866a2dda34dc9950d3515c62d1857081cb01fc072403d836e00f24fac613065217f2414cb6f026a20a24f9c24b13df022c13949e981161912454c053028e0a2a392c38b0c21136604784d8810f0284043455993d2055a2a8ca570e4915362a685508aaf15642ab81c88abb15747d1412796de22a4093406f852a01bc14e49ed9c3e19524b4c969121127ae54e8a99081d10de21b849693d33cdc277cf191e4505765b7815d09dd279e5338a3693cb1c6c38f81c6911f298c447430396ea0c3c12283028e33183c38c41258802101409249e3942a188a4f0c4330af503de17a80f70251277e59a88f293b328dc4ec884c93bb2dd41a082510da918de31b873e93b7298c4ce884c93b31c6c46149d7948a264c51d44579326299c22b46018cd2113c30049d586420f9a4e9c08b09b9272e37983d2842f085c49e416d96e20c5c0d9816c92d3272c70f47379e461cdc4b448c9928e2322229c4530a31166e6a181471a810f66201844f0766166c16f83d9059127461908566939f26944d1873e939b011425785a507d9146628c8bbf0a2500f606c803c92ab35040a489549397160470046578cae154217ec15305f92726021891c938f0d3c09249c5933a266a4c8c2eb1f35195e4be8656848f345c6d0899108660014123455b9d6a3b242c1855a93873b444a049c186820d724dec42f1c3d26ee2f585d504e526e65228993146523263e688c892572dc4022892a82a305440a749b396e216843cf455f93260dc44cd855e935b19d42af8ac885e33cec78682f71e460b7412982f0934338e416745ed89a2131c2f640e180c203824cfcdcf12790fb61f683e093372b146298ac0932f13cc0838ac69323345c6d08b71086608043868528931f06cc0b1498d934e25624c5c16b0fe112f625e8dc68de316842f646dd8dba1bc24a0cee7128126260488320813f1ccc04f43ed87da0f7a21bc4370331261e2978432930b092412581b09083108442048878e36210a420c84112a11bc644386f08fdf2dd406687ee930710741d5455d8aba3e924c0c4331be925fe54e8a99093d25f6219865292f7113c4bcc59b07b125d60ab8ebd1e6e3b4479189719dce25a64a08f0c8e471c8c4a049679b8a371c11281e30a9d258e1228b748ff32dc418787f892af20e47f189568f3f1e7c5b8496196462c5215ace350569257e0e48321075525762198df51c11021e04385ee92b7125c13e49598086108c1f249579f363eb43cec6690f3925560a58b8492a71cdc4a0495187d22e741f3494f8c1e05dc2d084dd0a2120562d0893a8abf168c49d455d8aba157c0e446598c1e2052302c6050bf5156e2ad8658929b221444381c692970f0c31d43cf82f2061a1d1c3a3079d251611f82db1e3615fc32f4943814a0722266c16f099921ce461884283e705e41e181f290e3227c435c7cd0bbd065e5b886a515ba065a35ccb710fd22b5c35c457796e221843de863a8aeb21543ec456f96e2219435084f08ac315dc2b9856f0aea15843c847ad9b661eb239bcec91d6a160c39b47ab8ff61f343d547ad8aaa1eb23f9c3490dbe12fa19ac6e306691806201859b0c011eb621981a104011c8e7648ebf1da2) (ReplayFast.packedGroup 6 0x1f64c9880c80e72dd418b81ee80d701ac096807d00e611f2035c06b00e211f245dc07f00ee11f2437c71513cd21661c38484909308243388dbb133e37d429889690779210656b8ac28beb183c26885f48a9b38042a6483596de029c4e348138116204a374c6e90b25209e0068329011e17ba2b5cb7914ce15aa112c2250b522dc2273c1b109ce062c14e4457949e115a3e2cb75062208dc3e2465587322c521dec2090ce236ec4cf852f08660ef46f58535085e19522cac5950f3117de31885f69037131c1c7853c8c2f05d42a3851286df185c1b742c38aae0b0a409c17710351f7e35284f08f3b05143734771906a14423b4c1b1130a032c043453f871e14fa384c4b702511b7e0ba898880b7016c0d846af87e61a2a2a8cae10aa11a5636d87688c5308f431482a9053507b620e842303d906060c08194885b125c21681988cdb083c106424983ce209a0f6c24903d9130e1ca84c28c57292433645dd90ca177230dc38f03910b0e24b86950391049e5b781270c5503ce079880a857f3e4c1df861a84930b0c15f81c8835709240d54183830608320aac1551f451a5604888ce8ceb18c4322c18d052918e631888e4899b18c43ef41c1872616a44cf4189838209240c484cc81872dbc09980c28c6f060c2a3872a8aaf0a940ba8468859f387c167415d9a8635040a388910aae0572315c1470391170e10485c28c233bac07146059216160415c45c38726267a2c3cb7504b6035c36a4573939e266a2b5c6f70b8d103e20788248ac33b242c189c287471b7c1d1455f94ca2d1c4a485c2881f25b4207417385da29240b943ab8a8a0eaa2a7cb75061e1c3c33d45378b1e05dc310851a85bf295447742c985be0b22292c5c71892112a0aec9551a85056e0ad815c8a431ddc76a40e98ac203a212bc2570c89141e36f89e284632dd40dc8231176a0c0a183c30f060d0bbe3128b230be90b5616a82ee860f13e418344bd807a11cc119446f83fe14ba229ceeb127d10f678c865a886f029c2f7440583fe0d5e17a8d2c81d316f400080e906ae29144c9899b0c7e20144748b6e87f3184c04b827686af0fe453e835687f32dd412280e90b7a2de40008b71139a16e42d684d107ea0fe417a8b6e87f32dd418b867b019a201436a899b066e269c42043f58c4e1812074c0e90b7a26e44c9871b0e3e13cc33a40e981d229f41abcb7116ea0c3c12285bd16f2000417a8b6f0cf6134440281b31582269c486809d0ee10bc65b786b7128e22ea123c1ad060503a678c84d116f215fc44785831d923ad46d08229019e002c68b8209072616ec6d9852f127a37e433c82f51a5a091c6fa8e0f0ad619fc3428e2d13421d2c76a8eeb01c61a2c5ba8a4907ea28cc4d289a710923d0c7f18fb5000203a431b8e010c6209441ab89090bf60ad45fc8ebd1e060bc2074cb7116ea258c18780e885e33b4449f89411e4e0bc21facb7905ea2dbc0008b710e662772000c57300010fb67c48f971f5e19a420182df059225e422783bf1f510f6602581b08133026413943cd80a601d21decdeb1be615ec4de42f99e523cea15dcfa907b10ae66f58535121610ba084c25702110a460cc843d086d07b615d82b9084105fe01080a5093104261a7833c81ef000c33640f582be056441240e98b4225640f640e789a2205205bc4bd1b89000600085bd132613445b8855f102a26b4401888709e500065bc82f5016e2dc45ba8bdf09a23e4c0bf8b790afe3ed45b78d2d01ce276c76480f5000226944d180e90b4201142b383ed07f20fd407b40e99d6a38b46d08229019e002c6f58df70cf20ecc2c185bb1b6636ec0ff852f127a37cc707856b13421d2c3418ed51dd6038c5ba8b71007a0c3c40a8f4317be091c2bd89bd056a3af47688941132a1a3422981d9020e13cc2b8895903d9000607a8b7516de039c5bc89db16e200f405b830f17be134440a817f0b5a191c2de81090f7221344cd888707aa201408384b50b420d6c000888512b20cdc0d882910652184c17c8329011e03a42f783cd02320dca17cc087040a209a148c84d13e227aa0fec1b3131507be0a9835a83db05dc30788570bd903d65ba8b6f01ce2de45b8803d016e0c3c5ef84d1102a05fc2d686470b7a04244d383690f7221344cd8887100a041c25a835b110a0cdc4f880f5077a010c07489ea81eb2dc45ba84d1102a269c2d085bd13360c3c402817703f903a61948613011e021c102848504ee072407f881281cf2dc45ba8bdf09a206cc31c85210de102de7c9858316ea2f7c0bf84d11d6a368411485bb1b6636ec5f78f430c8e38b45bc857f0b7a3ed4067800b16e211bc05b8b6f1a5a011418b803d03fe14bc49e8df90cf20ecc0738b7517be11bc05b817f09a22de407440e79c021f5c1a089a106b61d2c40281b30d0603d40738b35133626944ce82911d9206c476a8f190c2211cc3718eeb0bd23c0c3b5891701c624fc7f18a150d160be44a08ed11d7a0ad448480eb086503d62928b6e81db2d0c2a540eb9b8a153c6e340e996e201145ba86470a0e039c2d0840508020fb407b40b79d6a38b46d08229019e002c2dd8db31b7611bc69681ff0a5e24f46fc867907662dd45b88b6f007a05fc7a1864709a23e4c2d68bef0b722de42bf8583048e29244ed8df51d92383c2b5868513421d2c76a8eeb01c602dc2838814816f))) (q (ReplayFast.packedGroup 6 0x72226dc63109b5270e254814e826304d40298130885310a421340838e1e020a4dec1ad060923fe0d681db1b66371434a48478266211a363cdb30b521a52341c1ef13410bf618782fc82e329b43f640af96e205c405782788b97172c329460991fe14022d2c9bd1e5d14e61c785450a710c6618c86470b4a1822275cb7708921b1a0d5c4eb03551a06340868311163b52215c2090a5d0ad621582b48df309145ba46959b76267a343ca490e361a52142c1ff0e2a34b2140c0210046007430686f8841b0a14140820c86df1344343433386660d0c5c24117822e06641b74965846e0c442e0490995de267456248d19186078423981b08fbf298c4bb85c48f230ebc3c8416993e2277a091c12316de251c3c58a6702d10b364b9896505991f2e5288a328f1b2bbc4e2449b9c1a388a1d4cadd0fbd00965ba802509d60ea4179869088eb168c13043a996ea091401284eb12d10b9e279884085af1d343c642a7932628ca012c02516f100a64c98908804b2dd4012847309f100962688b6f0e2e299c03e861316ea09144e1832910de20ec0e98029004a0a9c5b7871714ce01f441d886f1102184c5ba8245128e1bdc41383a90e9a1a4416b88d110ba273c43c849f16e211d43e542a78c621a44173849b06a20c8404a82a71131270e3098b75048a17da468c91111a20d423e5c7b50735080e56a820285071f2c141469184a20f6a20cc419082616f434849398cce28da497ca49146d243e5248a368f5f290c51b4691934e0ebc4cd42139d6a055a101c90f0b4624ba059c05504260832057c0af0166080a227cf1902af3b243bb8ed50d021ebc1f9893f1e4e1a44259869d1e760bdc41c8f9b1f5a19a420182d512f2113c7d48f971f0e055c79b89c31e4523a67978f31091624e4474422f872208ba4e4c6f714ce067a497c92f1391278e0c7806e87b718c41ed4725813a1c924edcf2f09163cc24ecc74f105d2736190838f082d031e5bb88a7012a01dc0634381883a0e024e4c5a3121e0f820a7cb77012e184c0a7479595d22b3456341039d92040c34245bf96de1e5453085be93873af44e149c78f8620ba169c2d316dd270e2b08f0c937b23a479848d1883a108c46847eb82ee1faa495cb7102ee24aa4d6c2711581262e0bc825e8f2316343c84819932620624c4c88f16f1261e2d1858d158d146e0ba851a8d7f0c3413846158952011435f45b78b1a16dc2c2449196ee18542488478840f010c103496d831a123a4b4c16f0fe124a61c3884890d7264c49446e18dc221aa1c0c38107cd25860b78017130a183c42b423196ea194411849558042008c1d78321071e16c422d48ef82f205dc1cd477f89a21b9c28b447f96e21a943bf40d381a600ec23f462f8c5e193412885fa86372b0c3f6827083ef0c6c0fb45258a4a2de22f7c5b500061402050c09711dd022604480a10bdd0e161c2822308f1254630684d10bed0a6605486f70531244631884d110f510f60ab843d1e7105a637b8168919b2dd43e28bd10fdd1f065a18a7d12c11be626881c9098e1be239cc34f00ba0832192c3250e71013602681b08b9708242e542018f8208045b8485b91b62fac30b464b8b7a16c446643a38c1e0914325415982c205640af83a2904f2dbc38a8a6707a51e6e1d789108f2f13e45ba42ad855a371406782291b42367c5e98dc6824f1e5c093440f96ee29542074307846e0c1a385c23d0f35126609d870a88ff004423f4185830a207c05a872a85cb0b9424c47c9827e1f2240dc81b16e10a9e01082a68497092c413418989d60622283c50716ed0b7e16f8b7681eb058407a45f389d609543f843db87b617ca12bc44904ad0dde1d683768aa324b42a8423b847627a212cc00f04b114062808f2e8383070410b4625803a0064112450f8046007c112420b831e082c42d44358c4a2c9c21a8b7717fa143a4a4cadd0fd22b12208ca7d121100c620d80310821127e0bb849e8dd3010c4a446d38da61ba224fc5a106890bbe1c4837b16ee127c12282ee829f053c5bb494988460d4247fc1e70b691eb62de8ac68b971eb447f453d925a172a265c3270b810dfe310837f099514e629e8bc90a711f265b882b315ba1f2237cc3850a3114de26781c9098e0e1429b45019e620fc437c415196ee0e1c280414f86f611ea0a6c14f02a20534263480196e2249440047c98f6a1f1a385c7c90e15245e11e819904f10a8603f80710541243e56b804516e122ee2dd805d117608ba12bc08d04ad0dde1c88376921b0f54426490995aa13da47fcdb316e2367c2d48986815b02b429943f787ee0a2c5bc80a907aa2d0c2e248c58622184c12288c491df0914309880a8987171c261844a91d3286450f8b86906f18c441b48498846272240dc9250aed0abe3288b74847f0abc32f823f0afe3c12330c81b03910d9e0e4838306cd14ae330852a8933212415a44159e72055a1c5c45b082a014c02c81c9071606c221cc3d50b89086e1c3821a854f00640388498854b15b427a4291854a0a9c148843908820722472c56d11bf0724190838f08b5233e23b83e4884f109c0cc471d831a0d3c150407780ee1c7235dcb250d762c52460c0a70bdd139603c84e4899705dc26548bb97e2104a45cc8c30c7d20360d8836908ff1f9445c447d96ee11fc23e471d96ee01fc23f88ba83df37cc3eb8e0f0e39) (q (ReplayFast.packedGroup 6 0x236a155ce1705563852427c019003610ea112c84f04491d867d18fa502aa12b455387608c2b011425483870c2a2fc448e4a2d814e1b0a336c06f0cd9220e31d85a3110528ae4f089fc885b36ec21649599c022562514c9810fcd25064a087c88c6f18dc33045a58b4a16d2513cb2501d928961c3860d00f1288e5bb84a9011a11ea50dc5211419285679784931e6128063988528935f3af43f149599302280243bc98113c1169643b85a48fc71d2c3f148f589be23d2424cb77070e1834241447b96ee0e1c306847a8c8b25644d7884882ff00640bf434f869e191207ec0f901fa09ea509c4c70a29259e6d986770aaa259a32bce01085e195a506c58308a5280670489fd885e23e24f8cdeb129917e65b780a50bf1279e3168627170927261ea8828937b0e1c1f545358b6214d24d7c9a70cce28ca329cebd0ca526565b88add0add17e62fc829684b7096c3ee423384660bea121c49b12fa224405b408781ae090c04345c196ea0db45e885c09287250c14f49859f462a9c7d249798c2219f407144d384121b1c6d043458362134c0b78344911716a4237897c8cef36cc33b47e388a61f8c33ec88b1da10fee4f8867c81932dbc053805d067603241fd47eb96e20c3c3f540e1883a03824b4c41d07060f92230cb1908c1041608289fe92cf26040d0839292cb292c31f4515899e145246cc8f912a50826104899f127a2364215446788ce0d9a4b0c321129f01041a8494d93c223e4217443196de34ac3e78554885b267c3d381fe84ab095426d4427884e10c424b4427884e10b22cec59d0e9d24fe30287d691ff18c411e85fe88ff249423f48e394c628c246ac71b11a9211e1c18982905f145c5f58512900f1a9c3b888068fcf38042178e09059d07fe0ff899f127a23642374677880a36ec49e86c71b4211ba2e1cb711b3e16a42e142cb8cee0b2a219c57b0c0a19e43eb84328433101410c47e39dda24fa3e4ceed1329038e77680e28eef3bac4ca46818eee1a023a5c7771dad19c63a586808ca71d2c76b42ad855a37e2005c2ad0015033e0678df68c0b033c6fc457b819e002a100c2010af5126e1008652872708046fa420984120e4a177c2090ce107fe0ff8392818302fc06082ee82bf057c24d42cd8512181208bc2cd038d044e089811682c7054c0b14437801a10da292c94d13f90bf617e8b74870b0e145bb44c38a4a130a385ca0116f118d63f186348d9726f45ba468393922de211cc23912d1034e1d880d2893304fc24c43b589a21c2a025c0d9076a073402544a78022253a18cc4a7063114f656d8a510a79003e00789608a5f04ec3e4450f865e08d224dc74f0f7a20ba0edc1db16e912064d784f683b700e475a81db16de264c527863e859719e416541db80723ad44c981d503b510ce4d0828685971a0c14342858fd2085e56e821683b71fbc0ed81bb00723ad44668add042f264c56141db80723ad40ed821703fe34b422b8b7883b738b46d08229019e2dc406680391d6a25e414389a1050a0d0402881ad1b6610cc46680cd0682014440289651b8a075c0ed886b086a179424f82cb16ee259c52286e3065510ce219852f03fe34b422b8b78880b07fc33842859bf20a121bdc0a50e390a166fa891a807300e45ba424d9c0210bc24d41c18266024c08040e18706159a01cc24d0452033c01c8e2d076625e40e081ff1a5a34ac1888237019a238c3658985137a06cc47f8db31b76267c6e2850f050a0c54070840516f103860228311019a2ddc25488470476054c1bd87e701c212024c2cb710d8e0a140ff8d2b037e34b44f381ff1a5a26141688b7708e5279e3f2823b062926165338b788d9707fc69689a7050a28c45338b78849b00e46cf8da1062e1b2c4d383ad1c5a0ecc4c28979049a279c71683b3007209344bc8d9f062e368406689bd0d8e19c40ff8285146234b45338b7893cf34ac0ff86710d8e06b419f836d01a2058a4c2c0cf0ce207fc1428d2d115e2de24bcc00b1bf219e2365c9790ce2033c0058d9f062e368401c8e2d076619e46fc86c7046e06b419f836d01a2063436188dd0d9525e66cf81ff050a34b45bc840513ce18545bb48e3819a0d04028460584e227f201cc3b1007238b41d98671019e002c00686791bf2085c36380d316e900e61d8860503fe34ac01c8b748c0b2dc46cf82290c0a033c00583b1001a19e46fc86c701a62dd2302c3b31c5914d6267853881e714d4079424b8026092a28cc51911c61a4a0dac58f036a16122abc23d0aad153626f865881e718142a640ef867603bc0794813802a00344c288128af322442cd85790a5111a603a81c8816b02d4234452b8a5625e2505c49508f1282601080190622125c048823704f5030e5b780cd0682030a367c3290d9d281e491863c940b2dbc06688289407011c02285cc94031bdc53385c490a305d424b885093ff183c268823d0bed27f60e387b50dc117fe30985b9855e138c2ff42c1897216e416049c393862dda02bc0570fa905465bb84a902a127ee1228b7493f300dc0d848dd872223724a7c01506fa253a3d7ca5d0f5d16de2268b78838b0ebc0e285b69397272c5b74163849a058c0d849f7864e170226cc0d709b127ae190845a8c6b1f341b245a7868216c425c86350b4d10de126843693d32dc456b825e93cf299c03e49df9d92160c34249c58706) (ReplayFast.packedGroup 6 0xe943a286eb03023ad40cf805f1e320e5407581e70cfe2784167848b0fd2212c71685bd1f262534299818b062a0ec420b84230a023d0c1ce8156891713445b88177061e07f44d9831484430e5411043dd8fce2de417683dd151609c446187b887bb10bc68b82ef1bd6033c26981ef1b662dd41da809d060e367c2158df316e216a44f082cf1c5a0b2c4a686811d6a3af43a5897916f215fc24589530cfa1344307885b0fd218c41df8fb51f063e4c7a182f51a5a3c6438282f7041e3c8c787855b01e622442cd8874860f0ed42688237061e07f4183871900ca054a1ebc3d707ba144243ac3670ae219823f3cdeb1a2e134c6f98e011c1210bc3f388f91c59214668b8850834336cc68b8b711b4210ac0d047e7924e1f9c142899303a91f9e49385a91bd6345c2698df305de033c0f787e70af60ba43408fb51f0636cc75a8ebd0e96241443a8b771e0a26bc1df86c913123d0c6cf8f1912a610ac3378f0d09663c8c33c82f70d623e4c4898fad0c020afc7c384150cb6156c32b8e2c922f2b044c389a7104121d66f58d1709a637cc17780cf03de1f9c2bd82e90d023ad475e874b120a249c2d48b791f6a3e0c6d9857f0916254c33e83bf1c5a3d0c7c98f190e0a055c17b8f03041e1b247918d9f1e1e10ac48b46b5808621d2245c7e915de267453186b5091626b2493cb7102ee08f41da809d16ea0c3c38c80651366058a00fc341046e007c01085d71792250a48bc6570ab510c668b84308d93188436449058b06184243ec85708cd1fce3f981d08487292417a8a3716de1ccc4ee41a192fa0684121443b8ada10ea428cb6f1a561f3c2e54607859e10ba05bcd2d129a181c6a18d4111221e8405b443b8bae10ea3cfc1530f3d0c7e2a086e7063e245a339c74f0ce51f264e08b748f3f1e7c38787fc8ec31634448859b138a284a39ec8910b3628ba207c349081d14a62cd80f28487345c4be870d0936090c0b085288a6f3e2436b40af83720c3c310858f015e14da396c5b50b4a19ce3df89e88a6f06e418781770fd6215c29b461f89f20bfa30ec59b14721822303c9fd1456068410045af95ae1fa456343ed8d520fb2269c2ef09a516ae15687d6894729f4420448b8e3621f2004cb4100110d8e0e48597090d0ce656e890509ed0bee1a4861c85d72de45a1876085771e2445741f78c0e07da119c50d0f91083e4898fad0cd21a3412984b31f0e0bac7cb82ba841b0efc7c18f930eca3c6c2bf868d05f221420f5c0cd060907a655181ea837f3ed433441a79d6a26bc107407d8e2a01f208fc11f09e90536396867280a32dd411986470c9a2f7c0df8b7914ce16ec2688051067e0634318836309d219d424780a906722dd4028833f04662f7c2dd84d10c62063424780550cea13340df8b7914ce053439e8733041a28dc2d58a3100c200fc33382fa829b2ddc5ba8051067e08cc5ef85bb09a218c40c6848f00aa19d405486470c9a13a40a6854306c60e542d784cd037e2de4533861f0e7a08340d38061007e1b9c251848b03d20ffc1a8899310990ce602a814d072a2de44eb861f142e0ce40208075043a1b9c25281e907fe0d4217dc9a706a101460df8b7905ea13442dd8363072a0bec5bb8b79037e299c3a2802516ea0cfc02842fb8e7a2dd2119cb7904660bd40df423396ea249c11982fb067d08ce5ba8bcf0465249e1228b74923f1e242d543eb883e12941f548e38f6609c2394c72911c51f2628485668eb3291c4938758837f2dbc5ba80cd068e0c441ad81c3037e13442dd853912221f2206ec18d0c6213a406e891e927b1fa43c64487890e12345c248a595ae2b742d184e484672ddc5ba80d308e61cf4119468f9f061a3a3e4c0c90f91216633e87018e0220e2428c4b305ee20e67c18f93077e21423d3c60d10b1119e2d08466841f254c3d34183841e060c0e4473d837e034c5bb84730652288c3f2468f8d1e1cf4334816510720b22150c2a108f121fe0b282c88f4f3c343b24775876e1dd23b2c66f1e4612cc33c887e870b11e41c2876487bf010421183de843307fc3d3821890ff1a7417b895690a31ac44ab483988061f7e1df86b08dc33e1c347469f9b7624f2175c2eb0d3d1b5e1758f9c8d6320e434f468f90723e7233ccf291e7919be793868e8af715ec33c400b801619e22c9cfe30d61162e7f1866e82cb3f8c2c5415f8136164a040c547105e0204395401b8036214208ac16502bd044e08a8112818f097445280c6886f266443f4429944a2dda213c889144d04fe38d86d6824710a4213412181ae10da08ec11d0242048a09dc13b027e1b823c8c4cf0f2110d659284348a630e4c29842018726080226ac7df16f108e626a823881a70034069439384120e4a1d4c3a916e10ce60c6872b0a8616ec2d7841f08460ce44b643cf80060d9c3f085a3079d25de04584e092b708f4307895a8c6f16ec31b48eb916e08d22fac2450be9220e44184f091b3382446c8f0c843308644cf48dd87e61a3243ac5a1137916962da88750b4918f6475863c80d3029c034832c90ff298c4bb89be86a718b41a982c08213063408447c98d8623740d847618dea1712398c08903610a3616c895882ab05544c2828d0ec10896398887f044911b653f846c8cfb1ddc33e87c89473350c3d18d40946b05544c28b86945f183c46d8366923b183c42d48db8c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dd45b7888f018a292403181230e360bb44438323134e0602031c04f16ea03cc03185a901e63e4c062857f0002160c75a8d1705de37ac05780cf09a607bc33f8e2d134219c4032888f1d92241c3088f43009e0efc7da8d2d16de37cc6d98f830bca06d4000804f16ea191c32680650b5203cc7c980c50afe160c75a8d1705de37ac05780cf09a607bc33f8e2d134219c44478ec9120e18447a183bf1f6a34b45b78db31f060e1c36488f11b3e15040ae83bd0572254c2ad87771e1e0be417b820f1e323c8a0dacf0308a61cf42aa894d12a63c3417c82f7041e3c647914063848a018a0c0c34103b213b42ed85eb0bd21754584808106ee11142eb80a90642136c3ed837282472a2c138871f10e503ce7c980c50afe00042c18eb51a2e0bbc6f580af019e134c0f7867f1c5a26843388065111e3b2448386111e860efc7da8d2d1be636cc7c185a10b462dc46cf84f70b521fa4237894d130e254c5748aed0eee03cc2ad8f0f05f20bdc1078f191e4503ce2378deb1a2e195c15c86c11a86350458f846080c72dc418781770baa129c15f87190ffa088402182f305c6018c01781fa818b3c140008065111e37ac68b84d31be62ddc3648b710b5238b46968db31b3e11bc4a689531e1a160c17780cf03de268475a8ec9120e114c3108387015e19fc33886111e86013c5ba83bf1f6a2dbc7c18f930bb617942f585e90c9a191c04080c5009e3e0c5bb80010b06345c1778deb019e134c0f789a11d6a3b244838f0508a602bc33f86710c2237cc5b885a91a5a36cc6cf846f129a254c7868f930c8e19343f486210b2e168c78c8f230cf20bdc1078f2f1e62276c2f7849303322184459898b04f1031632c88f10a82150c0ae82b909b2156c1b4865d09ca19e425082f7033222cc107827708d63cba05fc383092d02be067857a813f16341d78383083a0fa2032c04f055d00060008b748063108c35a4001800201f45338b788003013c5b780af16e205dc187809f0c1e0914268871910ae264c4ff834103fa0194426881907aa0db40db815306520e4406280bf16f22ddc00084c9111e00c204fc09f009e02bc5b88819132624340ea84f70b422dbc1a08237061e05dc307864d0c8e17941d188570e260a8c0cf880e815f013c0c080f3048a0c3c38c809f15ba1fa41b885bd02ee183c42b83a309a2191c32680af06ea2dbc4eb881907aa27fc48881fd02461f24032838b018a054a0c0c09f030103ce057809f06ea3b2456e87e90b5234b45b78fb51f0637ac68b84d31be60bbc06781ef0af636cc6cf842b13c2181c17489df036a13447a183710b7a2de478c857f13ae20641ea8e2d0682244429c894d025614844828d430d1603cc2598ebf0e4621620dac09f0303264c0ea8284815f2ddc3648f05013e0dd476485a91a5a2dbc7da83bf1f0637ac68b84d31be60bbc06781ef0af636cc6cf842b13c2181c17489df07e602bc5bc8f191e8638b47c9894d0a422834337876509663c3441c872305ee0ae430e8704815f027c4c981d50509027e328804f8302027c5ba84cf015e06d418a83af070e163428a823716f21c542c683870c42299c457883b156620843fa804f012a09ea18ac1b5149e21bc5bc41b58302027c5ba8b6f0f222de42c683870a2a1884267885b111e07340e583af0b62091423983290fba17fc043852313d502be26785b10c422dc4057868906fe06d412085b2852705140cc412b825622a40e4409f813e0e5a118c2b90ab506e619081e30e9d027e5bb809f05ea2de204fcf031a2e0bbc6f580cf09a607bc0dc81811c5a26841658df30b5236cc5b782311b3e10ac4a6868107e62ddc5bc857f1a5a183c26783bf1f06216c3b082b91d7e1f8c3468f43111e12cc2b08f0d05f20bdc358888f16ee05047a18b75048a15fc5b783bf1e063e0c1a0809f1e32156c791865b04a6197c7c386630dae3ea47d6856308060b547c9852a833f1dfc28b8145098d050655d88870f7209c204fcb7716ea133c1d7858d0fd2275c04f89930f32132c149819f16f2065c4ca8895081d04ae5b78141025506e60dc8b6f16ee2de4524886e837306045b8858f099e2dd40dc830f0f3219ec1dc83b70e1d06060c0839684f709d413d832711dd0c1e1898420857f1344122860f02ee0c3c43e422196e205dc18785a10f3d067e3f4892310c60ea20c0c7e716ea2de45a18fb51f0637ac68b84d31be60bbc06781ef0af636cc21783bf09a218c41da8181076a02745ba830716e2067c4c981d50509067e2178d1705de37ac06784d303de36cc3f38b75076a02741838d9f085637cc5b885a913c20b3c71682cb129a1a043f484d1077e183c5bc8fb51f063ad442d8ebd0e9625e41ee8f05131226bc7a18f1912a619bc78684b31e4619e417b86b1033e3e4c0ab89130bde18747d68601057e3e1c20a865b0ab603cc6968715128e22bc55a884a833f0efc7c183dd16ee3d0c2178d1705de37ac06784d303de36cc3f38b75076a02741838d9f085637cc5b885a913c20b3c716894d1d6a3c144d782cb0d023af43a5897909a23c6433784b31312254c7868f230cf20bdc358860f10b61fa45bc8b431f6a3e4c0ab89131e5e0fc42f7861d1f5a11441908601122e0afc2de8f87082a196c2ad80f31a5a1c544a388af0e161d744d3822083032dbc178843114ce1c5422b89470dee) (ReplayFast.packedGroup 6 0x132033c05d0b76060c24b837a80672dbc1a384bb16f2134430785bb11760e4432085c91136062401981450286108c027880d00ce17d42fe864713cd01565ba800100aa05dc0d685a1061e081c15f4105831a0cfc318806e80ab2dd45bc805480b70c2418340558002003417a84bb16de01742dd8055084608c427c804d0846000c5b882f516de01742dd81d90212048c5a1810507aa24344d388c3111a105c24c82fa80ab00040068b7105ea183c268885b16de0d1c25d85bb00aa1c7c399871b04e2062425b84b9121a269c4d188c311be0acc00f805b02f221c2026c7e5009904165b7805d1069016e12284d10c1e20bc42b85410a8622ca02ac2f516de0d1c52488430646269c0c4822f0c8100365ba800d000204142688b770976070c4fa8630809f15042cb821e801b2dd4000810516ee2de42dd805b00aa108c1188d1705de37ac06786c91b3e08240f7884f1e0a3b2471682cb13421a141f9804f097613442118b77070e16ec0e2834709f2191c326835b01e20c2400684eb13ea128431389e70dce22fc10f404f96de34ac3e78a6700fa08844a98a1b1e1a013c1cb404d86d20132082cb750002016c25d81b716f22ddc2dd8055084608c41c38104836f016c0db80010b76015421182310fca12ec5b784f916ee092c05341b78002016c0db423187220eb420b41b796ea12ec2118b77070e11cc0db8b75048a2ddc23984bb068e13e417f85e901e2023c46041b796de2de4082c71508ae21bc45784ab134e13ac4fc835081e30da41ec40c5836e2dd202dc05b16ee08c478c8b7907e203c438a8f4309a2345c1778deb019e1b246cf820903de160c3e78f051d9200047c18b751c5a031416589a11f6a1a141f9868b0966083475a890708a61c1417b868f1f0e094c7918f0d12a6088469581c5020908c65bb862109a2216c00085bb098e07241c78638830727340e4405b96ea0004078805b16f22ddc04a80210c4221bc44c849500e2044c11b833f031a0a7a02dcb79000203c45ba84bb10de12ac02d4113968615aa02dcb77070e16ec089847309d6016a0bec8e1140d044e2688b770c42216c1c38a2f064207241c7841706d20eec27540f181e2044c7da8b7709a200045b7805d1a5a188478285bb1d923e0c68b82ef1bd6033c5ba8e2d09760d1c0be8b791e32367c7a1820903de0b2c4d089df07e6160c239885b09f214040c4868b07aa12cc0c189931099060e75a890708a61c1417b868f1f0e094c7918f0d12a608844488631031a131c29f81c881e30004078417d868e060a078c4d116de01745bb86210b762dd425d8245068e060c5b8847310b613e411885db0bd2191c326818907aa243425b8247134626945bb824509a2188418480f10dce1c6c13882b3038e20bc0bc8263099a22340be4247818e18da118cb7509762ddc23984f909a2188442d8347048a0d4c10a830105fe0c240e187e50652023c043847d06c628ba0c4cb6f00ba22ec036861a83070914310817705020c3c0d688570305044e5bb8b6f000206242688b750226036411884f8838b2dd425d8347038a1b3a118c3290ee908866f58d9f0402088210ac3130429088647c842e841b299c03e415d9bd634b40ae41c581b2070c17f41b7861e1b2a0dac24716e90606024880c818b1944062415d83fe37cc70488f90555044e5ba86510f0103ce07989c481e32ddc1c3860f146e20ec2b28849113a09ac078882e81e705d41e5882e818b135c0e2407994660c8c4d382a480c72dbc2d0860f09a205dc28b84a70c9a191c15f81fd063e014c27c81450e11013e22f8fb51e860efc7c18f191f261d92000c001111e2de2000c0c500021b245bb82f516f10006000804f00c601e468b8deb09a637cc17780cf03de3ed40628db30b4213445b7873d1a5a155475a82ef1bd602bc33f85831d921a143648f0307e62ddc71689a1016e3d0c4a989af1e1a0832062c04f00c6000403c8eb51a2e0bbc6f580af019e134c0f7867f0b063b243428df31b662dc46cf85a90856278430389070c220314079894d1c5903ce7648eb5120e254c3bb8b791e863ed41df8f8305ea3c147868f191f261d92062c04f00f2258c7da8b7901e6018c318860f09a217dc00085831d923ad46f58d1705de033c26981ef16e216a46d98d9f085637cc4f08607120e38b44a689530eee013c5ba8f430c9a34b45b780af0cfe1a143088f831e3219bc25980c51e0a15fc22c870505ee1a3c7c382531e463c3c2ad82b91a863504448859b0e7a052c0a484c7022622fa079cf031e3203167c180631e8600042c18eb51a2e0bbc6f580af019e134c0f7867f1d921a145b885a91b66367c2158df313c2181c48386111c5a25344a987770cde12cc6968b6f1e1a3c8c33c82f70d1e3e1c12984150c3a08c432d40798ca22dd2031c063111e2de2032c04906a1018e031806505ea2de2032cb7516f22ddc0328e2d0002160c7828ec91d6a345c1778deb019e134c0f789a1120e114c0318715009e299c51b8a5116ee22bc057867f0d0a0fcc7a18df31b6616a43648d9f085625344a98f0d0ca23ed41df87e914ce00245bb883b134e18841c38f830bca17a4326864708f62124275861700f22294272809b0642165c1f38f931e323c8c33c82f7041e3cc42808493006e23a44688ae9061a2c2456340658d922dc2031cb79009e)) (q (ReplayFast.packedGroup 6 0x19fc4d3868507e61a2c71689a1120e114c38282f705ba081c7918f0d12a6088401988910b3610ac6d985bb00ba24440c140ed96ee292453e8b2305da03b4360889f109a1ee40e383fb105503161878a4903560b2c0628323146613e44d3822e821f2c9c091852c8207221c3dc84b481ef1fcc5bb40f59b3e1344307885b0002345c0ca839281d3138c17f40c196ee2cd429d4079911e2de2027c441009d01a675a897480ab2de45ba82511c5a18c47008f0316ee3e4c68b82ef0afe01a46f580010ada10ec2eb80cf015e09344d082e900f2194417a8fb51e86223c764810307e603045ba807916ee19444478a4900d200041288631164629f43b580f501d22dd4128863100d201e45bb8651111e000402a85d714922c8c53e856d06420c3c07b87e915ae210432489a70626010c38c85a1119d03de7818b7504a218c4034843b1c5a345c1778deb019e09344d0807916ee19444478ec90002015475a890708a615fc17a8b230ed6292407a80eb1c0204442698df31c1236cc0a189531e1a0be42b680af05d2175c08183f30d1a3d0c17b82dd061e34b47da842f1f2636840d0890b0ab61974129899107da251438c85a10b3611dc2f640e996e21fa456b874f108219244f489a70f7e03dc18940c181463ad448384530d1a03043188b7504a215b468b82ef019e09340578e2d13420ba42eb810307e610ec7648eb5120e114c346842f1c023e4c08884d3066237cc46c40c19b3e05744a98f0d0661028e4dc8225005101e61cb8b7714922dd41288069111e1ec431885d70ada00045918a7d0ed603d40518a490c622dd412885d70682161c181803d0522054c3618079075a0de439240a396e22b5c3a784fb13d21efc0e8800303920c4c4aa89a7108101a63188b7504a2175c2b68b770afe38b47818d1705de223c76480c10ca20bd47da8f431a5a29240348b711b3e170c49287e90b5218143eb8433069a26840818f83032a0fcc16c895914361a3425980e916ee2dd4060806916e21fa45248925069a134431882510ada175c30783cf06421b8c59385e901461864132832b104a0ddc2d185770a9a1444024826f07ca04841b440e990720bdc78c870480d32ddc5ba80c114920bd46968f430ca23ed43268647111e3b2431882510bae10ec2b686e30afe38b47818f931a2e0bbc0888db309a616ac21989a102060fcc0348b35066a1dac25f80f50f0a3ad450b80eb120e114c34680e90bca29f44bf86f10b4213dc4c684c681d30cc4786895312b215546a18d410b36052c0a481c904560d3a034c63116ea09442eb834101ce129c268860f02ee263c30c82df08ce17dc41784f9014e01a42a08293052d03065ba888f0c6209442b68b770afe38b47818f931a2e0bbc3d88f4305ea2924696810f16ee223c5248b7504a21ec4318856d0bae0c8437183410daa161c1218303007a0f540d981530d860da41c884a7065e106c1b980c10ed603a2087cb711b3e170c49285a90c0a1f5c219834d13423e0c0ca83bf072e0b6405189591d6a05fc7da844e81d303d42de80e900be043c3a7820b05290d4e4928a4904c90d3e1c78846832b13440ca873c869b2dc45bb8ad7166a0992198c2f905ee0b741038f191e4507ce58d81f3086901ee5b780a5052e01ec19642c58db204fc19882c485f7249417d426596ee1b8c097856f0699007e00c801e846f1f743c842318e5a2dc20bfc2f516de25545ba83410b620ebc524856d02fe0c4c03c83210096014c38b82310b8208dc13280a709cd04465ba83410b7601740c680c5069e06b4088866d071e22ea16fc03d02c508d61d8834481472dc44928b2714aa028c11a82df0add0c7e37e812e85c72dc449282e2862b0e1c310885b062a006427a417b96e2249438a8a670f660f24457883b10f22acc3cd817a862b007c263851b11bd0c4e2eb88e4861b168c4c388330b9d09ee5458a890792230c1e4827a86131a9449282ab1292101c34d43078d8a058a0cac5790b4604ba089cb710fd22dbc38a8a671686251c341815b022619cc0ca42df93560b7a180c86310ce167210cc21909a50bfe1d78594846f08dc14d82650b810bee43286a1138d0b8e3fb87ba848f24943528a4f048d04563528add02290b2e38b84648327064c25642bf94fa00a215acd1716de34ac3e7849a843f26bc0b08f0d043d0ace6968b6f0c4a14a2155ca4f124a1a94142824704e109de7008d171a560e4c13b429f87263822148cb750e2e1c54372428196ee1344318850e84f711c40e342798c06189c2dc42779c120ad2135c1b705ed098e23f8b70848f1b641d041d593260752112c71f0e3613ca0e2ca4f13260714519421f8e0a3c8c17b82dd040f094c4c886a90b260b240b28669077e3eb20e2c71b0969070e32e843c836f13bc33c41619e3219ba0a1c2ab11f1044e5b78a670da103ce0898b7881bf2dd427c839e80cf0c9c33d4055855e264c208404d82ee183c42b80f310290006000888f16f100ce68b8221112237ac68b8d9f041237cc5b8894d0066058411240339bd6345c6cf82091be62dc41108a01129900362cc85110a2e037c2a981c88003003400082f516f100065ba800116de015430784d110b6003401983d5096e12e442688ad134e091425d805d0b760e5c3188647009a0c84148837a809b116c118838f00ce013c0cc871d014e) (q (ReplayFast.packedGroup 6 0x10c08881430296170c302857b1b3e11242ec84730b063b2403c85a91e322de47a186511f6a19343238bdf1d6a241c0b086850c22028c05c8e2d004a25642158db30fca0d0423984d1070e16ec27480ab12da013c2a1821d00c200fc0788b8504b2128427e40b98222160c764806d16ea345c01980430286052c2e182ef0c0a15ec75a81610d0a18446cf860d09a21764040844900f216a43f48f1916f20e1c7c189251e8619447da858110ba38b401288f9017200cc2248473070e345c2cd842302d234b42988db3097605ca05cc0af0d1612cc41c82f70e0a114c78282f508ba34b40bf8341006611cc26883870c9a191c5ef85bb0fca13a40558189060a150c1ea84b701722274426417f9b66065417241738fca03c20b4c44914ce1c54440883b134e234401b83e682c30ecc716415d8f6a252a0a5c3870c1a168447a803d0651050e0198b7517be2542088c88f16f1028e7648eb5120e0efc7c18f9312a6069c3bb8f0502c2028a057c92507e2182426386a10d25010e0368079124a2dd47a186511f6a2f7c0198f931a2e0bbc56b87c302223b242c1847316f21fa42d480af05f63ad40a48e010c62010c6cf85c30d720e6c12f86050fae16d402488690af619fc342814b0892178c05581851e3236cc2158a291302241c70486110d16050c38d815d166a117423188430692269c47983e712de06e20aecf0508a61c1417b82dd040e3c8c786895313fa38b20a1c1110b063b245ba865116f202bc75a8d1705de010c2e186050af601b403c81490fae19fc34285a91b3e00cc23987c315ae1fa412f8869029611240558db3085628a448386111e322f7c31885e3030a24941cd804905f61ae42da8f431f6a3e4c0a189a711a2016406c8e2d12b2254c10f8f0505ea117423183fd13a9052e5ba803317be2542055c5bb031a1f9439c404396ea01b4328807916f205241a080af0fd200cc088847315ae2f7c01e804303b2054c0d886c30fe207c4012835a8087050c468844915ae1fa40a189a509e61924019803d11a2035c4d380ab029600f41a087e9006611cc56b892502ba108c029804303ba07940a98075122a04840a389a7013612d438f88aa82bb050c4d388d1122a035c0fc836c8297022446f4143924a050c4cd41498fd22b5c49287ab10ba15cc4618143896a1c7c34c8211107a271a088cb7500f2194449e407980662dd45ef8b7100f103b63d5885d139e03aa05bc85d016d02ae31880ab145a0612059c18d0b7602ca075ca67128e1c5437b8a3310f21acc16b8710816f230c42687b9038e25ac0b48884815f02fc38f80ec814712cc2bf870080f300f405185e303fa0ca2036c07916f200045ba86510c9a3d0c08887e901d601b478280af16ea00cc4b1803d004a02da057cf191d92160c75a8d1705de37ac05780cf0b8607bc33f868507e6000471689a11be6367c2d487e91f6a3e4c0a48033004a1fa423989630b76052c4d289a3028607643f28305064e063439c88690c861f6412c818082971fa401984731082266c53f8a81107e214c4f289e9042205e4173825903b220343f281b1060a0c9c48141499b6610ac4f88953043e3cbc7988a1d1442286450f874f13d22a4454f87bf0b5e1e5429e85b515da2e1c491851e818b1a64203821080db00043f480eb1d6a16a47a18fb50b063b244b18d1705de37ac05780cf00663e4c2bf82f51a5a38b4012814900022b5c08189a3134a269c17a8a490aa200cc2398963068e16ec02e806d12c60312036c14303b21a1c38d892f0fca1ebc1918a65103a0c141f7806d084a016c19087a30f4a1e840fa81e7170e21540e88ae903d105261d98db309a61a146f981ef1342241c3088149006600f405b41499b3e10ac4f889530eee058478c870505ee18c416e82071e463c3c2ad82b3057222441c384d112a22444263866108b22fbc4af41438fd22b5c0e389970f6e20fc4f4411180662dd45b8803d12c6009405b40ed95aa0712075c46d005202fc54089e481832dc430983870d1216842f681530fd502fe52782a6816f028c3e481b30651028e30985f709b21b0a03cc88f16f1015622484d8806701e45bc805516ee05cc019839680f300040198b7900aa03b41cb40339a2e0bbc05b85c30c0a15ec0198b71124a1fa402a8b7516ee2de442e80a31f0638b408782f51a5a29247a186511f6a15fc78c80790b063b2478180f51236268417489df07e61a2c259883905ee1c1422989071d6a26540cb88eb06d502de68b82ef016e134c302857b1b6601545ba8b7716f200cc42e80a30b4213447c18e2d021e1b8c17a8d2d14923d0c3288fb50afe3c6403c85831d923c0c073873d07121e144b385070c4622d445b891b1422268407582e913be0fcc34584b310720bdc38284531436241c1728eb51b422b7435287e913b102de5ba8b7717be01e406240a396ee03044e787b90e7d00ce5bc8b7716ea0bd46968f430ca23ed42bf8f1900f2160c76480551e063e4c68b82ef1bd6000406780af01463ad4076803300aa2de45ba800101da2ddc32880a31d6a345c1778deb015e033c17a8d2d1e863ed45ef857f1e3201e42c18ec91e063e4c71683b30d0a0fcc34580c51b66134c6f981ef1342241c229870505ee0b741038f231e1a254c05b85551122166c1d185a1017e17b2019cb711b3e170c56b81ef0206) (ReplayFast.packedGroup 6 0xb843e580ab0eae15d201ac4f90362016401a83d106e6105c1ea890d072a0bac461406b8c1a1e442c682370436223c12d86a70892035c24e8523011227aa02fcb710e3e0312024c5b708f9010e68b82ef006611cc5ba8007009200fc5bc84270c1a0e1c02f806b0b8618145b885a91b3e01d46d9842b1302246c2bd8e2d13420ba43f4892509a20efc42e810f1e0a3e0c4478fb51e863e4c42d81951e32010c0f08659118603ac2d18d2d025e0c242b782e50b6a084a021c0070066012401f8b79084e2dd478c84730c1a0e1c02f806b16e224943f484d110b6065468b82ef0b8618142d48d9f00ea36cc2158981123615ec71689a105d20efc42e810f1e0a3e0c4478fb51e863e4c1b481b103a6010c15582710a4a3ad431a89a302ae03ac69682e480eb00cc2398b75000e017c3f283470976187a035c03d0b4223d40d8405f8066001c5ba860d08920dba027c1d50509012601f8033000e2dd423980010c26091453e8b79111e01843d8879500922104319888d13461b0446180ab13ca2c740ec86f505c2057c3d783c3170e24d4491802d0fb2190c3a4817d04e90126122861308e62dc403c803d061e153c0d9815309f20ca42c38087011e092c08c810b064209cc08d841903be075c1c78468805b00f40a9854e800f00fc01985d50bd217942ed85eb08e62dd4323864d009202545b88387124a02b4040800716f20d04016834116f2028c05280d9065a01ec17a8076805b013c5458aff161209ec01688c3027e0b1403a80a902f20cb414b882f0fc202f43ce402d95162a244f2827b0fd20d04492890d1466159404d8075005a2494108869900be1a4c3b6828b0a8a049a027c09516e200fc0278b75000e1fa41a0803316f217542ed85e5015a020402483870c9a191c23985eb0bd20c8405789a7134a268c144803703b21c6c1e4813f0152095419684f903620a5c02c80bd06e60f5425b890f107601ac24140af809e00fc2ea85db0bca02b40408321055e2dd400380950bd62dc4019834108e6243427b864b0b46198429c86a700a613d420983b10a4e0cf41a2402d84e204fc16280a902f200b43f0407585e608e43cb406b81fe227201bc9a70642230c1b2818f0e560a5419e881f0a8a131c46884f500a600dc25b810d00ea02ec3734007815a0efc01f85d5009e176c2f280811f06345c17780951b3e0824302857b00922dc44928033055e0e1c5ba8f430b063b247da85e91f262de45a1885d021e3c143f485a91c5a001c5448a8b03aa238c13889e511863ad469682110d3228cc486816101ea017c355881b0d2612ac2b28685123601ac2bc85ef0906026c1f989a1098e11343b68907028e114c09680a908963c641ca870511760bdc6d9820f05ca1cda003c09516e200fc15787e916ea01245bc885d111202b44928033070e193432385e5105a18d45908b1b1186213427b8a5d14ca21542d186fd11ee1a9c00381790a861b9c21084a104c102b6024809516e224945ba803f055e17ac53e8b2505c62b5c3e18b79084e1fa42d784f713d2268c4198289058a1c1a04ac03f00662dd42f485e508e60252051c34100de062c27c8730812b136404a406d817e1912024cb75006611cc01f82af0bca17a40008a7d09b202545b887e90b5e21044d180a30092279420587b70159012601f8001055e29f4027803300da2de45ba80a30156007c2f284730bd2136404a8b710fd221044d385db0bd6061456b864911ca007427a83d5064200a42d78aed0f2a1ebc41d8a3714a20f0c5c3892309e201241a840ad906627a2055cb1716722c52051c04f16ea01b400f803f055e000453e85e5006611cc2f484d9012a2dc43f48841134e176c2f5818515ae1924472801d09ea12dc1ea832108b60e541a080290c9a191c58385c50152064419688d1033200dc2cb83e2812b00f40fe81b080db00fc157800114fa17ac2ed85e50bd217540198095007e0abc0008a7d16ea00cc239803d061e2de405187e90c66210444689a31186279403640a3807e17542f485eb006611cc5ba803d014600cc23980c116e902565b887e90c662b5c2d787951082192457689a7111a268c46189e5012a2dc431989a313ca230c44687e914fa079c0568b79072a2d0c36087c10dea17142258b1d162e057c1aa847d1246147c226409596f202ac36087c10f5e025403b8b1d162e031c13a83c3064e190a055c04f007e0c8446f8b7908b600745a186f5072a10e427a40a3861e021c37f885680f30c3c102880b011e054a036c1d90dea06c40af816b13750186576855e809f223c5bc4043800224943f48f2f1e6202bc5108a1d0006108c01b81d1022a04bc2d183e4807f00cc5ba803f09a21a4201fc0331a2e0bbc0368b7517be194403c804316f204440a185d90296170c3028341009e00fc030806d16ea2f7c3288079008600cc5bc8111028617640a58341009e00fc68b82ef0b8618146cf844908e616a43f483870c1a249442e8e2d004a268448d898101ea10ac6968db314ce1c54440814d0fca02ac18289a3118621a413685250f6a22f412f40618fae2684716404f8066183426880810fd20e1c4928a4f132614bc12386a515ba083440c80bf06721f1c28c8371109a27940cd81790a8a16f41ea89b5058e0f5c095842507821d8c20d84f501361b8c29382a0807f345c177803316ea)))) (q (q (ReplayFast.packedGroup 6 0x345c17787cf1a560864302803f0fae15ec7008deb0ba210bc16782e90c623e4c7a1886f111e0bd438a82bf14a2290c3338ec913be2ddc78288af1d6a160c4d38b75120e114c011800716de1c545ba886f14862944533803f047a0004318818d0b760cfc082829d0cea02a41e9878f0ea21d3402181b5035a179405980dc80872dc456b87e9074e13c2011cdb30b9627b439a897100b206dc17b82dd013e1a74716890b00f6156c32686470bca17a40e1899100ee017c16480671f5201d443d8387008610a45b88d9f064216a43f482db07d21e5432f8597004501ee7c9803f1c02345c0038b6f0f9e34ac10c8deb0ba20bbc30287d7085e0b3c7648eb5120e160c78284530af60ba44ef8b7713da1cd402c8971036e0bdc16e869d08e6242c2ad81c3132201ec1c384eb1e320c1c5b88d9f0b5208fa04fcb6f14ce1c540aa8a35104e24dc376819280f325044b88059036e01e2036c38f098100fe5bc803f013e0abc271806d000e2dbc1d780a3000e00fc04f82af09c62dd417f8112814700041c3858d0f222dd43cc81bb08ae05ea04fc00716de1c5401f8b790dee21bc5a187b314ce22bc528888d1346251c4138009051e1d3409e86bf0f16041c41687cd0bbe234c45881a900021e543c3407b80ea01ec02f82d500ce0efc7d4406d96ee001c5b782f516f100fe5ba806d007e134434840599e320162047c8770c0d01b65bb800716de0bd45bc403f807e19445ba403f811e160c68b82ef000e2dbc3e78d2b043218142bd8f931e861c544a3806d1f0600041df84d116f23c6471686f705ea02fc533882702b60bc408e80610b7e21747828eb50f263b2443c81610d0a1fec24f8b711b3e249401f89a1120e114c02d84b30d3a0194164816500ee244c17b87051e5e3cc42da8a1f063d01b60038b6f128e1c547a185831a2e0bbc3e78d2b043218142bd8b79111e0bd405f815b00c23b247828eb5014619fc34280ed1bd6027c0038b6f16ea2de4076808f17be01b204fcb711b3e1fa41008e2d0c0e088439a809f12e206dc17b809b0b6a08c435c81af0a7901b61878613000e2dbc38a838709a205dc37885a1070e215c03684c6815b25c4135409b8e6a25c47a18f93013e06dc46e809a8147345c1778b6f0f9e34ac10c860503de00fc6f581491b41027e38a8653135e25047828735149224cc764409b85ba156404440438b4210a4021407989660bdc03c409585ee070c044408f96ee001c5b782f516f102264c886a900ca0b240b283bf00ed021e382806505ee021c164407992261ac403c807710fd021e489807702c9020633b8405085901ee7d781be80f33eb42c540779f5a06fa03acf891f2d01ae7c3866280cf3ed44bd40659f6a164a02fcfb50cd5016e308866e80b3038c337405587e619ba025c6110d150126071868a807f0e4c48d40379302246a011ca1511d1006e011801a806b027c25840338ca203a2004ca73001100b656d8758804f00540904007806a009c019823d16f2001c5ba888f12aa169c1a085b1075e11cc2718631003e015418982a50fba012c25b858509ce16242c88198804f00d43188007007e00cc7c98d1705de3ed42398b79004e3e0c00083bf09a2244411e8b750d7a0d0478c898902963d0c5b88d9f0b8616a43f48925009e181475a857b02c238b40168a8915162c2413d89e51a5a012455788c3025e15bc369813f006e07440548f05000a095452486410d0e0c8c0954049806a38040198027007e00040038b7509a218c411e86bd02962dc43f489251a2e170c5bc802d04f634b407a8e0915fe14f45448a8b13ca0bbc49f8e2d134218142bd804f1d6a05847a189891e3224441c3860d1f6a21344218a3314ca3c142558b710fd20efc7c18f93003e10bc19083cf11f2055c2f785a50f7a11d409740379a2e0bbc49f89a10bde15e41468156805b00cc0038049134a009c000803f13460a2401a863116ea0d0416084d1047a1af40a58b710fd22624488860d16f211cc00f8215006e0f2409f80a904aa13e401640498066001c01384d1006a18c411e86bd13122dd40a58b71089211cc486864b09ee14e42d18235062900b631883410bf213443b38629052e0a8c134819f0fc2051445f4027807e00d45bc8b75005a2dc43f48a7d15ae1e542d78aed1082268c15f89a70c92223c11e8631003e15b41898321003a0a941ea8049006a00cc003803f047a2de45ba888f005a2dc43f48a7d1082269c318801f15ae1924189801d054a12e425b83d50ada0c8422d839500aa0d0415f8473160e1714054819104aa18a446880df037a009c459859707c50126055804913ca28dc3d7883b14a20f0c5c3892300ca1f62024cb7108161edc419825e805b00cc0038b7508e601540164043870e24a42f64035800e00cc2398b750086138c1d785b116f201ac01f8b79084e010c5ba8033048a00fc00380e916e218cc1d784e30b622b5c5bc8473111e1fa453e806112aa00d4021803f0066001c5ba8b79111e25540748b710fd209143098633075e16c456b8b4303b2112406b808f0496230c2ff8279010e02a4486862d09ea079c405832700b615bc2618349009100d63ee858500ce00d40b38059111a268c36080ab13ca2c743d783c30c8617ca02ccb710fd215bc35c8a7d111e18cc486884d159613d40f181d100be045c38d88a108aa) (q (ReplayFast.packedGroup 6 0x1947978f3100f6288450e86a70a261d3c2d1817904bd01960288e2d0166367c11486c7077e36cc23785a9055a00dc4d08a671e861abc259869d00ca0b240b2807712260bdc3828453120e3ad44c988ec80632194356402f800e0e1c2d084d11275008e02880b316f2006c3f4894715de232435b8931045a1adc577899d0dee01843f489090e522b6c40b878b09aa10dc31f8b3d0345006e00680070c1a0e1c2548b6f019a006c5b8816d062e01142d081c1007a052c511884906d21374018880680372dbc066800d000e18341c384a90fd2134437c83110036025c3e8892501861a4431784e10c8e14e42a2848d0b5a1a4c404872e801b2de417a8b6f019a001c1c384a90df20c4400d809713fe030c19084e108b20e3c1d5400781662ddc0068007004600bc17a8b7880ab36cc5b88d9f0b5202544ac402f96ee2cd471680511b662dbc69680cd068219dc02d831716f20d6c40280c3005e2ddc696805b008a2cd456b81e514920cd43b5810305f61e1407b89a7049100be6d0809500aa2562011c02316e22de45bb8007166a1fa456b80b880472ddc5bc82f516ee2de42bf8f031c5a34b4202800d00a219dc2198db300f21f5c4d08681000e02cc5b780cd062e0d041ad88050f1a3b2450d88dd0b063d0c7c98f190e0a0bdc16e8022800f00345bb8e2d00a236cc5bc80c116e2368418b85a10452025434f800712b21894253892b02ee183c0a9808b0ffe256a003cb7716f20bd471680c11b4208a400680511b662de40598b77012a1a7c21982ad0fae2684340857f1f063c0c7a18007111e2de2003cec90b06030c50d88dd09663c6438282f7000e094c79189710e6a3ad44eb83d5140a3e4c2ae802e81832ddc5bc82f5018a02cc0288b79001a38b45b78d2d019a016c06089dc818b3c645bb8b79001a3c0c05980511f0638b44478ec90b060bd42bf8f431b662dbc69680c3019a101433b807908661f5c34289a10d5e286c259870505ee001c1298f2312e21cd475a86310189016e700808713f900365bb8b79001a1eac05b40558e1a1c84315402f9e861a1450d802e801b00345bb82f516f100be02a870500b5003606380d50c8e19345ef8b6f019a2dc42d08045062e183c25381770682030c03981fb014e08ec0458297005e178c13e8139001a066206ac0c716e20c5c5b780cd0b42011426882450c1e129c073817706c20bf41fa88db0706145c19b834b01160cec2a081cf0201031e0638b7716de0bd45bc40c7818e2de40598148818f2ddc5bc80b300a21f1417a80c1877e18c47c98f8316ee15fc06685830b523c0c7168f431b6634b4061867700f2002c78c888f1d9203044d0828713be1abc259869d00ca0b240b2807712260bdc3828453120e3ad4062c99313ae272405740c189a200dc4ff80950ba61fbc6cf846703ba02f609a80ba81371fa45bb8add148a026c3b9828080b712cc02d40bb8082108c1e640b986a62dda059c651072d02be3f48add09a202bc562409b96e21a8c43286fb013501a62378068815f16f4056c87b0cc1026e04d8b708147299c48f409f93ca02fa04dc6a30bb902561ab846e81131834194836e810f19dc6d98b711b3e16a4237895c810326c44d48a3a80f7151c2a482830bdd002e156800a80f302041564075949228da034c87713f900fe7a18a33017e292475a8f050e6a286c4b88705007d016e34e82f71226019403b816505910126024804b0e6a10fc22182b111f1016626883da8087250402d807909663c1434e857f010d00fe17b8f2305ba094c044402396ee15fc781833500d20222003c6e10fbe01941648165077e01da000c001000e19445ba4007800e00045ba847311fe112411b4007800e2dbc5bb82f516f100060008b7880133c647914001807e345c177800716de1f3c69582190c0a1f5c2bd8f931e860bd438a8a6716ea2ddc78282510012010c44780010012001c5b782f516ee2dd401f8d170f9e34ac10c8e2d004a008c13b8da10b5225642aa8db3067e06b41ae4023800e2dbc68b82ef0f9e34ac10c8605007e1f5c4d08ec9000e2dbc1068eb50b06345c17787cf1a560864302803f0fae15ec33f86850002002417a8f0516ee1c5431880231e5e3cc41f8822309a221ec1c385a10c8a0722021cf83077e254451b884d0892111c5278667134e267475a83071d9219fc5b88d9f0b0638b434285a905b226844ac89070e6a01e2000c5831d9200240038b6f05ea3c140008d1705de1f3c69582190c0a00fc3eb8e010af62dc46cf826315ae16a43f489250f860b6414f8eb5030e28a435c867f0ce216d40118e2d13f9008e48384531e86008a004c001000e2dbc5ba825105ea2ddc53387150c620f24471886f0f66115c43c8a511486199c4578473134e010c44987fb16de00241e487150c9e1e5435d80ab031e0e643c38921126e209c1698299106218f2021c4d11202183402185a1060e112427240438002224c3fd800716de00245b8892506ca1ed418688f70fea0f842e681f301aa2b4432a40238e6a02b404d40018002345c177800716de1f3c69582190c0a00fc3eb857b1c0237ac2e8842f059e0ba47c98b751c5a23e4340888f041a3d0c17a8ec91d6a2ddc78285830a42286c39a802500b225c40db82f705ba02542ad890b056a21446cf833f035a0c3c1ad4001800e2dbc004800114fa) (ReplayFast.packedGroup 6 0xe240188782806713440668251068227742f485d506ee01cc04280a708ce2434098402f801a168c011800716e22b74268802f164e00cc4d389a5134627ec55780e10512179c47381850682010c0618321006900ce0068b7115ba008c2d18033001a2dc40038023061600ba019c4d10c6221ec0618321006600a40708034808726744d3856911860d7c0c7806f023e0a5201ac81106a100a6061834109a203340928401014e281401483688067030c31884d1019a02b44868828805f2b5c268800b15ba168c0668b77006a18341c388f107be1dc42a284c70676024c23c80710912093c14b400d96f2001c01789fb1326269c01180cd006600f44ee85e90baa17940218023019a0d04019831706b6201400389dd0bca18c401789fb133a264c4d3800d164e006453e8031084e1eb40c282f514921e1406187d311bd010e03e86e902c60214233403380460d04318802f134a264c4d3800d0032001c5b887e909a201f443d80490fd218c44d289a3051227ec4c989a70ad2010c47188c30f5a0d7c4f180328093030c019832109f61f541a88271008207642638837036100ce31884d110f62584056402f800e006427b80650019006e2ea8466801b2ddc2398023019a00645bc834104ae01cc5b887e9070e00344d389930fa6006c0038b7700460d04066847304ae01cc5b8838709a218c443d860d16f200344c989a70fa626944d182890fd200640178a6716ee18345458b0504e21e24379815f070a171a017c7ad005e00cc0568afb0ad6024c505402f9326008c0668019000e14b43d680328037030c00d400d89a218c443d8b710fd2008c00380cd003213dc5628a89151616f415d80c3005e1984414800d0fa5008e5bc8023000e00645b782f516e22ddc30a805916f1010e36e82cc80472de45b782f500463e0c00387e916de006402c87b314ce0efc5bb84a9070e185401a831b134e268c3e98911000e2dbc3d985831e0a014400c80591d6a1fa40248ec91c5a16a469586771b6601e46cf846f006e2684483845303b61a147c98f430a023c64357870509660bdc34e891300ee017c16480671f521c9c1298f2312e21cd402d83c9059900d65bb83870c1a12a4268800b0b46225c1ef86a70ee223ec2a18429012617c42f0847901ca1dbc038848901e60a6c199402396de001c3d9801900b21fa4268800b14fa2c9456b8427108213ec4d389a313f618c4144854b006a193c0114035831e24642a1854109fe14142b38423083e0ccc247403389a218c443d89fb134e002c5bb84a90c1a0e1c3e986610852024c24885e908f2069403f807109120cb41a1889c80332de4003807b028202043288007075e01f411b81d90f22072c262825b00f601440198b710fd2138c2f3863104ae14d443d8341014e0cec4fb833d052e026c0c783651172230c3338043003200d2040c07b05ea2dba03ec09d06fa1b3203dcb7708e6194411b8449144501960918a4908a901861ac85ce80b3264c53387ed132618fc471848080932bbc4ce817111c62b02021c4cf0b621fa453388af057618c43bc877b0efa02b424781e3031e217c3a78973033a0ada01fc743073500a62638836804b2dc46cf888a801b0da41ff8664801712bc2cf864703ed001e0128b71001a2de43f4800710021d7c43740078622003402880b3004a2dc449e8ec91c5a002c6d98d9f045216a434a82ad0fae2684696805b0a42380404380c316de160c219868515ae1f0c3f48631000e3e4c5bc825109521a5c32686471e32249413188010ade1ae45018eb50e861d7c2da8049007e269c1c08323054900960038025001a2de4059803116de010c30a846d00522a040514043800e00940188b7910061fec01140318682095c239807280472dbc533871510de21e43aa89ca801b2de40058251000e12a40598e2d1e8601446d98f83070e18340068b711b3e16a43f482290d2a10cc15687d713423e4c4a883bf00b23c64223844900c2299c0118a6700f9008e75a86710b0600c404989891d92241c021873500b60154695802308f100c648884d10c1a0e1c25480310b46006c3e989a71099018600580071e322de41df863100a200947c98e2d1b6602cc0068d9f04522dc42d48695055a1f5c4d084331f063d0c696805b0d0200bc75a86530b06010c39a89891d9100c61ef8366805f2dbc1a08b710fd2264c56e80c3015e04d441480bb07aa21a4040831c804702941a0825101b601fc21485d905350036306838704a2011418c85a111ea00944a884d111e2228c23984490a860da403983eb0665002e005800d01da2de2006c0070016008c5b88b6f16f211cc3d580b7007a00340d981530652288a006c00700462dc45b784bd08e600f425480cd008a0c5c1ad800d02da06c2011c00b016605245bc401b8c6213442638911015a20dc19085bd06d206c41b887d4801b023413f810b0201002e003801b00162dc430a820d16f1002e2c180510036003478280070c1a0e1c7c18e2d1b6616a43f48b791e32008c764802f1b3e08a436382ad001613447c9806500a2001c00d8b79001a0094268802f14ce12a401885bd1222095c29c833b0622025c080885d109a00ec4684031870e12a44a387e90062212c5338061029a1f442db885d0e2a24943d7886f0ad621e4528875f167a0572032cd2b08de00dc4d0828713be))) (q (ReplayFast.packedGroup 6 0x2b0c2368a81013d005e1c384a9012e184c2a683290ed2201c3d34011812e12a4080400780022ddc00680970c42005c25483870fa20044275800716ea09141888025114e00ac1b48030800f00045bb800716e9005e00b800116ee2dc456e80bf006a2dd40bc8018804b0c4401240358e8e00fa019c3d514ce20a200bc00d00022ddc5ba82450649005606880150105004600880170071001e18880070141003e065800e805f001c031402380460002016cad7006900ae003802c804b001c0124029800e15f2013c0070f51007e00383a280332314003c007000100260048396802700242fd400f83621da44bb4009801a00040048b77012e2dd418880a1004a003c0ea800d001201240008b7506222ddc0508097004a003c1228325050a2dc2007c00116ea0c441228b77012e05442548387008617a419487d1098a231c01d802b00ae0402004cb7500120194000800d0c1e01845b78b79001e004c2d18009006e1344122801900b6008c066801f00a62434094401f89a200040068311048a013451781e310ae007c0bc88870f72210c3a1874710e2071c31d874f12e61cea011c133026a0d9a004c001001a003c01b801315ba168c0308b6f019a0c44122860f134e038400480d300ba00f419d840d04ba0c842b3837d0046000406440238fca00ca004c049001a0004030800f006e004c0148f831e86013c69684050d8e36cc0008add133a3b2401785a3134e3ad42c18b790afe3c640138deb02f205d40bb83211b3e008c2b3846f120e0e1c281887700963c0c7d184b308a61c1417b8009155e2de4446813b05da230a004ce01085e00244f6873512e23c8c12980690cbe196c2ad86571c59013e000800d0622183c4f987a9048a01845b7800f006e004c2d18add134e038400582c300a2281415184a509721dfa01ec311048a183c027402980022822009c00d00022824024800d00c22dbc02d80131586269c3d6851d0002003c01b8217007a38b40248001001a01845b7824500b62de400780370026085c28e8ec9005e2b0c4d38eb50f5a160c7c1857f1e32002c7a183111bd634b420280cf0c1e292c25484a517320f14781805908b61abc25980290c1e0004268801880533e4c1df807d071e13d446f869d01de102425c8323017a00a40008b6f019a12ec1a3880d07ee0422014c6c703de268448384530e0a0bdc489807700be0b240338fa90e4e094c79189710e6a00a40bb85a1044e1dfa027c01913a6202a01ec60f09a2216c190894f11bd004e5bc8aff1612004c00084a914962a2c544812313ca235436d87031271004e024800d0002003c01b804f00ca048c4d381d900a1003e024800d048a016c4358b2300020c44307803d0026137c007816d0946269c2ab832100a2292c41b806b09fe159a01ec04914fa00340308b6f048a016c000800b0622183c037803d0b462fac2cb85710a12147456187a913e6215c2ab82a305520c841c584b9096e073c44e403d80920034122805b00de21ac59180010622183c01e8a4b00d603842b38423058500f6024800d048a016c43580010622183c01e89a701c20b0c02a84230fa900f653e800109462b0c3fc803d040501be024800d0002269c1b484a300362dc2035c3890a1a026202dc0010622016a030c2f516f1014600680011412183c2ab832100c20142034c6b10a6e01ac03b8fa900be019c1644061813a0dda02dc001100a1fa44954037806e2dc2028c4d10faa0d440d8804100a220da024c04916e90036006800080b3269c1ca89b708b501563078007007a28242ab89d080930abc00087910396073404488cd009101460038a09098d01265b78b7914ce0b445bb4043813a053a014cb711b3e00a438a8d2c807b0c44285850d06fa1c3c4f781b080732ddc19489c2804f000412280070b522dc418786250e32006c01385a101220df42f6403780362dc42538026806b168c47e4033862207aa018c3210fa9006600c8175105d00be75a858300721a12016c70f104606c2014c1ff1b6616a4034402786222dc40a9892a804b090446b40239bd61014067867703de36cc5b88d9f0b5211bc047401b8c1e204a00cc0b1016900360038b74801336cc01240078046002401e8007001a033400c89a700fa009c4ee401980321344003800d09522ddc004802312ca1bbc00d40198032003433384a916ee1b8c4bf40198032269c004800700fa008c01e800d019a2774013c1630bd203ec0134019800e00342548b770032019427b401b819a277450280c3003500265bc8f93005a0efc7c18f43001a12a45bb857f0b06001c0ed8667071a3b243428f031c5a01446d98d9f04522dc42d48695055a025401b89a1005e2b7475a890708a62374259869d0b46008c00c8029155e179c004402989a218c443d84a916ee2e644b286ef018628140e480ad005225a2017cb71001a12a45bb80070fd22c9c05c4009871a3b246d98d9f04522dc42d48695055a025401b89a11d6a241c229857f1f263d0c02a873512e20be417b891300ee017c16480671f521c9c0048252805b00342548b7716e200b43f48007164e199c00c8a7d15ae128c3ca85af0f8621144d18aed051202ac3718b7116ee232c1958a0f06020182006cb79001a168c003802f008a00c44d3899312020f82018c02f0046001c019802f001a008c06680070406) (q (ReplayFast.packedGroup 4 0x29245bc801b001a2dd4000801f00b6001400a80cd0622183c00482c3105200bc0018033064621341a487430e361d1c1e388c2802b0bd40034005803a00840028011801a134400d891d0c1e1f840b7800116ea00a40458369062201340bc805b0026009c07e80fb06a20dac3a380be800b001c5bc83830a8a0e3c4c18a17003a0034268801b123a183c01087e102f223f42cb800116ea0c440268037005a0014007801f00b6033400980270016099c2608a4910de097c15181cf170a040425b8a030e8e1d6c3a9892d146e182c42a874f03520564054886c801f2dd4006801f00b6000406684d10c1e004c013801b006e002c188891d16f2001c04b84a9070e1b242398019004a0fe40bc80310022011c020803b0652005c0158485001e168c2cb8015090e001412f85cd01520af43a981590e9d00c6011813702720cec2cb806d1709007e5bc800705ea2dba009c2450c9a18b4009401b806a2dd412280010622006c4c989a7001a183c00f8027046600c41394035800e2de417a8b6e806303ec07c8350804f002c30781ed004e1b7c014401f8696193431682c080372dd40038a49048a00041888031001a183c01a80090c9a016c56188410b462a64035800b16e205b400d801f008a0da40f683e4806b29fc54089e5146500c656a8b7500b6) (ReplayFast.packedGroup 2 0x4004865116e900064b184d100362474307800116ea002c0098027003e000c099813500462fac01880108007000c002800f16ea003400f805b0002033400d80370622001c5bc860f09a20b0c05e803310d2292403a80010e861d1c3a086230712039c4414003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840080400000400800020000000000800a00440a00000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840080400000400800020000000000800a00440a00000a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840080400000400800020000000000800a00440a00000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 77, 79, 86, 90, 101, 103, 115, 157, 175, 186, 210, 219, 230, 235, 250] 0x4000840080400000400800020000000000800a00440a00000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
