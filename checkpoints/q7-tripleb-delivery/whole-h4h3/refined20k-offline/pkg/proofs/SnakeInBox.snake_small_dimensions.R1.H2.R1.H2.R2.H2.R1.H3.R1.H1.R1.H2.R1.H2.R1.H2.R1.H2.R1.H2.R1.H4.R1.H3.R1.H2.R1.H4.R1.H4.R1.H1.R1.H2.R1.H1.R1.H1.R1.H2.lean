import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1646c1298)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21742a84d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2b7)) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da39471865)) (.fork (leaf 0x13e2644b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d439865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x176ee62a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x20238440861))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021c434851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x114a27)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19e31c61847)) (.fork (leaf 0xe21a433849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762d459833) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(start h 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14e8ec)) (leaf 0x1722dc4c839)) (.fork (leaf 0x10915f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4e899) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15587a)) (leaf 0x17a2d45683d)) (.fork (leaf 0xea19431825) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16626c49883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61cc31853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1d239464869)) (.fork (leaf 0x17a2844e88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43a86d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14d86a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13623445883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da374688cd)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c23827) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x153876)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac31823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023846e8a1)) (.fork (leaf 0x1a224446889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1cc31833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d232463889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11d88a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x5702e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1706d929e)) (leaf 0x1f22e45a839)) (.fork (leaf 0xce19431843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f891) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d239c63867)) (.fork (leaf 0x17627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1b235469855)) (.fork (leaf 0x1021e43a869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a25449815) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2022043f861) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1656c3298)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba1542681d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19a32c6284d)) (.fork (leaf 0xda1942682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2bf)) (leaf 0x18e31461883)) (.fork (leaf 0xd219c31827) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x152874)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31823) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14224447889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be33c6388f)) (.fork (leaf 0xee1d439833) (leaf 0x12589a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1141a1) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1101c7)) (.fork (leaf 0xf21a433829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17627c4d81b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7)) (.fork (leaf 0x1762dc59893) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(start h 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14f86e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x10218428821) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x15a2744888d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x123816))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e821) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11a804))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3a473867)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e636c69893)) (.fork (leaf 0xee19c2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x185703604)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1ca19431825) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c2344678cd)) (.fork (leaf 0xe618c29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2d452825) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 60 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x168eca592)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2d857) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15626c45883) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1aa334628c3)) (.fork (leaf 0xee19c31827) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x129822))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x154878)) (leaf 0x1822f45a89d)) (.fork (leaf 0x10c163) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d639c728e3)) (.fork (leaf 0x340580a012223846010) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b234464889)) (.fork (leaf 0x1d61b435863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744d81d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23646b899)) (.fork (leaf 0x104a07) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x79072)) (.fork (leaf 0x1722d452895) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1736df2a0)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd619431823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x10c16f) (leaf 0x124818))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f821) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1762744d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba35462855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e2d459833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15229c52889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21742681d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e2844f88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2bb)) (leaf 0x2023045e8a1)) (.fork (leaf 0xee1a433863) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc32855) (leaf 0x128820))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1776e72a2)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1c61ac33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11018f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c4778d1)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21c434867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12c828))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x5)) (.fork (leaf 0x1e62d459893) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(start h 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16c6d129c)) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842f851) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2744688b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844f89d) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722844c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1161f7)) (.fork (leaf 0x1da2f45688d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x184f022aa)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61ec39853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1422744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1686c9590)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2b84f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ba3446684d)) (.fork (leaf 0x10c16d) (leaf 0xced96242))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa324628c3)) (.fork (leaf 0xde19c31847) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da39452865)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc2b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17def42a6)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x105163) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xa611421803) (leaf 0x202384688a1)) (.fork (leaf 0x1a228448889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x5b036)) (.fork (leaf 0x17a2d4598a5) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 52 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1508f0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c48821) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2744d81b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021e434839) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110a1f)) (.fork (leaf 0x16e2d459893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1578fe)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12789e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1101a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1b634c6585b)) (.fork (leaf 0x20220438841) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x19222424809)) (.fork (leaf 0x1ee2e45b837) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x165ec4298)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1b42682d) (leaf 0x121892))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19631c61883)) (.fork (leaf 0xde1a433847) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1c619c31823) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a224447889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61d439863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15629451883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1151c7)) (.fork (leaf 0x1d21a433849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x10914b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee35c69857)) (.fork (leaf 0xf61cc3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x4e01c)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16f6d729e)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619c32863) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10f1c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13e2744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x10d1d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c456831) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1568fc)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21b43584d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2022043f87d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2e45b837) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1696cb594)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c23746a89d)) (.fork (leaf 0x13a2444688b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ca354628c3)) (.fork (leaf 0xce18c23827) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1816fb2a8)) (leaf 0x17a2d45689d)) (.fork (leaf 0xda19431845) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a625449883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0x12681c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2844e895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c64859)) (.fork (leaf 0x10a17b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x610a212422843084)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe619431823) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3446788f)) (.fork (leaf 0x1021c437831) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844e899) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762d459893) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2b3)) (leaf 0x118a2f)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d2394718c5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e234467851)) (.fork (leaf 0xf21d439865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722a453889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d633c6584b)) (.fork (leaf 0x1da1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1d638c658ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ee2dc53897) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1646c1580)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13224444809) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21b42682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1be2844f897) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2b9)) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1a433863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea394718c5)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d439855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22a452889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x176ee65ca)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1be35c6789f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021c434831) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433829) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e460881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(start h 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16bed029c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x10aa13) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4e891) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1558fa)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca1d432863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec39863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1686c929a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15623445883) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba3446688d)) (.fork (leaf 0x10a16d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da39462865)) (.fork (leaf 0x16e27c4b817) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc33857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1538f6)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023846c8d1)) (.fork (leaf 0x16228448889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a232462889)) (.fork (leaf 0x104169) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744d895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x5a034)) (.fork (leaf 0x1e62ec59893) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 52 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x150870)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xce19431823) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844f891) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43a839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ea1b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15787e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219422825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x2022043f841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4b837) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1656c3584)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba3346584d)) (.fork (leaf 0x1da1b43284d) (leaf 0x121812))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be27c4d897) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x63e)) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1a433863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1528f4)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x116a2b)) (.fork (leaf 0x16224447889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023c4688b1)) (.fork (leaf 0x14e29451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1131c7)) (.fork (leaf 0x1d21e434867) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x87)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(finish h)⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14f8ee)) (leaf 0x1722d454839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10e1dd)) (.fork (leaf 0x19a2744888d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844f899) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1ee1dc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b454831) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15687c)) (leaf 0x10f1bd)) (.fork (leaf 0xda1a432845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1696cb29a)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21bc3382f) (leaf 0x122894))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e635469893)) (.fork (leaf 0xee1cc33857) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622b45582d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1548f8)) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b432863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e639c728e3)) (.fork (leaf 0x12e25449883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23646b8c9)) (.fork (leaf 0x10617b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x173ee02a0)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xe619431843) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3446788f)) (.fork (leaf 0x1021c43786d) (leaf 0x124898))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844e899) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219c32849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762d4598a3) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x18ff1862e)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1b432845) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x103145) (leaf 0x1e63ac71863)) (.fork (leaf 0x16a2744a815) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e234467891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622a453889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x164ec2582)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b43282d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2bd)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c31847) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22e454889) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1776e75cc)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619c31843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1d439863) (leaf 0x12581a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023c4768e9)) (.fork (leaf 0x1101a1) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x85)) (.fork (leaf 0x1762dc598a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 51 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 56 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x16ced229c)) (leaf 0x1822e45a839)) (.fork (leaf 0x1021842f821) (leaf 0xba15426845))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce19c23827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12a824))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1181f7)) (.fork (leaf 0x17a2b44682d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1857032aa)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca19431845) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d639471863)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1161e9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11620c05803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x168eca29a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3446684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x115197) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b635469853)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e6f52a6)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x10a163) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a22c448889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61dc39863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d232462889)) (.fork (leaf 0xf61b435863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2744d88d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c6a899)) (.fork (leaf 0x102a03) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x6604c)) (.fork (leaf 0x16a2cc52895) (leaf 0x15ceb2294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x172ede2a0)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xd619431843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10f18d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0x11b806))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ba35462895)) (.fork (leaf 0x1021e42c839) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023f4768dd)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1171a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1b43584d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x165ec4586)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ba1742a81d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba344668c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39857) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023846e8d1)) (.fork (leaf 0x14224446889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x15629c51883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x4f01e)) (.fork (leaf 0x1e62dc59893) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16fed829e)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c2782f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4c821) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1181c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3a473867)) (.fork (leaf 0x13e2744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b2354698c5)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622b448831) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1a432825) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43582d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ba2744681d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2022043f879) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12222408809)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14e86c)) (leaf 0x1722dc54839)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2444688b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca31461845)) (.fork (leaf 0x1ce19c31847) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x181efc2a8)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39833) (leaf 0x12689c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744a81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43d875) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2402803004003004)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1518f2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac33863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3446784f)) (.fork (leaf 0x1021c436869) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744c821) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de39c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023fc778df)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2b5)) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ca19422825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1d2394718a5)) (.fork (leaf 0x117195) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22a453889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x18624c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x420740c815)) (.fork (leaf 0x16e29c4b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 2 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x168404981d288af262c4c782d086a30d4c1a882ce88ab2f540ee8c1703b1114e2c387de889f2f5c5e6844b08120b3c226c26705d1112e5e684090873020c06d4437979a102404380da86d326241b4436f862a0c6c169435985b20dbc1ac807c885341ec845434f869e3aea213c34f1d7110961a78eb688370d3c75a43ff869e3aca17ec2fd1ba10ff617e8dce87ef0bf46e643f385fa372a1f7c2fd1b910c0e1818dc287cf0c0c6e043e1860636fa1eac3031b790f4e1818dba86130c246d243cf8612368a1e6c3091b410f2e1848d9e878f0c246ce43bf801636521dcc35b1a850eae1ad8d4087370d6c69f439786b634f21cac3211a410d061a08d1087270d046874347868e340a1b0c3471a010c366798361061a33921c6c36119c10e265e588c687032f2c34a410f978a043a04bcbc9012d02265e2808880a72f240294051979201421b8c9fb191227fa1b6c99f06d328d44fc43678d8e211a1a6c34d059d0d96398873317c90d7e16c866f132a199a1a7ceaf00023ac20bac17517a10cfe53b8a7905a1016e5eb82e900b60bc2191cd191a360c7e33d8bd2812b1a4c04a8bd48613366416d8d9a860736dc6dc812982522f42180cda7182236a217ecdc505c6371a0e5cd871b0a35746068d5e8017002c6b98d8280170d940e5835b1a8a0d5469b834f1a4e0d0468b830306020c2418f832305fa002c8449087194d002e0058cb485fb0bf466143238646333218fc31f19b50c261848cea86030c0467d4303867e34220e5c35b06aa0c841a083471ab2356c6a48d431a6634d46958d231a22340c1af830d0606338c6728cdf19a6072c668435f99e60d7c677436586b60d541908d6f1ae235746af83631aaa350c69a8d211a32300c68d43639abe35746a38c091a910d861b08ccf05ae33421b0c30319a50d7e3848bce86b734e416e8d3a86ab0c841a78d2486430d541ad8321061a0c0c67a8cf719de338c6728cdf19a60724668435b868e34121aac3411a250d3e1a78347067e341a1a7c3411a290d1e67e800319fd0d0668582d91a190cfe180832119f10c06184830119d10c2618f830919b10c7e191831f19950c8e191833f210e4214652433f801632ca191c2fd19810c86180830d19cd0c06184830119ad0c2618f830919910c7e18f8321210a420c6514321801632c218fc2fd197d0c36180830319a90c061848301198d0c26184830d21064204650430d801632ba184c2fd19790c0e1808cc506060c2483f907d19390c260058caa86070bf465c430186020c0c840907f193d0c0e0058cac860332ec17ecbc9196d002e5e28ca880130024627800a85f30024626800a85ef0024625800a85eb0024624800a85cb0024620800a800f0024612800a800b00145fa800685c700145f9800685bb00145f88006800700145f78006800300045f6800285b700045f5800285b300045f4800285af00045f3800285ab2f2c5e38be085a72f245e28bde85a32f1c5e58bdc859f2f145e48bda859b2ee400542cb976e002a164cbaf00150b1e5d5800a858b2ea400542c3968e002a160ca5100150afe527800a857b237400342bb91b6001a151c8d9000d0a8646b8006853f234c003429d91a2001a14dc8cf000d0a664478002852f223400142959116000a149c88500150a063c3800684fb1e0c003427b8f02001a13cc77f000d09c63be800684db1de400342658ea2000a12fc74f000509763a6800284b71d2c00142598d4a001a12bc6a3000d0956350800684a71a7400342518d36001a126c699000d092e33180028493198400142478cbe000a122c65d0005089e32b80068407195400342018ca2001a0fdc64d000d07de324800683eb191c00341d18c32000a0e7c6170005073630a80028397184400141c98c1e000a0e3c0070c1a00120e2c0070c1600120e1c0070c1200120e0c0070c0e00120dec0070c0a00120dcc0070c0600120dbc0030c0200020dac0030bfe00020d9c0030bfa00020d8c0030bf600020cec0030bf200020cdc0030bee00020ccc5e9001105de2f38008829b178c004414b8bbe00220a2c5b7001104f62da8008827716cc00441398b62002209bc2a3000904d6150800482670a7c0024131853a0012097c29b000904b614c800482570a5c0024119852a001208ac2930009040612f800081ff097400040fd84b2000207dc257000103e6128800081ef092c00440f384920022076c13d0009035609d800481a704e400240cf826e0012065c135000902fe0998004816304c400240af825a0012056c12b000902ae0808000815303fc00040a781f60002052c0f90001028e07b8000814302c4002409f815e001204dc0ad00090266055800480f702a40024079814e001203bc0a5000901d6051800480e702840024071813e0012037c07b000101b603c800080d701dc000406980ea0002033c07300010196038800080c701bc000406180d6001202fc06900090176033800480b70194002405980c60012025c05f000900c602e8004805f016c002402d80b20012015c031000100a60178000804f00b4000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x3745e640e181c22f32174c2e917ad00ce16b803282f705ec5e846fd85ce2f5a152c00505491bee171813e8df304a45e587728de70b6c3a941d783ae2f520ecc1d917a907560ea8bd4849f001c12741db83b62f52178c2f117ad0bbe1778bd685d70bac5eb46e585f22eea370c00917811b6e3ef8bd28daf1c645e7466785b2199a369c71d179d1b3e3898bce8d5f1c6c5e745eb8e2a2f3a260c717179d0f3600485ea873713042638be2868f0f341cd8d8f1b22072c5e78d731af2358c1a386a99a8e1b2c6a4439b9ae60e6a1b8ca110d7a0dc2353c5a9024e0e52352cbcd109a19e423346a397a204740c1817e8a170184025850a8c9f193c678439b873635f2321c643209d1a86321904c86470c8c68e462b8c5634b234fc18b17a11a765eb804100c20baa34dcbd3102a1f8a34ccb0f162a14ea34acf21063a3c8a349ce591032396a097cbd705d204bc17546899d2a08e474946839cce39a472c8e5b1c9a3084722468190062f52176c2ed17ad19fe14784b28cfb049c258467b97ae0bc45fc82ec8ceb028c0ba467184ea0dd2334cbd50b5202440e9466597aa076c0e984b100ea0b32320c641179d198e58c86108cc3122432fc33507ea0df20bec17d17a119764398bce8cb719c43358bcd07f2036a32ccbcd01c62fe406f46578b52074a32ac52909d5194e3c6879305a108e611c8bd510f62f3a328c2230429186e11182150bdf06b40d582ce877f1a4438943ab8f2a1e5c16843958a5e17ba1b1c2d70c350d6e5e987e718da1f8a1aacbd316ea0c863af87de861302ac07f82ce860726544c882d086030ec41d68be285fb27f464689f880170c0432882fd06060d046da830907560e54005832106aa0d6c6ca8d9706c60efc6a48d471b0e361468c8d1b018a1b445e643bf9a4234d41df8d491b0e34ac3808bce877f350c6988d411aae35ac6b98d7e872b0e546a883bf0396359a1d5c3bf03960eac6b58d810016365a328cdd31bb90c066f78ded0ca20c046ef4651868236c41f383fd079f374c6ed4341879e19441cd8d8106820eac6b646519b260e6c6b98d7c87370d046b48d6706c60d1e1868d4c86830c341ca8d52861b0e6c328865306820d1c327830c8ca70c8c68f46518c5634ba327cbcf19da1904677464d9d42001c751464b9db6001476e46499dd2240c7754647979e3ea45248faa8c8b2f5c80f850f2041190e82585e7209118de83582f920d90ee6839800920e90eae1ca8d57077218ac1aa8d32872b0eac31b8323072918de3158d308647346468d8323010e2f3231acecf05223b320e9c1d317a918ce27782d111e627e2317cbd316ea1d9c3ef462d823e060c0be462b9a520254695462785aa0b74169462596ea1edc5b2462191f21462309c001055e184a30cc97b17c9185e4ac89630c7a185416a897317c918564b886088c2709a413046119612322c581460f8ce61fa2306c7e517a5182e3b387e48c1325dc16a429f85760a7c54d46078d5e188c30d4605933619b43334603825202543ff81d286630cc45eb460197a62ddc3f045ff9ffa13147ff45fd953a31f454f45fb8fba2f4a0f3c33306520b4a0f0cbd503b6074c04882d303ce07845f145f981220b4a2fbce591cb620c45e945f596be323c5b2434d86920d320eec1dd17a917ce5ca8a6d16bd17c61cf812b074917be14784a88bdb13ec0ad45e994c6299416844d1800a2b8426845e797062f4a2f1cbcf0e2e09442f0c72305a9177e4268851179a010c06e45db8df62f322e5c12503a5171e47a88fb05a10b3625d84bd05a50a4e1608293059a2f920a2c0b501720b3a09ec005028a04f41524251979e1c5c12887128b870dbc17545bb83162f422dcc215043a308c42345b78b0a10d42bd45b59ffa2b4c7ff45b3850e12ec2d8c4b3182a12b22d7c9a90d9a27e2277c9a909dd169e609817a8b4b29c453782d08b47382c710459f8e4a1c9c2af4597947628122cacc570e3914ee5c4853a8b272f440bf8c1502f1163e3c5875d0ea5095636986dd0e2d093612682550e31163681982f52069161e60d82148b0308d4291457d9ede0ed47b84095812a2f3a2bccf451ead15de7db82e51f7115c682a85708aeb20345ea457391720b5217bc2f720bd15c617b905c8adf2b345658be48ad31acc37b455f971e2e145f241af97aa06bc5e98813101915663358bd28a9b2e3c43b8bc08a931b4c36e87188a8f1ab4333454586f230ac1bd454397a214a40bc45419ffa12fc7ff42f7a0b20bdc82d453d8a7a2f3a29fc7d30fa20b4228ec9a50a3914f63898c610e2914ee5c98be48a6b1f3c3e682d08a27144c5e645258f222c22291c1a3042514764d182d082ff05fc5e845198d6628ec4fe451584b209ec16a45138dea31843794511970e2e445f2450b824e14840c04501895e30c425844f9933e28d450144f197aa1f2c5cb880289df269c16844dd85ee16e226dc2ad054e0b3a26acbd1024e14840ba445d856e1172264c2db0f861d6c3a944c3824e12a225cc7c3096f2ddc5b0449b85b61d6c3c687528923086c60f821689130ecc1d782d282f305e45e8448580122cfc5c78bc088ff2db45c28b6488f7215c42f8be488f32574640896088eb29cc53a82d088db23f459d895888d710bc2bd44678df22f32232c6fd1799117e5eb844b089e117615882ce88b719cc21b445997aa) (ReplayFast.packedGroup 6 0x2206431885b010a151243fc2670e2921f601b80bb006521ee146871490d704340af41a98352069c167486997ae00ec42c48638306061c244486182421c4a42fc449088e0b3a42dc183030e0b4a42ccbd704ea142417448578b0a15ea427c23504460872421c041030e0572331c7910cc520ce5b98a6116c120b601c8032904b1afc333481d94d229ac168481b917a1792407c90113f120362058bd68f4f15f47be4787979a038c60087008f0b2f34075808501bd18ae800862a8f073f647f947819fb23fb220dcfcb1f3e106a3bfcf751f111df67a58f648ef73d2c7af47799e4e3cf21c9c3931e211dde77e8f108c9b3bf478b46498c9a19223bace5f1ce51dce72f8e788ed318dc72447639c6639223b0ce331c9d0fbe1f78e20878f0f1c6fe475d9bc637f23adc3c71bed1d5e6f18df68c8f191c3c38fee8c8f191c3ab87851f99191e3238fda8eaf1a2420d87831f411a2634487811f151a26325877f1eed192e31a877d1ec118d631a877b1e9918d61ff87791e7d0ffe1ea86891e510f561c9864b1e250e4e31a839307aa0ffc76246358c6a3bfa1c9c69707261dcc74546978c8a1da473a46458c861d8c73046438c6e1d8472546378c6e1d7471a463787de1d6c71143ef87a61d5c70643d3878e0fbc6fc43c787a60f1c6f2407d85b202d404181a100f9107e173841e8c4f0ccc4ba897f0652189a2a3c9a50cd60b643e2868d0a8d163e16d8a6b0fa2163a2ecc87d0eed175e525869688472ed44644243976a1dd2120c2430481015e12180568843108c210409d88460272269c5d909a5022e2eb808a861b0c343d34361861a35e41b086451b190f4e18683d30c6e35ea2c6c58d0c851e6e3cd86428f3f16343cf480b8f361e7a404cffb201d201e7fc900e900b3fec80648039ff24032400cfd31fcd1ffe7e98fe48fef3e5421347ef9ed63e0a3f6cf6d1f011f9e7b58f808fcb3d147ac47e39e3a3cca3f0cf1f1e651f7678e8f348faf3c7c79a47d587ee3c221a7ce7f069d1f26740834e8f83395c73547af9cae39b23d6ce291c7d002e0058e188f57002c70b47a79af20f4a186c7a7061a353a3d3cd4b1ac90ee683183b887fb41841dc43e7a0c6419a1e7d06120cd0d061a08e00871b0d046ff400b8682002c7014347871a379a1a0c7a7079e0ff41f38347068236ca3d3c38d1bd51e861c68de8877341941dc42f7a0ae0bda321d0470c851e7e82286428d43410c350479da0821a822c6d01d0b191e6e80d858c8c9f40643274799a02e193a315d0150c551e26809862a8f0f3f5c323c7851f91109e7d38426884b3e9421245779f4615dc3238fb08aef15dc7df47858f061e147ce86471f591e162bb8fba8f073e1c3c0cf730eff3d743becf490ef73cec3bccf250d133c3c325c6351df50fde76583f687e73b241f943e19d8e0f82324cec307a918d61ff86490c963b0431a8ed08c97192c76f46498c923bb21a7ce91069d0f2e74783ca872f3a341cb464d9d120e4a1ffc77307fe193474386891d2d19363268ea48ee739c43b4ce5d0ec7391c3b0ce310ebb387c3adce090eaf37d41f7c3c71bc10f4e6c58360878f19143ab83ef07a636ac6c483c68eaf374c6ea46459aee18de6a58d608647337c191442999ba0c8a1dcc429077218dc83843b9877241e2214c4290c8a18dc8374645877241da2c6c58d20621914813458d8b1a40ea327c64f205e1914812464f8b1a40e2315c62b205a1914811462b8b1a40da213c4270c8e3ed2213c5771f85109621286471f6510962bb8fc08837106c3238fae883715dc7de43f787ee106c31a8ed88837192c77343f78c923bd21f9c3f307ee18d476b43f78c963b921f9c6491de50f861f083f30c6a3b521f9c64b1dc50f863248ef087ab0f541f086351da50f863258ee087ab1924777434f869e0f543448e9e87ab193475643cb884e0f2c3448e9c879719347554397884a0e5c3448e9a872f1934754439388360e4c3448e9887271934753438d871a0fdc1a38daf07c10e366e98dd886c30d841f983d5079636b21b0cdd31bad0c8e1cb862b06460e4c1b0838d0c9d1d563b48bd28c6318c40228bcc8c3329ac3af87c30de50b9e5248bce81bb204440a88171026185c45c82d50c7a257430a861881b72f5c5e6804301ba036c1738bff03cd181e32985c705a218fc303410385b604840814753800223cc45f88908cff166c33f475185b610cc08481028c0b0b6430246ad85b21ab4302474f85ae181a130c00104d210c413042e585ca278c52b474d85b2020c19d807c8e970b6c0918102801300245e0474980122f0212ac255179d1d1e16c85468a9315245e7454d801215320d7c1a3035d0ae615982b906d908fe11c823e8e8b2dd45348b608e870e9461883a68d9b1b343de835e8e83026403883a28e7f01cc04f83a28def2f3437b8c5b08c91cf64fd8c67140504fe17184bd023e060c086813e849b09345e740b385ba02ca39dc80b17a91cce4038bd48e631f8c5e9471f8fc22f4a38ec7e717a51c6e4048bd48e3320145ea4007800e221a2f2c00111210bd617a8b4c85f30be42f240df81be2f3237ac6f517991c5e37b8bcc8d570b7435544859472121204bc095012d1c560008260870302541c0471385b6040a215c2e508551c3617187888e0f0b6403e40d981b22f32071c0e317991c0e06d8bcc8e03))) (q (q (ReplayFast.packedGroup 6 0x23b432347f793961fda20dc9cd1396106a315c4290c551e2621487888aef272c2bb47a191da1e82324c9050c910f8648283e08c8b23b419186451cf10fce48283f28fab24143ea438d91da0e32525c8ed068d0f1e19188ed078d0d0647683408c6b0c8c48288ed0c6a3d7a1eac8ed120a0c8c1ea4393864623b448283928ed323b419187688c8723b419186428c970c8c48288ed0c950ffe19188ed120a0ffc79e475b864623b43ad469791da0c8c34b4a49864623b43228e7287df23b419183ee87a723b419183d2839723b419181ca8c6f23b419186371c9d1eb600587ac901710a4405458d885216323cfc4290f3d193e214864e8f3310a43cc4801939a20023ffc9cd0ffd10964e58424884f272c7cb8426948b27347e74a3f939a3f4251cc1250e2528be36089a913f101660ac805902bd28ae13a83f5066a0dd2514c12703b5289e10c8c0b043528963df87b717aa08d44ea8c0b0431288e3418e2d1c6d28865878b1517c9287e417882b05a928665e987b1142f20541ad499b8446056206fc0e117ee037a4ccc99913360b4250ac521024605d2506cf210c4e3c8a504cbd7063600fc17749f3855e0ad416749f18f962e645af48cf919e16a44f6c7cb17a927ae6c387291b0924e67a3857d127127a65ea85a9024e07524f3ca5b11222a7a4f2c81d05a2227455149e3846a08624f0cffd13863ffa4efc32311da37cc1f749dd94c22d9a18cc80d07f6280218bc31706322f8a31cca351409187e31c861f06c527665e8823513af049c0be49d58f6e1efc5ea81a5046a086a4e4c2f70f3a15c44e447198e3231cc34049d187562c023dcc7b917a51cce40a86850e65273e4258bd28f57227454c400b91da1eac00589271be1002e1c6800a939b3f1453d8fc691db369c3aa8da8885323b45e8432397ae10a40238322920b24145eb49cb9f363e6420549c9a0d20ee24e3c6c10d16199a4e2cb9714da2d9228fc51f09d5092e5e680b9044600dc38142478496091c36749c395c62b8416a486b830621aa4e0c41307e126fe40683f90e7926f649488bd05a5038e3a0873f01c526ee04a8691074526ce5cb8a6d16d126c61738a37075114c62988521161526be51d8bce935b0a3c20b83a893572f3c2d2c6c10d8a0b4224dc2d10b4a1dc424d499794c22da24c2c99f1309261e01b803283ef1b5c0fb86ce930b2e645b1431f863e19e41bd4983973216ac1d4498198b21c5a472cbd50d0a23924bec7250e4e2f924bdc31f0cf215124b6c96d18b2229a4bccbcf05aa18f42f14977979e1c8434286d6809300d4024803292df1484275417182e605c425847478d161d1a3a4cb930e91229e5e98813114d25b65e988130eca18324b5cbd1024e25844b186410a6205d24b4cbd1009e2f44297812702e909ee36d827b0e61259e14587148817102c5eb4957807600ca396cbcf0d2214f203fc08f00fd1cae396872b17c92556111821692a712a4258828701aa0b4a466cbd5172e23324a8c59d0af5253e11a8212929b2e443a44385870a0e0c2d84949856a0abc48b433386661bf24a2cff12009065e70281971c0d250e08f84bd0a01207e72c881f1cb524fe6f98756927b05b4460467797a6205433b830c9277162c17c49399e9e0d867b18f78861b2f4c38f8c690e61072e18681cb06c124ce5ba8bd2925f021442d492d9e023c52495cffd15c63ffa494c08507661512493ce050316381a1e0cf6f07823dc2492c2d310b600f44604923895a30bc25849219fba3fc248fc3cf07f924767178e36904339644108e5a8e932cf43a4491b851a12a248cc53117a1245e0cf81a1059d24564ae8c7f12bd244e111821681fb2cec0938531095203f4167802902e9205e17384790c7a2f3a408c095073d02764088816812f027404b48cd97aa204c4664911810e19e4381490f9b0e361407580f105a5243637982d092170a342d8427d84fa1832484c23b0a5a0f3240bc81717c9241e7b38f7c80ff01fc38349059d7a09dc75f48fd916e258a478c653160523be4628b3b12c523b68148531205523ae40a82d48d57205435548e984762f8a473ce371c99239640a871a91c719ac33348e1953209f455048df979e1c8434386d691bb1a3433348db844208c424842578db6095c30648d992fa25e45f248d7979a1c84339846684b311e412c489b91362f5205dc5a117a902de05b80bb059d2356425878b108d15be5058a1b0add1826304882b105e2352304c827105e20c4415860917c923564bd82d4913f2cd45878b0a8ea7227c3a948d397ae13ec02182e883af075c60981d891a302dc05d885e9107220c0be48cf8b3616ac5af48cd8ede1cea465cb3d0dc123260d18894918f060c31342c5858a2f92444c585111123060ad8c0f02c122f613983af06f922ee09788b590b6056a459c0950d9d22be44b88b10bc91e2e3c7878b05a122a62198431059d096609385a90d4e25844ae82910a6212a2129c25304b21b5a150ca9f05422a62453c7650e3d228e42588a18f22211a44dc685102a22662ba8c6f0e35221652e8884912b02f442741938b4216b45af418d831a064c2444893833e040a448cacf15a20b52222c445087e223e5ba8b60911b154c444488b863e2f320eecbd503b630140ee45a797a2169c0bc48898bce2d82443c79116322c32442c89d0ea5220e119823d17c5) (ReplayFast.packedGroup 6 0x2f4411a84d4832b29840ca4c259d0a08b47414341868237cc6fd4c239e720cf479b4c2197a62dd436d490d903a243239acbd30f7e2ddc33c8755109a1b6a1afc6b706bd1cbe2f38b7306f10996397873505a90926124826505a130762f3854b16c9306e0168160982f18fc168412b822a04ac1bd4c13826e04c41bd4439979a0b3c05b84389823021406c809f06f5303e2ce84c28d871afc36182d0981b06240c28be298170044006885f0b3a04942564c09961631c45804c03872a14bc1478c430955300653087c097ff17bc21d871297f3377c3ae8e0f1c22249c6f88756973b02f411185878b0e085a370cb9d0dc12fd65cb87b716ea265a5f9c27b05a92fc636584ef13f12fbe43986b10dad1c6e11c82350e35228643986b111412fb61d5887317d71ac442348f186c623c23a7c1b10e9d2fa64cc8b548fff110422188648e5b2f3c521872c832b264c3ff418f831e06542444a3f933e28dc4fc474f8ca61d3a482c57d1e8e19347988f431ea63d9c7be8bbb160e3fd4804879f05ee247c2b8879d0c9e40147f88fdd170624e47a08f2b0d2a29fa478c04717ad23b61738a3709121d0a3ffcb730ffd1f0658c88f08f5f1f043d78e591cb639447228c211c85231e5ba8a9891072404581480197a62dd412b400f801e00541a68289082e0e7a3ffcb6118ee2d9a162c20303f61aba161c7c30ebe2dd45b28a9915360b0c16247f78ece1d543b288c702b91a265e883b1075a218c44145778fee15da213c4270aed0f8621387fe872f0e5c1f0438d871a384a1a0c3411c2915de51f8800883728fc7f143f78aee3dd47c743238836241419188ed0d110fce1f9890507ee3c2a5dbc3f31e0d29161f98f048aef15dc52244259f261092432c0c1176d1ad635a8bce8d971b2c5e7422d97a621941168bcc8d931b245e749e596e627925d9c1bd17652d560da8b5497cf1efc3c8884b06cd11565ea85a90122115405083a297c31efc3a247338e662f524b6c96d17a5205e20b881696431ac4437872509811d4e52e8752919317444644a418f7a19bc412482d856e20b233ec59d0cf9126e0db849a868b111c1a2494d85621104533479b92ea079c4bf879a8bff3ff47ff85ff1641184e05c8986886329044a6434988620d241468612978f046409a84aa910b26444424089810e0222455c277178e22aa3aec7a10eb92f7e11c887309212f7619a8417051e0e9a5edca110d6627fa5ecc33513591c6638c8bd49797240447f82d097932e545b346298c5222425e2cb7716c52f0e5cc8b629783110422182ce977f1efc5b04bbd90ba18ba5ddcf91084912e653c84b88067013c0194bb98a1a0be25dbc0c3059d18c631882e8976b02f40724bb391221d9454d4bb18ebe1bca5d7c23904252eb60d18950887b1744598443b887610f41674b4197a62d0436d461d8c3a0d8a5d5c0c10e0d126e0d9819d0f66126a5d4c7f70ffd2e9677c8f0097370cb41988be2971b296459d888697173de45c1ca451f1a15da5bfcad91ffd075e0eb8bd496fb2f342338c510bb52dee439884696e3007c00e890f179a27ac5e74b6d91ee28ec4fc4b5b91ee2cc2198cf2106623c8a5aac5e916a322742f2432d9e463c841968bd685bf3c8416f8bd6969f3c8461c8f228eff1dfc20d4b4d91fe0eaa57fcaff17a123f651a88fc96971e545388b00969328ec5088a04968f23142364b4582c22fec0af468f8d6e19ac3da868e81bf037c5e64b438ece2c6454c4b4198e617ea099c13305a52cde5ea8e430d2639347314b338096164a316c62d17a12cc65018c6313f1268619f88ff0bc92676254812d0961259e4ce89a105a11a3e4d0868f0ccd0d161a28267054e259a4f3cb7513cd2cbe01c82e88d0739a43418e431c992cb619c85a10b6d2ca610c8c0704252c9e220887a96470b3c0a280329043188c1b1481f903e208416a4b2189962f8a58fc993142227ea2e5cbd50b52172a58ece59143e396a58dc22302b52c5e5eb82ed184e0baa589cbd709e6170a338c80d142219c45eb4405880a2f8a34ec12f0d3a0b4a588c80d13fd2c1e51f8fe095ff14a40ba4afb812a2b5257ccc2706f12a1e5e88521150e285256ec52109512b6e29084b084e709cc5694a978eaa2a5a56bc7cb17322da256ac3a5185a0e8a13bc27717ad042e084810b15352b4e1be8c0106ed2b364398680911721345e94087810e222a565c4fb156d2b1e4e1800305a52afe54d8c6b15412ae63e58b9716d12ade02181588b872f5c15585c2956b048c2544ab380060b52461c8c30bc92ac65ba8b6886db0db451a88f90c652aae428825695272f5c20488d2951f27e440788ff0a7d2a065408bd29517296c5ca8b68950b2f4c0858a84950f00c40be4a8596ea1b6a541c75502b92146425885102b52a063df862e8903043425e848094ff3c347968ef90eed1ee65eb80430a060ba20d2c7b9034a2f5253ecb9716bd01e638180790e0125562e980bd12a9178639085e094e7056405f815a94d72f3c2608c5d0d5d29a65eb826f05e1299e19b828d10fd295e09b82d294ab23dc4e6474d81261d32529c03b02b129466b981ca949f17444194a4d97ae1bf461a82ee86e70dcc61d8374939b28ec36389f893972f4408f818302f51e6e17182d4868f23b46f98bd11bbe249c1a38dfb1c1d10a6214879a8c8f272c4e68323120a)) (q (ReplayFast.packedGroup 6 0x264c419409f99e62dd45e9409780e20dea022cbcf017a07f43648a3b008a29ec6748a5511ee198c4d489a713fa0eac207861117ae31f40218159014e051407f844c808b09ac5e780bd1476027c05a820903fa1b2452a88f714c20cf44c989a9133e269c4fe83ab17a2103c593804518fa2c645eb8043163605645398863030e24bc4998cf3138a1d5400a828d129a299c133810f07462c0407e837b022601c404b49c5828a0b6c09182d10c7e0d8c37780d9010a0dac4a986fd03ce11e2022c6c9017a08245e78a551352269c5e883ab147623dc4fe8a61013e07f45818b0d167601140a280bd14c22f3c52a89a713520eac47b8b03129a2f5a022cb27081e0b6c0918a1505a205f4543864106c6011437780d9010a2f4c4a98b7519e5215e2d48c3e84d702f405a80b919fa33ec4548bcf041a295419e8c8d12522f445e98b750f7e09ac146814502121d2a135c211017a2f3c52a833d14c2316c47b89a7147616bc1d58b27041a02d405c88a910ae09ac25d85b318ce27145ea4b2792321484580426b979e02f452a833d134e23dc51d85af016a02e445481fd19fe048c08f8145124a09ac58c8bd7002a004c5308c010ca61174593861099ff12a425a8b8d097a249242bc59b10ad33f65e78a3b0d9233da67dcbcf017a28ec364880d19ed33e651d8cf791ee27f267ac04506c5323e3b187738ee60e5a476ca6d031e2af4580409f813e1b2405e8bcf067a2db2064cc7d160503165ba8bbe813f02f45e786c9013e264c5b6409f84122f4404f80c9018a2f3c10686c906f62984476826717ad23b60a282db02462f5c47689190a4228ec47b8c8f0f2e2c02476ccef02ea19043168bcf190e01cc075866911da29aa679c9ed18b533c6420879709de2d82671ca6d17ae2ae4334836f05a60b3409884cd0dfa31f454f4c2f8c8205d25f3cc330df912b65eb82d306de098c177438b8a1205620dfc33d13260dea063c0cb03b9027e0638791013e29ec6748b190c21027e063879117ce338c04f8bcf041a08243648bd311462f54679838b037e2f446778cf1095a12d448c852111ee30ba679cbd503a6049c5e84cf1826e03b416948a390e61ec44514cef805e01742c94ced813e017c0994be7818e2f3c106820917a233944398be717a533ae20e83cc99cb2f5409381dc99c7031c5e786c90b5227b45ea887311462f4a063c09f041207f40638a7b19d6338c017805d0b25338e6738488818f07f4104820d018e027c1d78bd719c60b4c539811b0a1e13ec0a28a6114ce240c6728b0a99d703240638c7d02b229cc0ad869d014e03fc0a24ce9888611040a24ce797a218b447b853099cb24643164ce3805e01742c940d581aa033c0b0411b823604143894ce197ae142437e4bc593262f124f6c5a913d9337e5a78f0c958b41442d590528d07394c3414abb958a2aec5b2418f94da2d920c6c18d031e0c0213ec28104f9337640c81ed17a9145636d85150e61336e084886099b3386c0d28e1c94472f547228e5114451b8e26086e306c5335e09481dc99ab01741694c9f9ef2327a669c04106362c5a668cb071fe9333e47988f905a12cbe2048b2e999b1ddc665c7750c912c4e5eb82d3007e2c4a03ec093067601f2664c77b0efd331e1d38c050751331672c81e91cb5330e05e822313a933065e680850812037a65fc10d02b91cde6c38d850e721cdc5f24cbd8d522f3c6b989eb07a5294652886a98d522f3a624ce391c9a312265dca451e3132e61678cb781260e7a65ac7bb0f7a0b42659c865082e316255ac85f051e2ad2658c85f0e9532be3ca86f296fb176c2338b7d008e08b40ac4cad8eaa2d02655cf2103ce3c8a654c3971cc639da653cf210f363c8a652c0d305a5328e08489f2994302a40e94c9f97063f7261dc5a516d90e861cf8c3b07412d9e5b38b5e993b24e45c14bf38d362fca3a8c37501320df2092c1250ea10e5e6128396864730941914649984a19221e5cc2507951f2661287c8869f30941a743d5984a0f521c9cc2507250ffe61283fe99330cd41cf83a308320c02647c0bd17e12d9e63a8b6699132dac4be4b498d662d22643c2d3091209bc1bd432986522572642c5cb033e2f52641c5a918ff02441d14c7d8a1e2f5a63dc0870cce1f145e94a1f98f6287c40981dc98f70b5450f881503b909fe13f871498f3203447b851908122f3263bca6d18e72cec58540af874a0e8c173829112c502b605780ad02bd1ff63fc87fd0dad31c611a8212925f0df41bc826f125d31be2bf8583181902c6147867f016212a217cc58305f131b62e78c0698d70a8414082d498d301a403681d298cf049c25a4c6380d201bc1cf4c618c8205d262ec3a900ee0e7a62dc59b0b562d9262cc3f5066a0fc225bc993096d266e021899a98ab1ac4426884698a729945d8491d9cce1a0c349891c98a32dd45e94c4f899a133c1694c4d943e2f4a603c9e3180e253a625cf2112fe3c8a624ce651c5a1d8a563c4cf158d13f627e8bd6988b2f4c33787c50db5310e043871e958f13345634c41845a1b6a61fc12715b930f648c8b3b181d30d64808c3498731f0c3e282d0880b10442024c3198621bca61bc7710de526ce3db89b289f323dc27c4c358d8a28fa618c1290ee22f4429784a8985f29b4580436991ee0da2616c52f181d30ae19e8b5e9853179c2c28b64984f) (ReplayFast.packedGroup 6 0x2f3a0b9c2230b662492079c9f312ad015e5ea819500a309042e880510346015c6718bce80af2f3444a8bd080a32f3c0288bd704821a841a5891919c62f3405e822307f6010c38080f3035606b44f9849110f61ee4591819902e6015a079c5d1179a02f4111821480af03cc11f4051979e111c120844910ca2f5c35085d11232338c5e6822307f6010c3808d53035a17bc4f986131ac61ee4320802f033205cc29b805700a1354e2e884470892219411182149a770ea44dd82e70a791a862978bd084831a845e8823503462f3c1208b6d179a1b2c111821a8d432f4c5ea8bd70d42010c47b891917a22f3c3378d2114c2343c585891318fa354a690cbcf044623dc48c8c1f1a1e2db410d86c502da17a46908b1a921f361c6c28d3b121d1a865e68241179d15c62c6878905ee1a841f38571077128b62098be29407281c5168a0294831a2c5204d698ba22d845bb493d83e224f26b3c6931c89359646081610eaa2a626b1cb29092202e42f74d0d917234326b0ce590c12396a482c04119c117ee0f489048a731d942fd405780ae14e26adc0670e05356647b8b049aaf23dc5824229830a08a26aac41b1fe932b61118837195a027a68ac41705523452519c09d146603726a9c16d1635346e04e871e8f671ecc68d4c019e423c8c6258c00848328441204d518c7a29aa6a7cbd11be6249c3214d399bbe2f446f989271a713536111838a969f05143284a7f95522d3c53f4d4b817a19421c5c043071508fe11f853699f70cd418083a8853b0aec14e453594ee14d467d833e9a9339ec1e54d479ffa313c7ff4d0b97ae010c685413398ba018603081329a8b383c5434b05960a32545804d4398fa29845844d4193e621ea65cc34d197132de18a8a6886a70d4c65b466f8cde1ed269fcf2b155134f60218b1a9a770b8c1324d398eae168a3dac7b5138d34de18a82a48e1b1dbc568876510261c3269ac5a31c7134ce2d187629a630cd4697c4890bf133c63428cf09a5b1e24666c6a10ae11de666687788eeb1dd43248777194e1de2695ca21161128067958aa91e9d003e007886484831acc500423f847e090429c4d299fe23d3c7ee8f63171517e61d483a5050617e2693ce77072d34961d48c5d14ad1da66ae8bcd179e35cc4f587689a4730e425b4bfb97f62f5a38ac2890e292fee1788bfb05dd348663e8b0a8d2f1a5c3244d1f8a422f42226cffd089a3ffa443ca61110d23f64ba88fc9a3b3d447b1857d1ef108a6114815a9a371dc45d84d198d860b4431f8362991b1cc438f822d1919345e5bb89b29a2b0d2c1fd80bd07e1344e168868d8d1a2902688c7770ef1343e05e86cb16da2f3a686c975187d342e5eb83fb05d12efe5bb8bbe9a13396466e8e5a9a0f2f3c52186910dad34162b8862b0d4122863e588a08c0f0b5c3034d03904e2f925a0c7671681280647b8a3b14010c8633c8b81064134062e3881b913a298c40d4cff913a206a256c64f0959241666e82d2878316343508904877b0f041698f6f077a3dc231cc9890c7133f64bb8978838307044bc4cfb8cda1d1a679c89d117e179214ec29d187d205e4bf881699e307140e185e10da6315c4bb4ce99796339e51b8a048c7722fc4af461d8c760eac30e82d099c723dc5a44cd98c7e29aa117c68b0b8d086610f822f04310e4e1c98778991b1d540af4c3f92be315c4b14c25843e08c410c4c238f6a1d1a600c97505a92b1610f8ab78462085a4b9c57d0efd247e40a8813013a25cc16a490585ee15c448f479d8f3a15c2354cac518462412191cc230d52336419149df99b21aa44ef464799b21aa46118c250c8d1de661187788c8b1aa466c86448fcb308c3f24579984615e21e3c6a9078d18d661186a919b2309431a43938d5233641c947698d5233643b446438d523364321464b984633643548c250c951d6e354875a8d2f1aa466c869694931aa466c8a4887df1aa466c83ee87a71aa41e941cb8d52072a2d1ccd90b4518de66c86a90c6d1eb666c87ac801733640058e291c810bde56282f68ae32b142b84aa998463d0254bccd91c4d2a1e66c8e24942b308c7a149c98fa21f4c2e383ab161918e647b86388b2b165436b49c58c7e2562475c81311d523b608487128c73284435e863891bf1af44234833979e1ac452188df12f10ffe5eb83fb11a50f5666c8c230d520f543bc8cdf07fd12b6562879f1391113662782dd1385011647b804484d7010c06c40978eaa2a6c64a8a96808b0114135809704222f5c15584fb0a3d09ae1068211012e1b240fe8209017a02d4022826b028a2f5c26d8a66881f2c643c88b02862f31f40ad426b851e0b6c2078755014629845e8852f02fa05d405f8031062e1e5c0a18bd304d60e5425a8b7509de27ec4068ce2862f028c1478a6117a214bc0ba817d006202fc5818b0118fa06145e9826b072a33ac25a8aa9089a2f4c1358bd70086028c3aa840916ea338c085833d04ee15ec2bf82f9062e1bf2226cb750f7e23b2207c74b17a109ae2d5859b0b5218945ea409f881e2f5a04bc0b9016a07f453d885f19d209ac05c80b510be01141048bd7008603fc07d8bd70812040453d844d1326267c504809f05d231f46738489095a025c56a444d818a2f4a135c14505b6029c1358c5117ae103c6788b02881f31f458c8ab684d7240427780c517a5044e62784aa81fb)))) (q (q (q (ReplayFast.packedGroup 6 0x230a6d0c69117a926863aa89a098cb1efc25b45eb8d5e31942f54beb90a62faa5e1c7cb17852b6e0938ada97d30b3c02784d48997174c275419183220b4a08ac1310229131658c8a611531045e26584c517c5045608a84aa820f041c08b8be88bcb0a442f24d1385a60dbc0268312928b3fa42a0894488af115c6894d9f823a077a6cec9271a8902c62cd80b09b37047c56d4b7f96fe3ff26ccc61f05a12e3647b8b8c902320446cb45998b3233aa6cbc6410d9d34760498ad494532f542ce812703a524fe5ea859d1451195627d865492471d7449f8a86877f21cc1df40118b36004225ec11f097a248a350cf5b1a3a1e9c5c184250d41354e20b83f095af298456b4c4b9c5a38dc6a98bd2903f1b1c67c47e396c6326c5b047dd9e1a1f8c3ee8f211e46312c78c8975148a207c6cace63079530de3b88c3715122b226c9cc7d14b22c2a6a0cd41059d364640a860e8ed7338c16a47598ed61d644864d8f906e2c02671c1bd0eca338a6c6c3ab1aad362e02183fb0e01226644c8bd49b132f3c4398cfc9b0f019c10e418f8f962e5c0c74d858032005c00d89249b073cbc3f24d818522256250ac6b5142925ce665869317a518d631a8972842f085c4c94d7f8306283210bc21717a9310605e891292e323045418c40923f25c448f4217842e06521dcc6850ae90bde17b83b891bf213446f4d7d903232326bdc68b0d9d359e3b98d67072d35e6426835a8b2f1b1c2cb4d778c7a11e26bacf79084935c643285809adf34742124d6d976e3c626b5ca3d0dc1317e62f85749ab32dcc6784d1f8ebe2a6210bcd1f042d184e00286129aa71d8402b4d2194e60b4a461c89d11850ffe5eb82b307fd338e3d888eb0fd10ff63ac86f2879f0f3c1fe4cd395061b6a59bc96d19f923f659b8d2690f7361c1328d8486432f4c3dd884d0641206e5318cd286af072c3ab42ff9e5e2a5a17dc04307f61c0a10bc21700a224641ab8bd30d1a2f3a10bcce310f6085c47e887b19c6085c17d8bd700862f4c11180bd07f6244417f8701170224640288bcf0d22290c5e88913042a05b411c81a5035a06ac5a288a713e61d545fd871f11ee206a47ecb9d17a9206e47e8639979e099447583698c7a17aa17dc0bd17ae0fec17d421797a6338c111887b1a1e085c2c38bd5179e01441b4891911ee2c140e88bd7008619bc5e885e90a6205b42878b1a8c2723ac38f42ff80a218e417f43579962356217fcce304462f5c48c805110f62f4c52780bd11ee2c1440d8651173a085c0d681ab17aa08e44f98d0b18fa2c2c5328bcf0e5a308c55442fb85522fec17d82ff07e2184c1ab47c794ca1f1c3ac876b195d34563d88c5499c72f346718bce9a0734fc02e8c4b0eee2c74665487b89c221ea3c4cfdf1fe2402c3cc858d05ee0ee46668789200a401c2a08d019faa1e02678ca5b15712e7e7b48f7c8ae340142b848cb973e232a43dc5d110f629545e74cb18f2a34041d5487b80a217441b4887b179a2f5c0218bd1179e1b046904c119ffa2b1c7ff4ab59732265a35cc34508960b3a30ec6b903361872497c409125d0046008800d15692ffe6088bcc97d300540088bfe942b33c45e749a18356004465848a1836206dc5f447c990a622820dac1b1036a26821f9c7c907e50d3e1a783f28fab1f243ea43e7869e1f5217bc2f707cd0f3e17b83ce8fcb28543f24cff942a3d5254bca151ea50e361c68a9686830d0454b43cb9cfa0f2a543ce11150d32ce1548cb2991b0c3464640af95aa02ba679c99319c533a652e8cf299a7262c67f4cad99a62f5a597cb2f17ad2fbe5f78bce8e9f066c3a74bb383862eca5aac1b116a928960d28a24994710b427a896e911b29ec446466f932a19ba3d9ca5f0f65308e3358c229643190411c84c090032c845e740538c82014a087c755021d02260388063011109260e882488c9320043244acd97aa1a44566433380820cca624cbcf10e620ca524ca490c91302e47b8b0097f31ec44234bf783a601d40ed46458eaa2d1202bc05718910e5e322839691df28d44774b5b97aa1c6436787711553073c1684a4f946a2d6a2fbce591cb617dc68145a38b461d821abc3570c3521ee51a88f7087920067168a488f7340141e0c7990f120f02366ca110d6633a2350cb071fba3fd47f89009200a1e642b845df854e1c521b0c36108490e260af8bf702b90d4e04a86d6868f0d1c54341ef97f22a1a02ecf2d155101460288bd300ba29845df41e59946210a02ec91900ba355a0ccc7550e3d042e11a835b03aa07bc0f28be280bb06643dc805117a21a8460a8389123223dc02e83df1a1631f45858a6080bb298447b887b17a21e5c5eb804307f62f4c5c0834b0b362c2c63e8d0b0dfa0ad4157810b045a177c4288a7300ba213411683ed07be177c03c8ced05a60464663410b8d9a22745aa8885052231741a98cb910be069c430810b18161efc3aa8801158d1b365e883ab05b21b3411a89f3012a069c0e9487b87da342c63e8a6116151ee65ea86a187122f5c02889191aae23dc021819907f62f4c5c08d0f044624446568b0b14c114de2e88d1487132f346718bce8333014452a8bce80af359c731405183322f3402b8bd300a22f441c48cc3149e2e721c4cbcd044612e468789d5096e29dc61d8bce84830a441c4423f97a237cc49383d4826704cc1d4419999c6) (ReplayFast.packedGroup 6 0x37745808b0d12ca0aac18e84fd1c3a0baa27cc6bb179a07440e68bd711f2231451a899f1c0e13e415983fb14da2cec6ee8b0d12ca0c7427e8e1d05d539565c1857d1ef1393e48b8c069c0f23e45368b3b140a07445804e058ada2d7a59fca610c49206e47a881a8d03179c4cb44f18252049c34043a7998e0e9c5ea809510e613c2523cb3f148d380e32089ca948f291c2a649d797a214844eb4de9852223146634dd788ca36fe0238bd69b6f2f5c15b88689b47064c27745f98b4217e26c9c10d03060e225dfc999177d362e11c887302fa38943348952986f007400b833d09122b5243dc03b14e5070e0e281c310f62f3a2dbc5cf0b6d3066116884d0429042e0858bd4871b0e3470283411496377c60c8e06974716ac5d14b4d94be30da3a6cb4d0e99359e6d18bd09a87359c5e94be997d22f426a0c34d1a810e5e02b83968d9b26243664bed8f962fb21f7c3ab1bad015e1f7805699c70fbc7014ab5838e338a540c99f156918760d8861c939f273c5404d159b6e2f42650cde917a1324e6c58bcc820f003408343bf877e2f3a32ac2ab0ca9317e27d8d9285f70bec5e64be190e6345251cc4fb1a85069e22481a71471263e5b28c9316c11036115840c8f9f26a43e7473b97aa317c39d45eb8bd62f3a346c98f0d1906d64d381b496a32f5c1fa88688433068c10c4a2d945a33ea4d0c021003a064244ac04302b11d363cb83ab0f2a0c0c5a845b9847221cc0e943cd8b522f5c5e78ca1056a393c5e883df07d60f941f6890318e2298444f83cd17a62dd43df80930e0e021c72a884d0e9a2f321e6c9f313420254048889517a20b6c5e987bf14c21b1c093884d046a2f8427789a71352267c3cb8bed164e16e4672817d10ce0f3410f822503120a1c67d4be197a621345ba87bf1476165c0628ab11416286c22488610eaa2a143068549058e36fa44ac895179926865e98b750f7e049c72b884d046a395432b81df0cd62fb440c89a717c226843064e57912a2f326dfc8771b7d39565e981271ca9238e4d488e29cab08d439886571032077a729c0d702b1393e72782b517ad393e48b82af17ad392e03c885a99eb29ec0d285e70aa22b72261c919167616a42614c6196022c0c48c8c7d18c233d40ac4ca58b5216ca650c2b317ad2cae129824d1a011d1e2448cc68ccf2984062427f96562dbc13f45ad8e8e199c5ea8095046a16b40e94c8981563282554cb6f1911219e0be8e25194909fe43386e484c7098c13f44ad97ae13ec021840914e6170a1c8d005207a12b21c7c38f0722075212fc25f1551392603d807103a9391e5e785e105aa1a1c3574e418f7e2dd45b24e3f808e0baa71ac5d30ffe25ba719c26706e9295e5e98b7512d91a6e34d8bd28da32f4c42688470da20d52409c04d02f111ce239810d08de2b4c3a88a568c73204c31c4e3184ca17aa715c3f901060dd260dc85b05a6306c0bc469b8ce61a6a714c4fb162d368e2d3817d009a368a713cb3b14b230224f2ca6d13c938960be803102e9388e3638a3b05f938861d983789c3f04a40ba4e1d80862f5a130c28d04c1386e27d8d3c992f298420740618ea201841be4bc38ece2dd415049f1933e2f0c64b89f0977b0dec0438bbd17a537365b98dcc9503021c5404d6b90e62cfc6b54e018d62380431186329c03380466789a71a313866204803f190d385e3b38b75153d38562be8f7c9c270cdc133837a93cb2cec47b8c08938f12fc4f2490597ae0c6c48247cf8f9e271a708c1a503462d92707c291118a0e8a706c7b7172e2d922c5c4070b1609d41be4e0b89aa05f401889529c13021c1bc4285850a0b4a315c7810c55380e02b8d269b370b4c1668d9a9c03333c4e64dff95460a4425f85b09bfb021c4e786da95631efc5584dd19ba22f4a5edc99317b537e65eb8315147627f44068a689bef216c0be4df594aa1e543cb84ee9bdf264c1b84ddb80f6376a6f6c863125d37a60c18de89bd713bc5fa4de9823a05f26e8c7bf109618ba545c183030e216c1438dd08a532dd44cf8a8a8a0f2f442948db684af095c13e82d4881b10342834de7979a02142018de581d203626f1cbcd081201e204cc09900e20e926f0c22309212be657c83769bb7028457c8dda9b3b1e845e88df31bf6367248ece371446394c48e426b979a088c135407780e201dc1bb4b4197a621745a04ddd946a23dc46289589bb7028403d83769bb309d41bf4dd78b8e34623acc19d0eb1375620b828f18b9374e5e68bd7008601e445d4dd19a4a16c202bca510f4237ec6a28e390c6e015c5e94dcf851a110442b4dcd93262d826e5c40907ea293c5e64dc997a205f44ce885a9b8f2c645814dc5830e254a6e1caaf1fd137060c3803d1ac9359e3218d66949339145244add89de2d820cbc43f15b906467028e0717a2065c0c84a7d8f9629f266ac8c114e633526dfc86f17c936f62448ad29b77194c5864db9874a0b9c4ac4db7830e01342d34cbf8912218c65f4db58a122f5a49dc8a90b61141e283893a9a032f4c5ba871e8a3f13ec28f49458c9e251468090069b6713ec2754db18d8e2fe2142c2cd050a12ca32bcbd5024e195a673c98919cd36be14284b49b5b049c5ea4bf990e62fe26d5c6c7114536a643987cb17d5369e0498a289ab3264c6ac4da58af21f9a6d1c11d05a523a611888e894bb1d5443048c394ba)) (q (ReplayFast.packedGroup 6 0x1ec45e94e1f8a5e05d25f3cbe716dd20ae4158bcd179e02f4364899f16d920ae70f8bd1041a08244458bd30f7e2dd46d08a570c1a20ac49f4e1f8eca2f4a3b6cbd30f7e18321fec76d07f93806320812915fd032653d84d9019136a61d58830862b0c5473e4b6f98fa387417446e5962a215450d8b6f0dc92fe65fc8bd294632f3c3938a310dad3246320891902e92fe65fc87be93f727f464889fa9a631d9c3d44bf997f22f3405c80b510be36825fccda117f229ec1068209087e2f3c5f08bd117aa23b4093802702ea24646054bf997f21e5c3ca8967149d34667168d428f671e543d94bf98182030c42f8da097d705d432084c096f709bc5fd4a759c3e2ec2476c85f00d228a2434cc0d1689214e2e3831c90632cec605406f97c22f52012c02500de030c06088a88ddb105c69846718b563072332c86703b901be0378bce8c4723dc18e40ff8f222faa037c209004a01145e680ff08661b240fe8bd70c46240c0158b1f00de15cc5e8462383fa00941048045179a03fc5eb8e8d18f221a45e8857300de22a207fca7b0f921e445ea8bd10b52049c63488a9004e23dc5938174805703fc01582ce8c2f246460445738a1223b223ac8f71d2901be037806518f21512030c48915f100965e78bd7004a00ac48182090d920fb451d8a2f1c4627344fe833d134e20342b980611d2a0ac422e8617028a01943c58bcd0ce238046d48bd117a6067453a87d117aa30a423a85ab18d1185e5eb850904ea00940fe845d00ca0dec4768bd080c32f5c01283ed1206388c13a8a3b0d9227f440689cd134e0cf4517820d041207f40228bcd00c227344d386c9147628bc3c5885316f638045ea87d10b52211c5e881271b1629e459340618a1237d40308bd10fa214244358a79164e188c0c386168c4709d42448bd306fa21345fc85e718b61992030c4ef1a3218fc47886ed0dd2188c4608a730dfa1d540308bd30bce20c274acdf5063923b643588630c2e1222418c7bf0db5185e02088c08ae7083447641f784a603745ea812103ba074c4158831104e025430b81f70ae53a467488bd09d271f245ea4e91830e2304016859288d716142354025804a2f3a491c4f312dd23b6476812317a123764d288dc87df29e419f851d11b909862f38585131d00965e88209041a01140128bd704ea030406189231a81009652a89a713520cf45eb8c791bea09d45e6850905d2009402383ef05b60984167806917a62f8432b8bd0818f047406340eb81d6021406c485997ae102402188589acf06346b34cd78b0a0ce42d0857a8e2f0bc42058bd705da011c33d871695df27f44ff89a915de2f2c66b86f296fb2f440c3881280b301640ac8489004a0b3c037806915a9248e084874a917b09d432f4773866a22f21cbcb7d17ad06464ef8e2d0ec629444918c4b17a61dcc1cb8d09163a00140c846238c46011c0ac4e8f90de0d9a332cbd5024e1992746c8f71c453a2e13b827515410d8e48083629d0f09b47434e8997ae13ec1558cac9c4316144de4b1b810a388201ec2d310b600f458d4e8784e21832101c2510982080c16a4da79b4e2f52482cbd704ea24126f6cded02b53a161d58b02899309dc13a889114b62a6a23ac12902420b3c16c878b05a211d42644e8399be34fa1ebc3d7101a1cf2740c9a9134e1e2a73fcf151caf34fc72b8f229cd734247354e7d84de0bba73dc8631689382e5e881270a420244705487b97ae00ec43d869d02b539e65e8886317f91c565e78a43077d09a621d82cf06a209a438a446b8b3611aa73bcbd1051a130a73acbcf0d8e28ec1284e738126195a738c1230a0139b652d80c49cd71a4c58e8bd500063314169403994b22d0a019c0b9007200ca5fecbd102fa2ff40bf4e69979e1a4451b88730d8e1b5a0eac073013607525bdc7cb16f5398e2f7857a8b3317142cc4d2391fe2404691421b8f222f4411a821a9b4329846d0414d97a62ddc33c8730827703dc09d814d17c5398614383af0745397e433811f05a50e063578a6b070139764758bd2991f2f547218693191d381619c8b609b432dd44c74b95966a2cf404e44cb8566132a5a3c16512a52c46002885a94331b1c5e7496589f611744b74527810e0d6a28bc5170a4e2f8a462cbd30ce62862396c183021a058a35dc34b185517ce3b38b19054107ce1fa8b1083a3267c51a88f903a207cc50244f9934228321b6cbcf047208d46d086ce83e729b40f942b980e6075a0f9c1d117ae23e40f9831d057220344628a3516762c3427e872d1c7d0c76536831196762c020f9c19d03a2066c1b6880d17ae23e44628a35133e0b5c0e78797168e17cc51a88c5033a07440cd836d0f2e2f5c0e78b47101a29b447c8b95133e174c59d895912ca2f4418e865509f60bac1788e05008603ec5e686bb09f2051c0f9886501520c422f9cc77167631f45e8895912ca0c7417582f11c3a2f341338e5d034a17bc2f94e5d9cba174427c8bd310ca2fd42948bd5144a08d4090814706213976536899f17922f4a27cc21318e213e25a3c2a9168d38fe5eb895912ca0d8c18e8e3e9c0f06c40cd89d194da2cec4e8431182fa0c440bf4e05834a3812396c63f179d1aee51389e309f308e43968bd483a323e435d81cd03a213e44068e0697932e545e48c7516bd395e69f8d0312ea3c82703cbcd17ae231451a8a6d1676) (ReplayFast.packedGroup 6 0x6140c18bd7036631f40948a7b0d922c5c0a18059163204a420582e113fe27f419e89a9134e24045e5853f080e100412d877106422bbc5ea8283027a1074697405985e203ec02c8187030629ec19e899310c609bc56a82d300e21aec6288af90aa6063a02cc80f04de016416982db0d7637ac5e9493192b2190424b81749143064c065454d8c82091a172cb1914f61aec5e880cb000a2f3c2a68b0f18fa2c545c2859f0d5e1b5c320863d107a21bc0ba81930e2a288426f83fd1696287416a893105c9225e5e780a30cea04a45e8818104121b245fe8183030e20443768bd49023105c19a8873093e2044151441d883a2f8a419cbd714f606cc58484d905d520ae0228bcc8cf731f404f867b014e03ec16747df84ee0af23b7c1290d5a2f3c0be8bd114f62aa4397883d106a21cc35d81dd10ce001474385e08e5f04a4367809503a61dbc55c85e3186e2c42356cbcf09821abc04a85b88ceb028c53d85ab0aba39045e9430596ae2a3a051c0a317a106ce48182ab1609028e5e980a303661b2447b89f9060a2f542d789a7075601144158bcc860b06045e982110d9227e419e87bf17ae083410486a716ea29642d789a70b960eac32a8b011606246463e855916fa12246978ad5179e01a404882d31bf2136c182867510c119b64248e8e8147028c5eb43d19b2e0a8a1d3cbd510c22f4c3aa888b0f7e19e43ef40a3814602f45e686c911ee2844502899281470f440d982a9017a0604106820903fa0cd4144886514c20fd419a8bcf179a105c14780a3024239e466340a397aa1f2c35687cb172e19b409480a31cf60e9a356c52f024612a42d5866d9cf21c4c1d4888b150a30747044289851221fa2e5c5ab0b422d922acc11d03062ff21e8cbcf017a2f340d9821107a229645eb88f70caa103a1e8c6a71d2506ce1068209106602f45e68bcf14c206cc33187c907a22e342e543d1906602f45e68bcf03661f245ea8a610cc621945c68dce83670094364820d106602f45e68a61179e08244e981b312322cec59a8c8b167a32444b08559179e2f4c3df8b7518b637246c583d10cd115664328e7712362f544f6866d18b506ce4e9820d106602f45e681b30f961ab42d682db0e26222c2e3855915091ab64198bcf036621cc364820d004a02f45e687cb13a629844b18bd707a20d32336caa914d516b61a68bd687a31c4c3aa8bd314ae2dd414f8cfc869b030406188dd10c906ce0d989d30d92083441980bd179a29845e7820903fa2f5435d86570b5202546e48bd70946256417a85310c8221043ca8c7d02fe216c38a86ad0e5d06ce5eb8209041a1b2441980bd14c2274c1e886bb03fa032c13182db17a61efc0c9ca610d762f3c1a68a610d762f3c5e681b3033616b400280210036298435d81dd179e20fc41b81930c7a313432b80950d5a0cd41fa8527190d16b651c871516e6266433685ad16d10d362e3872f18be1c52131c0c1018621944f9834d04c51cbe2e389591142305a38ac0050042006c5e6833507ea09bc643866117a6021c2f3884d04f61b6c2f087551bae05620c9c19317a9032e0ee885b168a032c169804102b6317c51c88f510821a7c1d546bb97aa02440e98bd30b561684720469f83ba2f5442d8b4501960b4c020815b147220fc0bf86410327091c459819303a50c860ee8a610f2a28e40af869f03ba2f54048807b0142074c190867115f1128e4818a6711ea23ec29f820d017a2f3443282db0e962f4c2e3875511162dd433587de87a3274c01286c9041a060441980bd179a29845e782090f962e5c43989a50d761c543b8876f19fa00145eb83d11206171c34586cf0c820fd4533859302ea219442d8863094a128c44b87410e5d225e3e5874b0eaa025c4458bd30db6225c3358bec87a320cc5e786c9017a2f34439820d030229844d2876f17ae33f400287cb172e1aec4e980c1018608244ac8c5f1a1a19042c9817510b612942518c5d07ba0f4417581430e26219400a88dc93a720cc06080c30246219446e8bd6934b2f3c5cb88730e2a2b224d1c75502b123761338d4090672f4c10686c911ee27e43e98a6116ea1efc62d8045179a16bc4d383ab11be2c9c5e788731b5a362a415cbe1179d1f4e47b85af0d9227e44d383ab14c2082459d862312b219045e987bf0a4229d45f8863f179d1c5656787148fa3104c21545cb97aa16a470585ca8e2b2b4467e425f9c3a31f45f38bd68303097c0228bcc809b01340c381808dc72f540938e25127e28a403a8e5e8da30bd429e469f85a61a06020818702b5057e06580d302bd0bd6093864119221354582425f979e298412f8bd517a2049c415820d04121b244cf8a3711ee28143408bcf107a21043e987d1106622bc17a82d08d0316a40e981db012a01d43408bcf146e267c00288af10ce24642908b271b1a20fc2a488dc8d0320cc2f0883f0bd62c9c61742f58c7e1b8a15ec097157e2a8463e81588547387c5e8425f97f21b247118b990d02312405e8bcd04122f3c5218ad70e2a19042c988730546341c31f8acd134a268c28e825f0da10a8e5e788731a0e1c943488a31148622dc4e989db05460af43a489f114421a7c17a4bf9808a2f34527899e95af2b3409486c919220efa4f8caa915ad25460fd89628d0308341088bf91732388c4cf89f10d020ce44a84c49905602f46248bcc9c47))) (q (q (ReplayFast.packedGroup 6 0x12a433184c309462c14298883f108231f445986410b26216c131871516e60e9a09bc6c9179e21cc00489410b5a1b3c16d822e818b1b241068045179a298410480c50d9201145e680a314c22f44004829117a623dc2d789f905320eac5938c0f179e063c5ea40c5826e03140048299008a2f345e7818f17a503160628bd2826f29845e88bd519ca04dc32b40a3808a2f345e88009041a082436481fd17ae06cc0228bcd00121b2409e88f7030201145e680c10186217c0048209179e21cc3e58a7b0d921d2444f80a3113e2f3c4398749126a24dc5858b1503f5028e0e080a3129629ac0fd8aa910aa2d8414c8bec83831b245e78873038229ec44f8749066a1f2c5e8895d0c82164c43183e3049904f65e7813d052e063c5e941b397aa339432b80690366030c42f88f714f62f440488663012a2f3c5e6825b14f62f44093889f0cc62f3c2d48bcd107e20f443b82f5160a032435689191552219c5b089930e29096e45986d10c82252c42085931616216c63e8cf30e2906ce53d813791ee096a051cbcf0d16252c3674009814629ec004856b067a03145e940098412028c00481b317aa2f4410681810cae01a40138045179e2f3404881270b52339453d86c903fa09b409b866311ee25ac5eb83ed07b233cc141883f107a2c9c064871510cd0a0e5eb8095179e02445e8812711661b5c3208c910e42164c585879b10b631f4534426d8412028c0d98bd517a2083432b804519ca2f3453d86c911ee096a09bcbd1051e14bc4d684ab026e219a013cbc1004e135212dc095012216bc4fc89a7075627f45e78bd1024e2c9c17a88670d5e001439186dd189a04020d9cbcf0f962f440c08045179a028c53d82090d9221cc0d980c301821ffc42f833507c61b9412d88ff031e2f4a12dc749113e07ec320859310c60936126849509260ea2126c24d14f6316c24c8aa917d509360ba849d075107ee43987cb100213043938aa90a762d920e0cbd10a5e2df4316848917b22f7424c809507a106ce3648045179a04f447f8bd3031f21345f6818d8cd61f3a09ec5af13f2269c1d58be117a504065e987bf1af103ee0de81c0815b057c05681dc81a7024461b40cb831a204a05dcbd50b420d4c0e940a98d5a29ac05d4059967623dc58540478122216a007cb190a49002605186c917a2002406585ab172e2a9400780bd060a1f4c5ea8bd1041215645eb804303fa082405e80b500b202e45ea8a7b041a1b24204804701220dbc33d8833162e0bbc3ca879118be03ec1378bcb028a02a434f400f91ee003a023cbd7081206041048c89028a040407d8ad514121222007cbcd01962e5c5ea8009155a2a942d58acf15a2028c10486c9008e221c5ea8acf15a22f4453d8181041a082436481fd179e178406980a90366139c26c84df001e0604364883f0f2a04f2007cb0d1512063c32081670bc61abc0ad883d012a23c4657800f17e1063e5eb820917a21564364854303f6024442d836f0506063c6fc41fb83021b2400789f91bf230dc42d41b383021b245828b4b107e04f2069c1d30d5a025432086d715fe034a023c95912c619040fd86a3112206cc5e785e1008e02a46448175012a137c06986d6808f03043648865005603ec5eb8c5f0c4e0bb438b82f1008e20d4205824d0bb506ce3e98bd0832732b4697418f882e0c4a09ec7970dae2fc404a800e81a720fc58240cb80122b3c56880a3041a082436480cb008a2f345e785e1092e12840ba86410d59032e0518a7b0aba39045e94009814629ec004813d1676034c5cb8b8f170a16ac0658bcf017a2f345e880a314f6083410486c90ffe128415186570c821ab440088b30e4e20fc695413d96762b22069cb97019602f45e68bd717a2028c53d820d04121b240fe8b3b0ffe125c250865702ea025432086cf107e0b9458440cb97ae00245e880a314f6083410487d316762b2424b849f0942122c5cb817d1c4a1aec0ee80d310ce12241378d3680b329ec36489030056139c4fc85af05b6029c0548c97134e0eac63084ee801320ac051867517a229ec0c08025041a08243648009027a0024022882b014619d459d812914f60604012820d04121b240fe80c301822f3c0658bcf025229ec5fe881117aa07740e980d300b22c2426f8e250dd9032e065877110e6125c42f893102ea29f42a685c681972f5c0948bd114f61aec06588410f2a1e4445040cb8252077453d86bb179e2f5c5e88b09161a139c26c84df11ea05f40ba88671392034c32080050d5a256c2f081e707fa09b40c98a9d029e032a09ec7d3027a04a45fe8bd114f60a8c32e86410e5e2dd45e9413d82522f3c5fe86bb17a2216c002813d1c0211d209ec129179e1ab439187210bc209b44f38bd2819709dc1764059907e22cc7008947161500260518675167604a45e8818104121b2400487950f2e2bc45f88bcf12622ff44088183030e1bb45ea400997ae028c59d812914f6082400480c301822f3c02c8b970f962d3443987ff092e217c5af88530a9a05d202cc897179e030c63e8b19008a20ac0518675167604a45e88a7b041a082436481fd17aa1aec065860305ca1ffc4768b0511ea23ec29f85f50e2900265878bd71056028c33a8b3b02522f4453d8181041a082436481fd0fa62ff40c1805906de1aec5cb84970546197432080090edd016658c81870312) (ReplayFast.packedGroup 6 0x1cbe51d80088e5b296c70647278e2e3be2392c9991ad1124e3d78492869f35241a7449389260d3a38bc7171be60e3238bc00b1c5a38ec3d787d50e2e247237fc8fb0dfd1c5e5288d9c8e172cd4586470983961e82331ca610cc51bfe31f874e8da310fc4b746cf824e300a12dcbd51c861a4c12d43378a121cb2144c33705111b0e08f8d128d432f1c08a86fc8d3f15b46d3885e88730ad421c469982ca140233ec12102fd19ee08c81328ceb34fc02e8a0d1342192232ec3bd0efd190e11182fa8c13190c304462b9e1a3c542ae443987f20abc02184388c3b0d2c5d6460b83ce3382304c9731491181e2048b7506ea09dc13a8b428c071c2c384895884e70ebc13945fd8c5633321a1cbb10ebe2ab454f408d845a1d543d1889481030204046834303422eaa2facc3d17a113c65e88235034613c22f6c3391b79178e7ad89388bb709bc27d8d208b9b2f4c5418aaa80d31ec442480688b5f25444ac45ad867e12da2b5cbd50f6221cc44d4569924e2f422aeca7f1a7d15662e78b2c8a9b173c21f857a80bb34fc02e8cdf0eed1046208822b177115262048e3285170a2c61643c9957a2b0c4b1408f811e0e8a1e1c3c9078630322a1c2b30b9a13aa29fc043089514ee6328c9b1789149648b8125059d13f64c085da89e32f445ea852102590ea624482d3050e0ea226fc1c7189913765e9885d0c15136648c8521160909c613886f88987102c1fa8cf8895b23dc63940a1814201ec1bd44a394ee0cfc53c860689432984308449997ae010c27d83fb056604ba24bc33d075e331a249c91d1a91122e63585fc86e3174c4c9837088ab15645e844258362066c6d44321813a0c84465441d947628ba063c0c717a910562ac8bd0825b2f4433e8c0f025a1b8a17cc2250b7e143417c43a78fae1f8466f8f1883df35cc0e581ef1a720e9a201c57f0b062f8a1feca510ead0fa609382a2878b02141e2840306f50f666fd8d4487a32f3c3618d7b05a10e9e5e98e2d1896068c647439f86022b4a1a9cbd7179a010c2048de30d390d365eb82b7165d0c8643a809c82630b4c244828706fa04c42d843139c4a254c0be43058346278a172cbe3022e1372170c3a907460b9c45942999eb63d1c7a78f691c2a0f8449c8425160e20143504297979a17842b442838e0201e466a40118a5e0042126c64d04990a063b282811052208c5108a9e84db286c4fd42638cd2127422a425b9ca2399a126ce831a0509165e78a3b001101d603a80a1074907f63e382d483f710541d68cc6814725945eb406990da211a004c06917aa028c00487b317a500260048b7517a500260348bd5014601145e687cb172e296c0048b69135213bc45c8ccf0c3a2f4c426896d118a0b52034c0a3171a01a20e0c3350e8d04f60c380410bd904de6c688f70b5d03ee1d58852818b06e407d406997a201a405e8bcd0012028c45f8c8114b60a440c0820907d20f8c66380c510c6275a062cbcf1aae363447b8795107e21043cb89a91b46165c1cf80950a922092034c00901462f3c52d82910302082423a80c5179a04dc0e08069172e1f2c4398c2b027901a6104820d014604dc5e7806908e907065e7843f08e904de0628bcd01462f3c23a800914b62f441488181041a082436481fd11ee27344fe833d026e2f4c42681c1179e27345ae86c913fa0b6c0908861150a2fc436e863f0151070609381c110e604f20e0c80d17ae13ec22c86bb08ba070443d82ce826f03145e686c901462f3c23a8bd1042223dc4fe8a1b026e002445c8a4714b6083410481fb05b604844308bf117a61d54445863f16ea38343b682590c1207720fdc0c5179a2f44364821101462f3c23a88f713fa286c5eb80091902291c52d82091bea2c3458785a9024e0bd44b281fb18d108be43786d683ef2f5c05a814508ba099c46940c5816a028c5e78475001232045238a5b17a20a440c0820d04121b240fe8e8d11ee33dc5b68df5161a203419e8bd709fa2c5470e809f1c3629cc3aa8863030e24bc4998bd30f7e19c406280870e821c7c36d84ad117620d40fb845c83832f5c22e887e836719e437f40c5891231fc64340a3841208340048291014606cc02286c9018a23dc4fc8299179a2f3c0c78bd283672f445ea806910ad04f65e885210b52276426a88630c8234ea034cbd117aa195c0348026826f19545eb40c597a2028c3ff8211018a028c1598bd6818b25bc27d8bd6814701145e680a3018a2f3c0d98009027a0a645e88209038208343e580090532298448c813717ae2c146c7834d07561d2c1228a84838307045e788730f9629845e8868b048e2fbc320894112961c94393817516161a6427841c187562f845e941b38d9208340c08045014604f419e8009053203145e78a6117a20a4410481fd17aa11542d4812717ae12a433184c309462c1429888410f2a1e5c1d58c7d13321c5434f413d818a2f3c364820d008a2f340518a6117a20024148820903fa233c09e80a314c2233c06281b3008a2f345e78919026e2c140e087cb00121b244588a571b1107061d58c2317a506ce3648045179a03145e788730412002414880a317a216c419a87c90f9603040618a6103fa18b4254812902460b3c00081b3002e006c0c38c1b0b261d54320802d195e1b3c0ad868b18fa171c74241b383020f8c692413d97aa195c093809117ae)) (q (ReplayFast.packedGroup 6 0x78e0f1824e92831904094817a84a719cc129835a9273168c43d493780ba3d3a201ce450805114e3848833124e114a25ec8eb097924d663785a6926316a4069488389de2dd4678487f875e12242fd8d9e8bb317645d3483b8f7e14a2412c4530d2636523decbd706aa241424444539a6a114a3ddc7bb0f2a237a307c00f0f622f54093823910761ef43dd86410b8e13640ba44bd8c1e0b52142c4bd05092076157887e896b283425a44539c8a393422983ca90032dd454047eb8b5215ea3ecc40901060dd2388cf0108c9115e31f8456880734d420147058c9a0172367ccd30d4b010c6eb45bb8b521b3a2d6c1270a5e05d22b7c9931a2d11963eb880088a738b4699440b94b6286c505856f0abe2c9454f435f80fa226a0e4cb3b169506ce5c08995060617a468f400f801e1af45088bcf0e0a21cc388870f03661a945ea835f039216b447b8a110d7a23244fe400f91ee003c19e833516621c445e741f586720cf4333400f801e07d41fa8bd683eb23dc007840b0d7a27f43888bce82d3296c720400f801e2f5a06bcbd5012233740ea80b280e308a41158300801f114c23289190b76035c23281690306061c00781f50472213403885e70fb21fac4398bce8fd705a411c8bd50b42068c5fb47d990b6321c00280870e622fcc50f81a317a916ee33389a713523632232c2390c8205d40938bd510e62f3a038c0d710c608e41bc837d04de216c6ed807113d221cc5e744538c8208e426a8bd510e62f3a1aac2750b0a0df212ec31f06a9035e11c86410b25003e5eb800f109a114c04380d7039e119449885e70db609742778b61179e0cfc387882488cb08e4320859281af114c043800f0d7a21342dd88631262179c1b586db0eaa2ef41aa893708ca035c0378c7d0cce298444184ee8b7708e4320859288a7003c2dd8b7508a6061c0c18c8719ba08e45308b650fd62f5404889e888a708e4320859285eb39045b189a91039003e5eb883f001d01be0218e52801f01bc00784531aae08e457a82f517aa21cc5e7445398fa1842007c93912621af4426800f010e114c3b389410e0a2f3a007c9391262218c0c5806f0b761af411c884d06f609dc49a800f14ca325469889410cd62f2c17a8bd510e62f3a007c9350b0a179c35e884d0c82003c4a087d91532355c11c8ae905ea2f544398bce9283114c23287550086088c0ac4939847219042c9406f907e01ba06bc0d7159501be11c864109aa01bc5e749378e0a2f3a49ac705179d24c643186bd109a0de4497808708ca1c145e7492394be2ec22ddc83f0b7518ce1ad860d0cd6097431945bb8c8208e43bc884d1246179c2dd49238a4e0de22ddc239109a0d6c306866b0ebe2f2c17a8bd510e62f3a1bac2750b0a0dd2007c239001e1d9c58c89190f5216ec0bc48498eaa129e5ba876c894b129425381748ef32f44431859286ef21341bb831f0bce1cc2186cbd317020d6c18688490e3d1d8e7148bd689f31d8c6658ef917ae344427c83d48e27264c5b446f59a22331468488c4896b39ac3bc44039c9a21ea1bbc37d15a60ddc5e680870816213437a4327859e217c38943259676377209ac02100362c2c5eb8c7d1c3a09bc20482290dfa0c941938135023212d429684030bd90ae604d82b8923f1e5458140f18e5203c45e648ff84b638bc48e47cd9e021f320d9c84d0365040e19c85b6801b00340d481028a272f3404380671832144a33acef917ae39146ef89270c9219d402b88fb9e0619320d8c8fb17aa06dc0d884ef17ea2f4a47dc8bf11e62f4411a8bcf14762cec4ac864109a91dbe15b876e91e311743b748ed932633a246ec5851cc512be2558c47095d0c5618a8bd68dc32ce437046438c862f32467c52118cd232e7fe8adf1ffd150e27d8542918b32ac5eb48c39b0622843f2480185fe2004450ccdf1e29226e01982ce912f240447845598346156244aca1307f61cf2018c9d90062309a445cbd714722c5a089caaf02251d763ae8a871be60ff243dce2d10f62f4a443c29112c121ee65487cb0d263914699486d90a2334a42ac50912e104ae609812b0955214e5e881750b4e08f41e1885a909308b44d1483d907a2f42420cbcf1ae627ac3ad483d87660ebc6b346ed924e34ca1ddc18703061bb205fce1b017e2b2a1dbc85b076e0eec60642a584de0f0c15248358b3639820cdc19b199e2712419c7c7144520ae1fe8d329053247c475482397a619e45c08b4084cf099c5eb4813824e1402036c06d1ab5072e0e58a871be60d5a3d6c5691a69124e3d68492869f002c3e387af04b60d3a408c00b0f8e1ebc511834e8e2b007c38a43c78e120f1a400cf31152d1ffe7988cfe8fcb3cc43f247e19e5e33fa1d3cbb7074d1f5e5db8f1a8fa729141d347cd948a3c6a1e5ce6507951f2e7328d26871b0e3471e4341868238ea3e3c3411c79002e1a0800a8ec3277c3b0476393be1d8a3d1c9df1c711d76528875c8f4329443d041cb83961d7217ac2f517a104b60968bd48027004c46e46e38dc62f4202bc0571a311dde72f8bd08c3b174430e476f885a248a134c4db04d11d6602b8d428eaf1f343ac446d917211b2278c4f117a91d3e4c98d16892f267c24b40d3933e034a3a3ccb717ad11ae19c846a80670ab40194595933e30da27ec595179d101e27e8bcc85f3101c17c47419316230a26fc1bd09bd) (ReplayFast.packedGroup 6 0x213462b863d039a2f545308b75109a1ac447b84df0b2e063c4bb86eb115e1daa17dc7bf001e37d462a4135808637b206cc0d90f22126206ccbcd0c82298409a860b01b104d63088c7d1c3a2f5c09a82fb1232302a17dc127046a05d209acbcf0c7a2f3423983fb0f7e088c0ac875516ea2f5405e82fb00f2021c38f88eb000a216c69e40d997ae1e5c3ca8a610f7e2dd416080d90ac62b7206cca610f7e2dd43cb879515ba03643208473179a010c093861307f20cd453087bf16ea316c160854f0b7a2c6c19088f7123214c409a8c7d11690c862d38853125d03665eb87970f2a0b045308b750f7e03642b18adc81b3184c2398bcf0c821e5c3ca82c114c2159c5ea8873179a0fe419a87bf16ea0b6435f868b064213bc06c4567875613bc3df85d10e8903c63cb879515b903665e6804316c231ec2a7856706f2036408d84fd01e21222309c7970f2a1efc23982c114c21c92305c223179911862848d93124a0e2c23085b283cb2f5c2848d9304ea21641fc8335137a38ac0f24575850e12ec255456b8f7e19b2239cbcf0ad6269c4d483ab08e61efc5e78bcd0ad6088c19e86c70c8221cc0228b7514c20b0462d820b17ae164c3bc8043086e061c0c18de30f0e229c1698005050e09944dd89b10dad11ce5ea8235024e121431f833f18150a0e5e68d851b26010c204838b12660a0c4de847318b60a1c23085b08ad729545e744df8f7613ba24ccb1914c2184223ec00f11bd071e08d82d2837b396c26f8e58803f008400f88c4837306e40de8c00838b07140e38c0088af005c00c88c485eb3be438842c180b21904160812705ea08d426a444f8b120e7a17ac667134e26a46c6823519210b065e782c117aa0164320863f0f7e2f343638223089e14841fc8b7505ea315c33389a7135213bc1d58c53017a25043fe878510b61262227cbcd0cce298447b84ef05b6247c05e8bd7087231f470e8987089d0b0602c8bd5179e18fc62b8b750f7e0bd45c98b890d8e21cc3338a611bea33e447b84ef06ce01a430c87fd05820a4c510870a88971efc6d043b9972e05a21afc7bf14c2373218ccf470afa3322106c3390812010c28483551b0a32fa102c0431b2609d430541c39ffa3ffc5bf89e115be1caa0bccdf31abe0ff411f8d3316e2070c3ba4131902a0ee202cc05917ad01b658d813080b3016432088f7179e18f40bc8bcd00b2088c3208319089601b20bccbcd0812010c0d284d9044608140ba8129024e047c5ea887302f208340c3807905a60014475873b0aea025419c883481d703ac5e64321979a10e443e8a67059d01b65e68043081201b40d5843914ce2c8a18ccbcf1be90c3621f896485d711f41c5405980b218f45e7413384ae2a6a02ccbcf06322f345eb80590b363a3462b840f069604cc2c88bd482672f345eb8e8d07f618fc47b80430f6219bc6d585e904460c841d5874d11620a444a588eb161631f40ad8a7302662444186413387da0f8c09982ea86431ec45e682230c7e19bc2f48dab1d1a0fec47b8043170213646d880bd0c22380c03c891118fa0234309803c863328dc02c89890d1a1b1c5e68bd7008623dc746863f1036115c658831919ce103c65a85e90ebe247c6578223140e283c44f8c7d02521ed405e8bd512220c84186405980b218f45e7425f963225420fecbd70086102413a88591866338202ccbcf03fa29645e68bd708121904235884704be016412f8bcd146e164202ccb7506be01644188b8d11ee15ac1e68df48ad731f459d8a5917ae010c5b7812f05d609dc6868bb305aa0b7442d87bf0b990d7e147833903f614bc2ce835f0b5a112411e89350af5097e5eb81fd108e2f342358a59008610245ea856b0f6236ac448822306722dd415e827717fe016459d8c5711ee35ac63e8b1504be2a44539868101ba310c64348478c8218fc423823509a9211e5ea87b31bd507f65e7863d179e11ac0fe45e39be60ff4699857d1eb63d1c77c8bd71abe39fc66585e317061e243bf877b1a2208fc7908f2316e2070c3cd47b5846a1214580440f8a42211a0fec63f0c8223dc20781fd18fa0ce42cd8bcd17ae010c47b8409044629cc340815b091224bc3da8bcd044631f45eb80430a4210fc423896f14aa0adc277804505b6117a3dac9811bea154c26c897083fb2f3462b859111ee2984320840f0c7e2f5c5e68bd50f6a2f543d88873044623dc2988b75108e2b2c52a8b590eaa13bc47282a103f91ed6581891f179a2f5c1118b7514c2010c31f84ef0f6223dc5e68045106e10dc5f987b512c526065e68c7d0086088c0ad833914e61a04244892f0b36298447b84090896262c48c852d182a31bc09a89809317166c5e6822312e126066f3885a92e32f34022821d00f22d1a4b1c8af0755103e6d58bd514c2309c2074847887e150a1afc34506bd1646004884e839f16442bd41cd839e0734423495190961e4469844579036115a225cbcd0086234422482230896251e079885e890b190448c817484a7094c30787b111be37d45e7425397aa068c2ce87bf16ea2f5409386bd0c1e2134320823517ee074c2c9809510b600145e784fd19f218f436e8514849b332c126424f84a60b5205dc7bf14b223dc30788df039e1af43dd86410dca37ac277848517aa2f3c5588127034608d46138c57170a227c4be80ba839329b40e48e07177d))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2c54c88e105761d546c4815901ae27a40a6813b1bb502de0468235008e02dc63e85030a1a298406688f70a6104be3948a6b03a904364818c8b15e22c5c4ad88e10c4d037e1bf837b18de2efa066c5a9024e05f4712862d030a216c14384ab021a070205bc043011a08d402383f50b52049c04080a1123202dc00d8021050e09bc0e088f70dfa0b9c19440b790b634f2050c3f502fa216c35040718aea37da017c047066a023406f802f01220ecc1f18742805f2f3406f8047014229845ba808d010201c463e85030a1a00bc47b8530805f1b241fa83350b52049c344802f11a2199c05b818510b60a1c255810d198d02de021817d0472088c6b28b45052a029c1d580b7048e0a34066402f808616a409384b1133a0c4c42d8239046608f42d38223168a0354212875505a6094454f802f00960b9c2158116821b131c20c8a2c819b0b9c663407181be29845e680430f2e1e5402383f5011a0434296851b00e20cd414383af025e0f74663407190b604cc0ae815b11a2029c0668071177e384c05b4133979a2f3c3df808d008e010c5ba808110b6173447b8a3b079a09643cd8b16821b0fd419a85a9024e0434431885b050e09bc5e38cc707ba0bca086c20902f9037e5e68043008e0fd4046812701be31f40868a6111ee14c2086c10d00f2052411a817c821b23dc046804701be04cc28683350b52049c08681870306061442d83a9050e106409b410d811a049c06f85030a1a1a2463e810d14c22dd45e680430f2e1e540238335179e1efc27782230b2e22346b289b915a504de209839b095504ce093826f10b608d40be40df979a011c06f80850c85037e47b810d01422dd45e68047179e02342d480810f7e04dc48c852d0a3612540af8bcd008608a41fa827704de216c0ae815b10a221b404b822b010e09f414e8cfb1932037c173813282bf0f346854137979a011c1fa808d026e0234093826f10b608d40be413780860f341744133812a38c2086ca61021a31f409988f70a6104ce086850d0a0631f45308b75179a011c1fa8335011a16a409384b10d1204cc0488cc1010a1d0c07380e908322f8c08b81391d160dfa099c08d024e04342d4899d096231f40508a6116ea2f340408313047239d41118424821b0284040808d008e2f3c5308b75179a010c1fa87bf11ee28ec1e6825905d2374c58b8277045a25fc4ba87f7026502860468047179a0f3442c4047979e02342d4812701023a346fa881f14aa31e447b8a3b046a269c09b8bcf011a0204086808d179e3a346fa8c7914aa0cf4284827511ee136411a85a9024e15d40be804701410436397850904ea28ec47b8c791d1a2f34021822302b2043406d825914f60a0a09bc1370942136459e8c7d02be049c3df823502ea2c5463e8a6116ea0cf42b586c70b5221345f08a0b13b218b47128a2110c609740318e490a8a2fdc0df8af905ae15b467a827705850976530833d0b52049c18984b11c9215145fb8adf037e008c0fc87de82bf1cbc0af406390c629845ba885b190e398413786a100c6097401d889710be2b720afcbcd0086088c6f186a110b605f2050c7bf18aa2f842dc89e903f2057c0508e9105a51096563885b0c8a2a7a1c5c4331ce10cde00886b8862f0cf4702408d97aa02343d98a6d084a220a046ca610119026619a87bf0a12026449481350ce21182046c08d179e2f54165ca3b11ee1efc4398c550f2e11ca132ca0b144102365ea8bcf1b56298418b8bd5179e2f5c5e68223008a1efc2048043086e378c381870116ea229c62d808d066a0b2c4398845106e30843aa8b4510b6218c002828704ca26ec27e42cb894231f469e813510b60dac190408d96ea21cc5e680810f7e37d440f86c711ee28ec6d884a10596227c3a484c118fa023439c8d1a86432f3402184091176240c21c86fd09b2048c5e342838f7e14241908283067a2952190cbcd00860d24284833502b2042405b8282862f2f3c5ea8dab17aa2f3c5eb87bf16ee29843898c5b179a088c0228e8d10e602041fd8043192601e448883170c2231f404f8d3d0eaa216c68088a7184200143f8883904ca13f218bce8d066a29841118b7710e61e543cb8845106e266455a88f714820eac457889d04ca093c36984c110b6025417385f085f7010c1118337071611a40b9424f862e35920e6cf031e2a157207fc22300860cda06ccef91a2102065eb849906420364530808081b32f3c06c8bd501fe29dc0c740ff91ee0732040c0d9179e1efc0078641109a1ac411a8593030e049c0ba8cf30ef21a8c62b800912ae0bec19a863d16ea093c0408c830a8a0a3424a80ff122e0b3c0a0886081ff2f3c3208c570012255c47b87bf01b2003c5e78c570e922dd43588235109a1904093817501fe121467987790b2616a417d83350c7a2c2c63e8b150e2a216c0488081190602bc14684951052245c26f82ce849f0fd419a8c8705a6021c002827b049d151635d8c83051a245a26fca5d0c19126606c8bcf09320f3417d449994c2240c0e6cbcf01b21efc0078bd5109a315c0e6847396ea1efc35884df031e22bc4b68cfc813309d428483350d6221343df87150ae61a04435897b0b16151432f82d30bce162433886db01321d5420c841310d10c865e780d905f61efc007884d18aa1e540e68b7514c20c844648adc86432f3c06c87bf001e) (q (ReplayFast.packedGroup 6 0x11c045884d167629b40408c5f179e1ac400383170986014c59d8bd718be2d2c3df8003030e0104541886d0b9a132433580510c7603ea029c05305c6060c02a8a3b12b1014e3588bd718be1224029809501220b4c643800504de021c13d85e10d4a1b3c2f586fd05ce19ea003c6b1046a31dc58a8b3b17ae317c536889f16ea21343df856f0cf21c4c0e4859f11da119c36789d1143a062c302855f012a21bc0d18007104e076202ac6b1109a1efc45c88bf0bc2274433586ce80a30ccc5eb404791ee00b459d8a6d011a02043df8b750b520c5c044808d005a022c02380550f7e2dd402888c9039101465eb8c771c3a31f459d8b4b11921f8c02881831a7901461fc8bd70f7e29b45ba8317109a014400d83af04de321c18f8c210eaa01ba028cb750f7e216c16983890b9a21b4001866b112201c407d4047805a0234040809700a21efc5368b3b008d025e046808b005a07244648dee811723dc5e68055005a29b459d8e0716962dd404687bf11922b72044c0910766014a038c295012d0156016831d1bea2f3a029ce0f1b71011e6da8d93066a0fe44948bd703ca21640238671055e0ad423c895f05ce0a440e08cb90212210a028c6231bea2f3a023cbd708120812016cbd70cc600b2017ce11058e129a016cbcf011a16a409387bf008e0cd40178245005900be01780910766320c1468051109a31545f082350b72392406b81f9122e129c01d875502b231f4250402f811a020401780530042216a029c08d13b224646ab405187ea2f340218223017a01e2017c5a9179a088c017885b04de128463e8320805f2f3411184a1179a010c63e815a804316a400d8021050e0ebc08282e7038100b63df8bcf005e023442682350f2e1e5402383f5066a16a40938081005a02441d98c830e860a441738419082601440298c7d0a0614345ba80710d6208d4097818500aa303474581eb01660dac172407182fa14c447a85c70cd601c40854053810200b41d9808d008e0cd4641829101221d0c1738127046a0224040808d179e011c3ca8797005e00b41d9833519060a44048874305ce01440298b75016e16a409387bf046a104c20c828d07ea062402a808b0076050c56e8127034e06a463782cf03be0d646ed408b96ea01441d9809105ba0074358884d046a16a40938277021a25644b58aeb1d16238446382bb0eaa178416a8d8902b2080472489e902761bdc1bc408982fa246447b895880e321cc1e84055909a08d418f80df06b639243f988730a79014e09387bf109a08d400e8335076602443a182e719060a441fa827512f6014c13a8335076602443a18413083208d41fa85a9024e037c03d81df03f2068c5df809880a705f448c895912b62dd4481827b0c4e0bc2028caf715fa2562016c08d046a011c0168c7d0a0614340668a6111ee14c2016c0b7179e00bc35887970f2a011c04687bf14c201c4016805310b6051c13780510e29014e0168041007600bc6df80b70f7e02040468bcf008e1e543cb8b7514c201c448c86b1046a0fd419a85a9024e164c029803b008229845ba87bf005e023442682350f2e1e54023805515ba0e1c24483350b5202242b6885f10fe03c43834089870e0e0c19a85a9024e20741c281a901da077a02ac7bf179e00bc04687970f2a011c1e680a080a703cc173805300aa022c08282d3011229845ba87bf179e023411a87970f2a020413380c715b902260448335018e0a34223881c81132efc5b2837706f617ec3fa808913d101464cc8050818f0b9c2d481270352031c148839912b216e432b88f507a1031e0d486b10b52049c17083a310e6024c0638326820b2dd442683f5066a1efc0028e6104de025418f85eb0e461452079ccc70e860a341438495091a024c16982cf020a046c0dd86fa81e3021c39840a198b223dc51d84ef087a2b72016c7bf010202345e780470f2a1e5c01780b714c201c448c83f5005a061c0c1885b0d3a0a1c137890303821bf417381e712b900b605080b7005a1efc0468bcf008e1e543cb802f16ea2984038884d10c617340ae8a8310da129c33585c701e2011c1fa808d01e60ebc48c8a6116ea1efc5e7808d109a08d402385a9024e09dc1ae809704fa0a7416a80030bf618742b682cb03b503ce1e682e8814302dc01687bf010202345e780470f2a1e5c0178b7514c201c448c86b1109a0fd419a85cd02ba2a0c43684a70cd60c7c2e38277113e025c13e8ac7053a0b242f08ae515ce175c4d7838080e31ac411a83350b52049c189817d0142216c01d81471cc21c54049885f177d00b63df802f011a213411a80470b52049c03880f30b2604cc28d852d07ea0cd4016803b059a04dc4bd814d050e0b4c09f81e906b505362d483a3012624ea09bc3ad0ae6122409f81e9027605342938a2a826702343df802f046a09d402383f5066a1bf4099897b026d03ce19a85a910b605bc6528e610866024c07988a8826f057442a87350bce0df2099ccbf10c62cca05bc7bf179e00bc358808d109a08d402383f5066a16a40938081008602dc04883b3190602143a1829105ce106420981330a0604bc05980e503da04ec0a68b1a82671efc3ca8797109a04cc1d98933010a24a44bd8dd90e62266406b8535111104ce3588d3d14c20ecc4998085003a010c42687970f2a1efc0c480df04ee04344b0895915d6) (ReplayFast.packedGroup 6 0x386c021813d159602fc431875514760094426876d1842021c36f8c8701ca1cfc24e802117aa08d406b402597ae13ec22f82b71ba500863f88bee801f377c5258d5d0eba1f1c5e78bcd13d635cc3d18683197a002c3d7884d000e28644938005087e1efc2168b75207a3f5422084430a4229ec7ad84b718b611147a3833d135215f46f98637104a0fcc5eb8ef909f61f4c2bc87e700423e145d4800f000a001c3df8bcf179a11144d3818e801f2f547228235024e276461380311942003c02b88630c823c3417a8d6d1e0228ec7b38f7d17762c1c0128fe91fea20242728df518f2018c7168d0919061a5c2438ffd0d51009653d8b750f7e316c5b2849f15762af456182e112b220fc30c8cce8043001c5eb84fb000a1efc22289a9179e2f3442689a7067a29ec5ba8c5b0a42063c1d5847d11be2f5411c812713b200c4650802110c60b4c33485451c9207e452980d71091003e11a812717d239e468e4005800e0014425876716ea14840078025000a36ac5e7402597aa08d409385a9133a1db4705803101bd003e5c6800480130a2444d4005800a001c004852116ea1efc5eb8a6109f613ac15882b718b6003c012884d000e14845eb84fb09962f3c6fa8db0804b2f3411184091c36010c022813d0e0601e44a9812302ca361c4b2400f97aa08d409389170d760c4a004c0071432001447b8bcf17ae195459d8a3b004a00240b4800f000a001c0d0819f12c9003e2c88bcd029a09644ac8ac1001d00965e78005000e2f5c32a8a3b16761efc47b8a1917aa0ee443980bb119a11e44ac88b90405003e3df8e6d134e26a452d847f148e2dd41d586e5039215ac49188d905662b7444b888a8013001400386551476002411a84fb167623dc50c80bb034609644ac8591043a22e45e6821f044a001c00280bb14761efc0d183390fd615fc11a8009043a08b45238a5b16ea0094261800f13fa0afc02f85e1024e02a202fc76505021832007c2b30996270428b4005800e082c1078b7500be16a4002884b0ece01ec00287671096001c2e78b750f7e017c2d48bd70422083c10581ff020a14ec736833d00fe001c2e78bcf1cda26a400289a70f1615ac3df86c711aa05a45c78b8514b61d9c5ba805f0b52083c012800f081609fc51d81370686163c592812912fa1ab203fcbcd1bfa102432c870305723864306811d02bd01ee42b8e0b0a42049c14381df006217ec3b64005800e017c2d4820f041601ec03f820f041607fc0038bd709f601ec056813d179e017c5ba87bf0422001400385d30b9e39b44d389a902d22e3c5c281c9179d00165e6807d1596386c20480430eaa0d4c6f184370b86176c481845d007a1c7c06d8121000a287c51d8d7680ff382c32b407b97ae07fc003813d0ba62f3c3638b750f7e017c2d48211041e082c082887310ae2b6c0938287147603ec45981df103203b4169809b00f619644268be1020218cc12a862080bf2f5402f8dab179d017e5ea80070b9e017c2d58b3e80bf2f545e7800717ae13ec50c81ff020a1484108820b01062f5c003894d179e13ec0ff813d0ba60844107811f0246028c70d80430812059c41681f514760b3c22f8bdb00fe017a051cbcf17aa001c2e98bcd1bea2f82041c99d1476020c05f8043081200f46f1808501ca30bc09740838ba62f346fa8be080bf020c6434025804a017c051816e80bf001c012820f014601f409d402580be2dd4003802517aa1ec40518bd7081229844a6876f18b60c5c099835f12520bec6d58bce80bf028c5ea8d5916ea296c70687b1062e2f5c2048055139e0dd2012cbd500be083c00385cf077214840d381ff014600945eb853f01e5017e10780070b9e0ee429081a7128607fc051802506e22f5c079840904ea010c19d808300fe2934072805f190d028e00381c1046a13d42d481bb02fa001c0dd81c10ab208d41dc81c30342067c051417d95b625bc23b817d1126070c0d0845d17ad06ee00381c1046a083c0dd81c38a42049c08581c28393296c35e88f716760eac67c8b0d0ad609920e1c6690cc907065ea800709ea06ec4b7817d96ea1ec40dd8007179a298462d831717ae0ac415b88dd02f906ee0038bcd0b9e199c4d3818f179d069e1c584770e9505f633389a7031e2f3a0b7c025000e213c0d0884f033e03ca0afc1e903b905764c98b48829b08d407d80068277336c079c0f317ad04de4d48ccf0d7a1efc4d489a709de2354007878f104104ce2f7846a823713cc265410d850e125a085c42d0b520a1c25d88ce801b1144006410796fe232c1b281c2820b173c1dc40fb8c82135205dc0bb058103ce22e885881e3358466540df8bf627a2066c01117aa1a9c11a81a3088e25a46d382ce81333d6c04c4075812201d40eb40c7823e035425740b780860cdc02782ad12ad02ce69f8c9c8143105c1548c5881331e9c0458f66812f3d6c2be87e6811b0f4c376408b8fc222843ff40899c8a3c347ad84031a663c0473f8f150ffe3d9c3d340818a060c02038c449023501be111809e80ab088c10640539e1a13e2023c09107662b52020cb75062d00b60198409067209a40838e20800f02342d4802d179e11d4003808d046a0eec0938bfc805b001c04687bf0d4e14bc14781270b5229ec2558b75062e08d41518b7d19420c3c6924007805a279447b802d17ae2dd43df808d0b52))) (q (q (ReplayFast.packedGroup 6 0x32c2f641af847633aa031cbcf147601645ba8767067200d42cd8b1914c223dc29881af0b9e16dc2a684f11652131470b85830f6e08e411d823104ee088c10a86cb032e2cac03141af9632298447b8bcf14762dd419c80350c22302444f87930f1a2cf42778d0f036a17440d78c3b0e7a1edc457899703ba091c5eb41dd97121edc3b38bcf010e18bc1118d0105262f7c47587f106d106d63c6879309de01646878035044608520d7cbd5046a07b20cbc90b0962048c0a2417193e6270201aca6102e21e343c98b190ece068c5ea859b179e00d43378b810606194c5e58233113a2d542178dfe81c3120c71240358ada065c0d28b7502e21e4c3c684ef132e155419c8b190ece068c5ea859b179e23dc6878531137e2c6c0d78bcf02e21e4c3c684ef11ee26fc68785550672068c5ea81a50b3612fc54681dd121616c42f78291006a06d432985a518761a2c3e780ed18f6196c07081f119dd06be2628bc304ee088c1b98bdf010e340440a87f1158e06bc258419796ea1d9c58c8aa304ee2a7c0b887930f1a13bc2aa833903462f540d28bcf11ee14c44df81dd06e6000c0438d010f9e3974457865282e3298458c8171087e18420b8c1a503462f541338b810cee2f3c337826916321d9c2cd81710a5e0a3c33f8c31097e270c119820c82e32f5c02c876704d2099c0d18bd5179e19bc5c08223147623dc0d286771632166c0b8859b097e2a34105826d0b6105c6119817115c62b6456f89c30c7a0834379812904020a442548197044d05c60d58c1f034a166c48581450bde358c16b817105a220b43798b09025209c2113c9191611080658c87670b5e258459e82270c2a080423d87a884e32464280426d93221792133ca6116ea2c643b3805904462f5c30885550ada0ce40d681ab183e099c22e894d098a25bc0a28d6304ee13dc27688db04760e7a134cb19035a06ac60f8bd714c2385c133c8f10c21082e2178c1f034a166c48585ef05ae1dbc1688b0904161bca0d7c1a3034a2f3c094811f035e03d455985ec84cb35cc3844263a0221e6212fc8f7062108365e5820c84bb126c5e5865304190956804864e84a72f5436585a517be1dc438c42518ba2352a0e4c1c917ad03ae37380ea80c7018c56342478a9e181a122c87110f22f9211ec6c5101d08ce53187aa84573f54490410796fe232c0838be510e213f2046cd3f003e023210fc04307f6324c48886390e3d03be6a380ef0bfd087652186c50c7e0db2108cc35067d04b648c812c841f29ec6e3420d8b4a3662104c3fb0411082e0948919096108264f983f0840b06ac59441ff8afa2e2a045cba5011507e64618ba483eb2f2c3e041ed963223dc298812c83d318fc71f41bb975206ea0f1c64b0301077e29789ca807f00fc5eb41dd928626f20dbc803036d069e09881a683b3249c1ec403f807e142c52641d788120dd20e4c03f06361bf204dc9270135066e403819a833b33440ce4143993e050a0ddc9070375070e7ee814283833be43e941bb90062eec0dbc131035333440d3c2f7033b40240c7419b826240241e7818f8f3204aa0c0cf7907ed05f63238d0482df1e048034169883620120afc41b1fed0536583880482872c1c7fb413b9ece1fba09bcf671efd002e00587ae826340f4405412fa07a1e7a095d03d0f39002626d800880f714bc03d4121825e2f3a007c00f17a101960328512822716ac089407580ea2f5208ec4391799004e00a80128237301470540cd819a2f42082c67d17a104063db880081eb04c45ea40ed8d6e238a073c5ad17a1037e0ce819a81b706dc3ab40d7815218da05dc0a90ec102b6153828881531d743d140a3885a148408d409f81ce078a04ec52f0509026e1e38d44811b34fc72b81c5121e023202cc059000a112c464800517aa1ec44004083810a050463781431bc901fe223828a80d3133457084cf0969018e1e2811680bf2e5438f405980b21e5c002879512ce28d447b884513f1016647b806300b200145e786c713f620345eb8043160a2464002844b16762f542ce8127046a068c09686e301921a8202cc8f700b200143ca879712ce28d442289f880b31ec4031800500b21af442688df00d2088c307887511ee017a02cc0591d1a2f3a02fc68f04da27ec3778a0b0dd60d8c2f48b03161e027c510809d0eaa2de43f4405997ae010c002844b179e39a451b822300be060417c8de30c8201643c385c5041603d42c9885b18de0f0c19c892e80f72f541f486e3009e06a2031c0050896018c03d843f09e101ee0028bcf146e017c2e7825300b1018e002883a80bf2f3c36383be808b38b4010402f833e10cc66d402597ae0fd45bd40219be608fc3248e591cb606f4688882f1801003e2978d14800f24544b082910be90016003800514f6148421f8b750f7e2f3c007884b0ece00945eb84b716ca316c0108445047220fc4398877067a26a44d389cf08122f54093807d17820b5c4868abb02560114017876d17461764138404584c61992012c0070f7e2f345e7800f0a4200945ea89d917ae16a409382350d622dd4650818b14760114431814f09f62f5411a82b307ea1a7426e8e4901ad011647b8dd113fa1ba412f4025979e2f3400787c88043212c3df83671d021112007c00f044601145e78007000a10fc3df8b75088629ec25b8b6518b6111419e8bd70812) (ReplayFast.packedGroup 6 0x283c4db805e815b016401a80ac812f00240688059005a010c01a8a7b04462f3c2e880bd0696310412883fb11b6025c11d81a5035606b42a88171122208244f98411018e05ac4a340c797aa2f7c5c0815b02c2093c28785030eaa09dc4528a9f0e3e085c5fd8055102a20642458c9305ca205c6768383018d03462178034812f156c2ab8214806b23dc01a408397aa2e845ea8a370d221d0412982fc806b016401a85d100122f3c51d82fd0d96378411a808317aa1d3a041c059005a00d42e8800913262f3c1eb8bd70e7a28440218a0f140e166c1118d0f1bc2244403c89d5012e143c04140978086088c69e8a73007a05b40b2899c810700b40218059006a17445e7800914760bf436286c10b9e17a45c086cb1bc208d45ea859b044614c45858b950106227461d875f0e3d020e1278dc1168d01b64da81b2806b23dc02c802d04460c145ea8009179e2f5c337899316ee1d3c2cd8035006600441ca8351006614dc02182231476343c11e8de10c360cfc0b280830bbd00d60048059005a2f5c111830517aa1d3c2cd8fe9179e264c44a87b716ee39bc1328ddf1ae6072c1a787c704b6352477c87d300861a4c72189271e1a28ec6798d0f1976357c46d8de10ca22f7c488870100f208ec0d581ad03de1554716808d0e92329c4b28f0103f210448088f15006a03447ea8a8114c2265c0778f5b012e026444f8df302f22e241f08f5110063d8c087800916ee016401687b71326265c5308223179e343c5ef8de119e628ec3a7859b008627cc0368161049e1d5445286010fe2087a087cf850e7a2eec0ff8a0f19a21cdc31a878881a303fc0b940c58476010c11186811a7a29cc0ac818902da059408789530962044409c84d3080a134402a807880db05b40b5816512362c8a02aca3b0d662cda00dc04304463534460893d08de1a62004c8f700120ce402c802d04462f5c17c804316ea296c00d83390446173c2a7813518fa31da00dc01b0ada154c5948c25026a08ec2818301073e24bc041401b80b200b4111830517aa2f5c0048a5b16ea10245e7806d0d96006c0fb8e1b0caa0b6c102816d031637ac11c8db30e1a28ec31f847908da080a00dc059005a2f5c02a8b750012296c03680bd1f0a0ce4365857d1e8e3be438b8e6f04ca377c6b981cb0f8e088c182825b1a921f4c2bc8bd502023d6c3f389b3134e26a45cb86931c8616d47ea804305f2249c5e790111be60d5c69a88fd0e223c0448383e117760534062854b0afe15547168b29184a34cc11c823b19962e6c00d864d0aba0eb47a78f6317163f740af9009078240143c1877f0ef6344451d86231e1a2bec5ad40c58672088c09a8c7d18ed020e13b824e80db0ce411186510aaa01b409a401b98de2f8c281815a801323dc004801b0ac501b663e81ae80370164004859b067200b41118bcf17ae01542048b750a9e298409a8b1b18fa06bc29882071a1e065c316831316b22d740368129024e006c3998424801323dc02c802d015a00242908223060a2f543db859b06722f3c5eb84fb081225342078e1b159604f409a8d6302ca254c3aa823b0106146437586f1184102b62b68449088e2d3a004c059018a00445eb8009015a00cc05a861a818b404402c802d04460c145ea87b71cde09946ef8d7303961f1c12d8d490d260d3c721859b1fd20ce42be8f47124e2f3c78681c10af22f5c77c805505f23f5451d81011eb61f9c6f983571a6a23f417a8f01120e0f840628ef900b239bc01689271bbe35cc0e5833917ae01545308bd5020237cc1ab8d3511fa3c047ad8b751faa40443498e430afa3d1c11181ab0aaa38b409a8d3318fa39fc7a78f631aea334440381af017a05147c2854901a2178a062cb2904a21944612857b047208ec7c286cb1a1e38b42bf8bbb16b234cc5cd8cd111ca332c73f8d11100e0a642f180c513c106be19c8223026a140c02182f911b6378411d839f060209dc4978d6481eb28ec3598cfc811b2f5416e881501ea116c094871f0eaa2d140b68dc4806b3c3402c8e6f011900b647b8059036a068c636802d006a2f3c0e485d1035d075e66890090f321fb45c58ba91fba05a47f88570835f2cec51d8c0905fa29c40d741c980b206d40d18235165106d6016803517aa1d3a0d7ca6f0b49032e29981ae805b2c6401a8a5900b200b40d18c6d095900b601a8bcf17aa126c5368b970f6e06d401a8a6d0672161413981ed17ae075c3ec802d081209d40428019039228241aa8b1309fe141448183ad0762302447489190b32032a0dac7671632385c6f586c512021e4c30f8b0d036a279a0f6cbd50f6e00d4536849b06722f3c59d8bd703ae021c4f28a3b11ee1f3c3b381b105a21694329825d01be18fc58688b906c623ac3d2871c83bb21e451e86e080c72f540318898836b2a9c399406384462f7a01ac063132600d402c8d0f03ba06d42b18c70836b018c4c98d0f11ee06d20eec8f700c62ddc5e78bd50cde077453d842f087e083c5a1889d0ca507760ee8bd4836b016401a8c6d00c62ddc3b38b1914c2371c298821b181e08b462281b483bb018c5e7866f11ee28ec5bb89930b361d9c58c8a6103ba173c2e881b51b8e1f0411e85b10f1a271c11941dd80b2018c4c98d0f006a19420dac29111ee1f044c88b5480c700d402c80630892111c0a2856304460852065c33915a6)) (q (ReplayFast.packedGroup 6 0x12c6ef8a4b1fd2016473783470f8e096c6a481c10af238b45ea81010afa3d6c3f38ba91bbe292c1a387c704b635248088a611e8e3c3471b803511fa3ff47ff892b05ea3c042678a0d120e3c545dd8d3f19a23d3c4038f6302622e2c0b582f6814b2f5c02c80bd00122f5403381010afa3d6c53087b716ea3f5447b8f470096377c5258fe90036088c73780430e4e3be4716834104b635240e085790fce02941ff89551c362b2c05f84fb04ee2f3c11c83530eaa0af454c805515da0a72052cbd5020240446ef8a4b068e1f1c12d8d491be615f47ad8f0d17aa1a4c72189271c6e23f417a8f01120e3c541f080a51e9e3d8c6ba8cd1100e04c417b812b0f3240248058ffd1ffe24ac7f884cf1fba28340c0877b1a22332c6998d7306ad02966f98ddf1e1a249c72b8d331ae60d5a033c01b10b1012e025800917aa006c3db88f702da1d9c5ba84c504ee2a4a025c859003700245ea801b14da2e5c312401b80122f5402587b700ce0fac00d4067811a2f3a025cbd700122f543db804b1b4215f47ad8fd51e8e006c27490111fd2240c78680591cde1c9c03383eb0035019e7c2816d1bbe0d1c52587c704b635240e085790fce2ea477c8cbb00ce3ff47ff892b099e283417f890717763344403813105ee04ac3cc900b1fe23f745c58f631e9e34fc78a8f0111fa38b471b406780b239bc0048bd50f6e240c00d84e902da377c52583470f8e096c6a48a611e8e1c9c0e085791faa3fa471680348097012c5eb40639eb615f4031404b97aa1edc035801b09d2240c0048bd50f6e05b201acddf14960d0412d8d491e8e40445ea80c91eb60d1c2be87e71c6e2ea401a401b9fd2240c0048bd50f6e01644938e6f179e35cc384801b1f0a10740338f5b011a3d1c025857d14f6139c8088df307b21f1c1a7825b1a9207042bc81390fce377c1ab8d3511fa0bd44838bbb084e02945ea87b700d62f5a052cfd51c5a0442025c04b17ad023625b899301a1012e0048bd500b22f3c00d8903083a019c2be8f471eb628ec7c28d730e123fa43db82231cde010c3938c790096377c0e587c704b635240e085790fce02340258bd50f6e01aa046cfd516ea29845d4831718b6023427d8e1b09c60ac44cd813d026a0294365814519f20b6c0918bf112a618fc0758a6a814b010c1148bcf1226194411c80a5018902363848ddf03961f1c12d8d490afa3d1c7ad90111be60d5c716811080d714241118b7514c20bac18b8134809700245e7801b18f2010c5ea8903083a019c51d87b7044601e4035801b17aa002402c8bcf1206103428480ff00f231e402187b704462dd45308139062e316c15889290b66220416986fd02c6012c195832f02120514053406b8ece2dd45308b19111e2cfc09c82a1098a2a7c18b8c5b0a62269c27d82b100be059432986fd1156079c45684230482258431f8add121a0b6c06d81290ff225040a280f5018d019e10880c8803700245ea801b0f6e03f200dcbd717aa01646208187179e28ec1ef83e507f2352c3db822300860ad400d8a7b01560c2408e806700d61acc5ba8bb50e86316c394886307422c8424e849502f5006e5ea80591882061c7ad857d1e8e39bc6b9870902f2377c0e587c704b635247168e3711fa0bd448382b32022010c1a781c10af21f9c5e78a3b0472352c05e8fe91e1a00243db8e430446249c77c8f0100363f545ba8a61111e0f8462d89f71be602341ab8d331cfe3d3c7b18d7519a2066c7fe8fff1256304457089791bc505e60bc8bd6830f2f3c00487b717321a440648985043a1c6c53b8a790fb626ac1f741798566240c0048bd50f6e05b6530813882d704ac7ee87991fe2402a00dc01b03c9059604283b306f505862728c0681df03bc09c415b9ada07e2070cffd01c2351a0acc5750cc904e66e3879316ea371c3c68adc82232f543498e431c6e23f417a89071776334440381310ad20f3c699812b19961e64781862b1a52402a087c6530c2103be3e287c0812f11742748096816f28ec31f8258807f08d45eb840900f200fc0488041125100fe09385a9194a02dc604803f1b35010602080e3834a1edc32b40a7814e164c11d844f11d1034653b8a79187503265cc8082816f2464189403591fa200c17a8034815b171c6048919133a219a053c221156d025e0cf8c708107267c5b3407984ee09d43b38b75098901b64cf8a6d1791018e3f381ba80bf047c2678500806b04c448382f717760672019c12b05ed00b62a384a2801323dc5eb800900b2088c5e7802d046a232424886cb14760bf2016c03500122f3c04b802d0066017c2e78063008629ec1118a3b095a0bf403786b30d96029c35c4063801200d4111802d0022111c0a28bcf012e28ec17e86b3016d017e0168033006a017c05a885e80bf00d402c84470c3500b604b800917aa00b4021803514f6088c5e78a3b015a173c2e285bf0aae158417e889f0d661b2c02f81dd16762214041825f095a092463e8b151a7a28cc03180950c060a4470780e3076d017e02c802d001202b404b8bcf1476034417e82230d96378435985cf006a155c5c0804314f6017c0c3816d02ca102403c80c710b6143c14384af189e0af454f889d01dd017e51d82fd0d8a2e045ea804314f6056c0b0824f0a1e032444e8b0b049201b402f40ef8ebe1692063c6a11c95017e3aa873d1406) (ReplayFast.packedGroup 6 0x6641cb411f998a32a208ecbd1124e37cc5e68bcf13d635cc6ef8e6f1aba38b430440d38d0a034a08ccf5b0afa241a08bcdf3016e2f42088c927105504367ad83188213327407ccbbb01fa109c2a08fd50035012e7a88f5b0e22241c6b7877b0efa109c07c401b9fba057c02580410b6a04c47f4801a81f3060407c40ff88ae06e422640fd9776109c07ccd55009503ce5ba89310fc503be06781a881d702a472640e98d662f3a072cb750e5902be0578bce81b70a3c29784aa81a3249c06840d5846a3392069c6730e421aaa04fcbd1024e16a404f40979e9e02f45dd8f5b0afa025a05ac69b045a306405a8a2681a338b42d140cf9eb615f41b040c98d662f3a063c57f039d03162a08fd4817f1df472a40bd8afa2e7a05cc57d0fd902de04686ec816b08e450a40af8e463542055cbd5024e08d42ce8bf6814f0b346d782d2814b0aa402780c312ad027e1dd8bfc812f3d8c0eb408f828e1a72033cd5d179a2f3c6b98066811b35744208bcc810b3c346a48cbb05ea0bfc65481bd141902060e68f4e80fb2f3c16a8e470d0e1ad45d7853c80e70d24292406f9c8a010a030cfdf00c100d6804803480cf27ac1ea40619fd2201c7f8900b025e0bdc4a2812a80b33f7c0af404b82d2069a021cef907a901060a688070b6a3fa201fc1690f7100f64cf8a4e806f201c3c4401d9e8e07040394019934e1d1200bcfe90bfe06da004c009132600fa004c009003208d45308017003a02442d480e301a6223a014c38d1445007600b8019024e08d4297804d082a0a8c1698017003200fc187810c802f29845ba801900b2088c02082dd11ee00fc19e89a9134e01f404883b3002e2cec035801d00522f5c0218409159605943aa84c912fe1d8c22e84e9033e278a014c03f134e0cf402588f714c22dd400c8059015e16ac2e58e111872058405b8bce803b00a40048a61008200dc47b803f1352269c00b8b3b00d6377c52585b516ea383419e804b1f0a0b747868f471faa016400c8235044639bc8088c77068e2f5c77c8e1d00de204441984090eaa35240b284c9038232ec13b81b90af20bfc15e80631b86049c7088668802f010401b804b076600640488009007e269c19e808500b2088c11a803d003a005c0148a6116ea320c0718743051a2f5c021840900c2059413b82bd01021b2c0a28bcf19f20b6c64280eb00cd02062c380e50102170427085c901d2139408b88128103161c072814b02ee03a42ea841f0842177201bc085001200a45308b7500b2006411a8223017a2e746618a2707f2263c4478b65067a16ac04883b302ca0e8c1d2827701f20b9c1ed8b43122e00dc43e824b01ca093c32081670242075436c86d50fea0d6a020ca610032016411188f7007e26a44d38bd7008610240208b3b010213ec035813d0bb622ec1a684e90562393a040c041001229845ba8bd70812010c01f89a7067a012c47b80190446279463b8c7d1a7a29cc431885b04de1bf40f38119198e0b9c5e783c908f22d9431f8c3880d72c646dd404197ae10240218019046a049c2d4804109f61484350885b13ad010601480590446006411a800914c223dc5eb8127009600fc4d389a90f8201ac6a38ddf14960d1c3e38df3202201047c28fe90e4e3d1c7ea89271cde38b471b891d1a9235cc0e083570af224e417a806280d71a04712850f0a61010600c85a917ae102402188f714c2088c1e68040807f00245308223007e223a025c00914c22dd4111899f007e263a020c12717ae01045eb8b1900f214c401589d8808322ec287853113b2216c012cbc7004900ae0a882e8805307f41118009005229b40158993007e12da015c02914da088c015808507662f5c204827516ea24a40df8317007f343c4ea402b8032012c014807d1b6a2cec53688f704462f5c02180ff081209d437e81e70056343c5e7833d134e28ec61f84790c7e30e45f882db01e6279409a8ac3185100ae5eb80590052216400c807d0446275404b89e500d500a60258223001200a44c98d0f13aa02345e7402994c22f5c2048275003208d4014809100820592014cbd7003200bc03e80f310b2049c47b8235044600fc454802b005227540ba8919181201aa01fcbd701fe00642d488f7007e05ca039c2f50af2018a025c01900b208d41118a2717ae252442c403d830a027a00cc00917aa00645368b751c1900660048bd5032a006200dcff105ee402c0c74019803600245ea87b711ee012c5ba8a610202223c59f8c5b067a269c147803d17ae102400c80850766375439f808f179e384c135889b0a320b6c373806680332f5c2048043062a29845ba852f044600641b782d3162e0bbc287827700f2370200cca610446006408f84ab0226033c06a806f1c2d019e51d8add0b4a336201ec01b00122f54080828f14c21edc44789a7067a2dd462d8b3f11ee0c1c185898318ba0ebc4318bd7055603bc0ef8593007a08ec118850d0101012e0fe801b97aa006c0048b9714da189201ac14d0721006e0048bd5032a2f5c004806714c22f543db888f067a04045ba8c5b11ee012c00d82230086102401a85211c362b2c05f84fb11a61d8c34e8863125e1d5413b836b15322bcc5768073017202d436581f7179e2f0416d8123147612a456e829103d101ce38180e514ae01cc31380ae806b3be40048727014a3e140338fd51e8e)))) (q (q (q (ReplayFast.packedGroup 6 0xd245a88524803b015458c8ddf124e015c3248f010e2218ac08c8108802f00640d287b717aa16a45e88235024e074c02590110afa3d6c3d08df303b21f1c0058e6f1df20f9c0148d490fa63d1c2bc87e71c8a02343d68e4d1fd238b405b87cb1e021c4408c805b00321edc5ea8bd1046a069463a87c50b52049c0e9804b0f862f2c0288f85013e3c3473787a11be607640148d491c8a02343d68e4d1fd2404471680b70f963be478087d70f8e002c1f387d31e8e15e45fb801701c2026200bcbd71f0a0fd400c87b717aa15f47ad87a117a237cc0ec87c7001639bc77c83e7005235243e98f470af21f9c72281a5011a1eb47268fe901aa16a411a812703a6012c8088e2d016e1f2c388811907c23c043eb8a6117ee1f143e186a7003a3c3407b8e7f015a0c4c7a780990a5a146c06782251a8e005c1808cef06561f4200ec7b717aa1a9c00e8a251f09016e03180f91ffa3ffc64e8ae1099a39ac126405597a22f5411a85a9024e2fdc298815880a329845e88bd5046a16a40938bf70f822c644d3853113ba199471282870aea044c70b404b81262f4411a811b09ca009c4a7403b830635f409f401d8afa3d6c7a387d30af21f9c7868fe91e021c4400e8f1502323ff47ff892b01f2133c50680b28033298425b857d1aba1e845e88df303b21f1c0058e6f1df20f9c6b9808d179a2f3c4f587ad0d0635243e98f5b1fd23d1c2bc87e700763e1400c8ddf124e338c3888f010232012c2a0805100962f44290842d12862f5c13a8ef91cde35743d08df303b21f1c6b9808d179a2f3c4f587ad0d0635247a380191bbe249c6718711023215f47ad800b07ce1f4c2bc87e700763e145dd84271e023fa45ba888f18b60c5c2d9805b1e1a38b46a786091cfe32746aa8061021a34440e28a0d1cd625b40374051a02203f464e8e2d0c120514315404b9df239bc6ae87a117a237cc0ec87c71ae602345e68bcf13d61eb43418d491e8e00646ef892719c61c4408c803b0d663e142be8f5b00160f9c3e985790fce3fa47ea8b7516ca316c18b80551f0a3be47378d5d0f422f446f981d90f8e35cc0468bcd179e27ac3d686831a923d1c6ef892719c61c4408c8bbb1fd233442be8f5b00160f9c3e985790fce109c78080651d122f442908f851df239bc6ae87a11be607643e38d73011a2f345e789eb0f5a1a0c6a48f471bbe249c671871102322eec7f48cd10afa3d6c00583e70fa615e43f384271e021acc51d8e2d0c1219342ae8c9d1fba3fc401a8fff089a012c02840659e1a38b46a786091cfe32747ee80611fe2043401a80ff1a210156808806301f23ff47ff892b193a2b8433a85e101ea33e451d8b9314d61c3c5058a1b020d01460578bd4803301945e8803b00aa2f3c290842d12862f5c2848079179a2dd444787670032316c18b89a90ca6016c37f8c7911ee28ec48680ef0252218c24484a912820144443406591ee04e202dc42d0a420a3c744809d09661654238807680ab2f345ba8b19111e1d9c00c85f316862d9470b89a9115622b41218653179e1acc37f8a3b121a09e437c85e10ff9012e1478127008e044a01dcbd70afa3d6c6ae87a117a237cc0ec87c7001639bc77c83e71ae602345e68bcf13d61eb43418d490fa63d1c2bc87e71fd2016c6ef811d124e338c780864d0aba00ec2a080a30a124044716804b16ea2d9462d814b1e1a34440dc81c5163a08fc7228e430ff6015201dcef91cde35743d08bd11be607643e38d73011a2f345e789eb0f5a1a0c6a48f471bbe249c6718711023215f47ad800b07ce1f4c2bc87e7023a3c04326855d1e9e033c2138f63066a3fa45eb8fd516ea334462d8041027a3be47378d5d0f422f446f981d90f8e35cc0468bcd179e27ac3d686831a923d1c6ef892719c61c4408c811d1e0219342ae8f4f019e3fa47ea8cd1111e2dd42be8f5b00160f9c3e985790fce109c7b1833517ae0fd415985d309f625bc71a8d5307e22b144e08f0d13de106401d85d317ae0acc1fa833517a213ec71a83f10832354c78689c10a423be47378d5d0f4237cc0ec87c71ae602345e68bcf13d61eb43418d491e8e377c4938ce30e2204642be8f5b00160f9c3e985790fce0474780864d0aba3d3c06784271ec60ed41d9886313b22f54721869301a604d201dc03b00ca09dc5eb84fb0ba604746ef8bcd179e27ac6b98e6f17a235746888f211e4606e40e282df163a1fdc54d8e2d04ae08fc11685871c8501963bd81811fba01847f880351ffa3ffc495812f099e121c6848a0d190638b4721832280772f5c27d82e906f636fc01d8065178104f6808801b0262060417b877b02561e648048ffd1ffe24ac26784cd141a3444786828f0a5e04f20a5c33507ea0a3c29782a9082e375460187470d8504f615484171baa344a069c0d3194d016e5e78bd717a2016c051813c828b2f445eb86950b7634fc5ea8e430c9a1a4c08b8cca80b72f5c03c8bcd10ba0fd45ba888f01de17cc09e8bd707ea0acc27d863100b6122417189ef052d04f644789f5027103be5ba831717790346068887a813315f47ad87e7179a2f3c08e8f03039a02641f0880319e604c47a38f4f01dd04d65e88bd701463f547f48cd11bbe3d1c4938e6f1be63d6c6ae812f006a3fc47ee81810ef638b41c9412f9a8e17fc112813c824719cc50b411197a237cc08841218ce6) (ReplayFast.packedGroup 6 0x33e45b68a3b19e6286c5058ef9134e26a47a3804f00ee377c17c892700ba035c3ea8bd31c5a02b43498053104a0e9c737803b1b4a182408c88fb126e2eec7b184271716200c6aa80c5021a008c721804713b207ec093821910b60e6c06d402d805a004401e8bcc80cf043404c809f00e202f417b406380e2401404582f6805b35745e68bcf13d635cc02a87a10f8e000c00b856317a21a9c47f8e430a5e02c46f98a610afa3d6c2b280110d663e140058fe917ae33e463c8b6d147602bc6798a1b14163be44d389a91e8e013c3ea802d1bbe249c3de80eb0ed23f541e587d31b4a2ea44018bd31c5a064434980630d2e1c4473788fb126e046403380cf021a02fc668809902de026c045807105ed031604c809f00e20f3c05ec08b200a03140b7401197a2005c008852117ae10fc2a1401197ae005c00185d100222f4205cc29d053e2a6c14d8c3e816f0d142e880a1018604ca05acbcd19e62f3a059c07101160f3a008c345002232ca056ce2d17a621ec3ac8e6f1146377a027cbcf1ffa3ffc5bf88cb12562b841228cfc803b14bc20b82a9051e0ce42cd89ad1baa318c1d7885f1a26013c00e40a98be612f2051c7a103b22f4204fd00b04c50276804858c8137402413140999fbe3fc204bcfdd0f05024e78187d681174044696407ba02204c2038d011085101a62bc813a80cb360c3f3405f8fca1f9a02ec0a90d05016e02e87fe80a301747a84049967604b201fc07b17a100de02a8452805f173c028401d83be2f4200cc02f17ad00560cf812480271f14076400d802a0032001cbd3020235743d08d73179a2f3c4f580550f8e002c6f9875b0f5a1a0c5e98bd1000a39bc6a4808f000633cc7a385791eb615f43f386b316da269c7868ef9197606345eb8f8520223fa403b8ddf124e338c780871102322eec2138e2d1a9e182473f8c9d1aaa00dc086805b004e01a2001c01706962f345e985d10b362f4400287b717ae29845ba83f50126004c42e807916322d0426e8123177a021c1d9837506e617cc70b85550b06154c4758ac700060e14244890900be146c61283008027024c7a38bd317a2001473786931aba35cc5e68bcf13d638b40398ca9011604642be8f5b0f4201543e38df30eb61eb43418d490016023c00e87e70f6e295c5ba801720223c347f48bd7023a07347a780cf1ec6109c01f86b50182030c42f801310ca17bc0388a0d003228ec05740198ba215f48088f0d003206043bd80d8807f2f440028e6f0d2635746b98bcd179e27ac71680731952022c08c857d1eb61e8402a87c71be61d6c3d686831a92002c047801d0fce3d1c5eb8f0d023a07347a780cf084e3d8c00b82f91bbe0fd45ba834b0ba21edc7f48ac50b02012c3598a3b0ef602bc0c08d55003215b40d681ab13e605c462c8a6708320b3c2ff804920120194115803e8033355423580b51faa27848048fdd0031024e5e68cf3179d01a67ea806880e701546f9875b0f5a01cc5e8408b9e1a35743d08d73179a2f3c4f580550f8e37cc3ad87ad0d0639bc6a48d6d05ea022c7a381cd10460472047c3f30381020e6a48493038101de37f85e9005901ce49385a280df2dac5c38b6880d3022c04b404d824e14bc02640658b0a09d4217850909021982028c43f00a1018e0028bd080c313cc22e896e80a700145e840199fe200fa00bcbd30032112c00b40439e1a192437a8042804f38b45eb850916ea2f444938d5d179a00846888e451e423c8c0dc81c50f6e295c313802705a9012e7168d5d179a2f5472187b70d26295c0294023979a27ac6ae8022803300645e9402f856a2d4200cc019002e263425c8bcd179e151c3664019979a005c00c803c805b2c64087402b8d46164c0a4808e803727640a7802a80332f4c7378d5d1ae62f345e789eb00aa1e8403188331a9220445ea8f4717ae2f446f9808d0f5a006c00b8bd7003206946d0401b805a377c08e804b1e0638b41d387d71186119400d802f00c200a45a8401b817239145e8901117aa049c11a85a9179e2f3400b85470afa290c7378fd51b4229840d287c301c62fdc2e38095113e006a014c34917aa08d4014401b94c22f4449381271be62f345e789eb1ae63d1c00b8d5d133e020c3598ef917222e1c50287051416286c7a785f712fa02f411f86af07c21df43208d750d460a8c00d88c51e1a078a016cbd517a2049c11a85a9179a005c2a38bd7005a01e437f806900ca09840d287c319ca2fdc2e38c09123238942ba877680d32f545e881270b52368458c81a50f86038c70b8bf70a3a171c1ce8b670a623894089406597aa2f440938235066a0fd445e87730ea20e3c47b861710cd018e00b87b71b4100a6014807280c32f5411a89491ce627ca02dcffd1ffe24ac034405581362f42028c2ab0a3d012e4938e6f01a100ee77c87108053245c73940278ce600ea00bc01717a200145e94017802e2f4a011cef907a90076786815a802f2f345e78cf3002d00665ea85a917a208d409381d301262fdc2908c27023619942218bc1004e2f1c08a845d004631c426b82ec802f15f47ad8d5d0f422f446f981d90f8e002c7378ef907ce00643db80291a921f4c7a385790fce2f340d28bcf13d62f542d48235024e074c6b98e450f8a1f0c7f48bd714c2012c80880171faa16ec2e3801d17aa16a45e88235024e074c0498f85079a)) (q (ReplayFast.packedGroup 6 0x2f3c35984ad098631f429780ab127e0134073877706161d1a000c003000e23dc47783250c8201b45e880010b8a2f5411a86a317ae0be40d18003024e02ac252859302ea079c42d848f05490006003800300da2f545e88581060a0c9432088f7046a2f5c5e6899f007a14a40e88c771b960fb461c8c7d00021d4c1748d71028e0412009c30502aa055c1744007800e000c47b8e26800f2f34064801f000e0cf45b68bce800f377c3ae8e6f17a2249c6f983fd0806001c5ea823508aa1e844088ef9106635243e98bcd0026032400f800314da00fc7228f471f0a2f5c34a8927000635745e68bcf1ae627ac63c8649005a09d4482848906fa14bc09385a9051e320c23180a680272f5c0038bd117aa0be4007c23508aa0ce429780e7001e004c41e830f0bf1001e00f8f851cde1e846ef875d106635245e889271df23c3465d80071cde1e846ef875d1066352477c8f0d1976007c7c28bd1002e2eec0138df307f9009e4938e6f1c5a022200bcef9003e00a2003cdf307fa001c5dd8e2d0111001e7868e6f1aba1e846ef875d1066352465d857d1eb620443e98bd1124e000c6f983fd080624b402f8f850aee39145e68bcf1ae627ac67986491e8e24dc7b18b8b002e15040138169021a01ec02c800705ed00a67c28e6f1aba1e846ef875d106635247868cbb0afa3d6c40887d317a2249c0018a6d1be60ff4201892d00be15dc47b8b3b161639145eb8bcd179e35cc4f586b3098633cc3248b6d1e8e00945ae8b531ec62e2c0148023008a0432014c33917ae0d541ba8573010e08b454a86da804701647ea85b5008200da00fcbd517a208d4001801f082e16a4029401f9bbe1d745e88e2d1cde1e844198d49124e3be47868cbb1be60ff4044801f009e033a00fcbcf17a2007c7168e6f1df2249c3d08ddf0eba20cc6a48f0d197637cc1fe80890afa3d6c40887d31c8a239c08887cb125a017c2138023179a33cc7a38029179a27ac5ea8bd11c5a39bc77c89271aba377c6f98e451ae6010a014c77b0302013c7b1402380062f5c00b80190051007e0018bd517a208d42d085d10b020f8c0298e6f1aba1e846ef875d1066352477c8bd1124e2f345e789eb1ae6008c3e68cbd1c5a022400f804f019d007e5ea85d117a2160406180c1008e3f547168e6f1df2249c6ae87a11bbe1d744198d49179a0cd42d08bcf13d635cc01187cd197a02242be8f5b10221f4c786892d00be0f8451d8003167623dc2da81a307c601d41828bd705f20f341fa82351c8a05346798df3009e00847a38f630ef606040e1809b0166401404b8127121200ac00f8641064601444ac4053866a29641e684ad08aa31f40c94051917237a41d78e6a809f3c346ae8df3014639bc6ef83fd080624b47228bd5179a2f3c6b9811d13d6010c02840499402009479181c501e1007e1968331003e115c0f04047834610ec66b40179faa16d40a681c3002d00fe6918b1e806f026c04b8062806708d429183050d6a08b40578bf2805b3f547ad809305fe01a45d4802d1ec6280447d8ef8805b16d47ea8f5b026e2eec0a6807b05ee013409583bd0286026a012cf0d0101005e03d809b0065001e04d812a8007005c003843f000613c2009c52b0025008e1e980550806015c73780051be1004e11b859880233be402d4007979a2f3c00b80070ac62f440018bd500221a9c6798f471eb635743d089eb1ae601543e3800b144637cc0468bd3006e023c2be8da50d6600142e88b6d134e3be447b841d1f0a3c347378e451fd201dc6ef892700ae192401d892d126e04640678f63084e2e2c7168d550042201c0334011802e001c5e685d10079001e5e98bcf00062f545e88127002e16745eb8007000a068c11a80ab019a28ec47b833900220be41098c2501860f8c34f890915160c4c063804902fe146c3208d81145900460018bd5002e2f445e98007000a068c5e68bcf019a33cc2358fd51e8e3d6c6ae87a113d635cc02a87c70016288c6f9808d006e023c2be8da5046a28a404a80131e1a39bc3598e451fd23e145b68ba91df2269c65d80771bbe249c02b86491c5a0224021892d126e2eec08680bf19a2008a003c99f179e28dc5e98bcd0d66000c00b8bd7000e2f5c001801700220aa45ea8bd1046a01fc29781270b3a009401f4011979e2f3435988f7147d001e0f9899f179e28dc35988f7140a282c50d8a61113e00f45ba8bd117aa068c11a8a29012a001c3df8ab1002201bc288897d045d001e5ea8bd1046a068c5148095024e16740ed80ab179e28dc35988f70426278c63483ed018608b4015885f0c82012400386af12b20b1436e88b7189a14e403e401190ee10c2001c0111f0a00b45e68bcf17a22f4c3498d5d0f4227ac6b980550f8e38b448e80731b2a000c5eb80170b9e02d47a380531cde32a401d811917763fa40238fd519a215f47ad8493074e369421387b70a4237cc3598a6116ea295c02780170006173c5eb843f0ca9013e7868cf9147602bc50d8a0b1df2013c4968803124e01c46ef8609126e3d8c5c58921200a095404e82f70bfa04340258d111afe2762038c85d0ece02a2023c94d0ede04ca016c10117a5000e0088003007a2f32011c8070189000e5e880170b3600b400180cb051e2f5c6f9808d0a5e0ce42be8f5b00222f345e786b31f0a35743d089eb1ae601543e3800b1fd2) (ReplayFast.packedGroup 5 0x1c4b980491a22043405f80970386401412a809d079e05f47218235060a03ec1168a6b08da1b745f9402797a200045eb84fb0b9e1b42011c0010046139c5e98bd1000a2f5400085cf17ae008c18282350346138c6d389d908ba0504449402380022f442e78bd709f61b4200ecbcd003a2d7447c8b30803f0bd408f8084803b000400181b1187100060008bd2801f1004606400b9eb615f4005869500c90006000800f000620ea00cce451bbe249c324401180aa249c201400f800200145e8400b9e1a017c77c892c800f2f5c00c8bcc8003000408080030002039400385d10016158c007800100061d3c5eb85090b0a09d419c8bcf18f212043de400f979e007c5e8400b803a2f3c5e680070ba239bc4f58d731aba1e8402a87c7000600040c680111bbe01746a4874f1e8e37cc5e8892719c600ec08c857d1eb6002c1f983a71b4a3e145dd84270b7e1a4c77c8e2d0c1223ec49b8f631716008c086823f001e390a00ecbcf179a001c2e88e6f13d635cc6ae87a100aa1f1c0018001031a00446ef805d1a921d3c7a38df317a2249c671803b023215f47ad800b07e60e9c6d28f851776109c5ba87b703ba2f5c7868b3b11ee28ec63b8c7d162a3be406e8e2d14ae24b430489371ec62e2c011810d1a2200665068c01030619cc646401197ea269c00c4007979e001c0088bd70a12161413a8339179a1acc0008003016e10bc24088f70e9e28ec4fe880d0f79006652c849b03e9004600080030e9e3d1c2be8f5b179a2f3c4f589e51bbe35cc6ae8e6f14b237cc5e8892719c61e8402a87c700ba35240058ef907ce0e9c6d28fd517ae0ce435984c31c5a182404988fb002204641f08937019e3d8c17c84ad18fa001c349800f068a166c721823f0ef60604011810d1f0a0aa405080a5003a32cc6ea8cad0e8e17bc0e34007979e2f440038019003f28ec47b800316760ce400081dd179a1acc5eb874f0a321edc63c837506aa2db463b8a1b010e218c5a98c7d01ba323200ccbcd000600045e889271faa001c7c28bcf147623dc786857d1eb635743d08d7313d601543e3800b03ba1a4c737874f13ca14643db8b751e8e37cc6ef8ef9143625b406b8ce300ba0f9c3ee892d1c5a365401d8da51a9e182408c8ba900922eec7b18b8b004604340258d11038a30043398032800f2f345e786b3000228ec0578bd7003e0064003401f800629b42568c7d00021edc51d88f7167607745e686b316ea227c5fa8b1513de28cc52b801f117202e406f875f1bd5007e5e682d50bc2048200bc003179a1edc5ba8d9113cd001e2e88349026500065e8800314b2001c0368bd700022f540d18235179a))) (q (q (ReplayFast.packedGroup 4 0xbd408c83e11df2004c0008bd709f62f540018a5b17a62dd45e88005179e2f5c00082b3147623dc0018b3b046a03ec71a8959129e2b0c70840139f0a28bc5b68bbb134e01ac6ef801900420036012877b017e08d4000800700063f542da81c3006a148401880970c5a1972005c00717a62f3c5bb8003179a264c0ae87e311f223cc61c400780022f442e78007086a2f5c00581ad03560182005c001000e173c235400797a2001c5eb80010b9e06b40d5830c800f001c0058bcd179e1acc51d80af17a61d9c42e8b19002d002e5e88bd3000a001c5e780010b9e2f5c5ea823513c6054c006800b08ba0b6422c812917ae00041558a3b05661d9c0018bcd0dfe06c400e801280172f4c5e8800517aa2dd40018a5b179e002c00340138ca62432005cbcd0d661d9c42e80010b9e000c58c85f300722a7c13b8ad100261784406840711ae18a2003c59b00022f5c017800117ae001c00582b7056217bc081400b80022f442e78ca3000f2f4c01380031676008c5ba8fd5000616d45eb800105663e145e98bd1000a39bc6ae87a11c5a0d046ef875d123a352424981c1179a2f3c4f58d730176249c65e887b1e1a35b40058ba9120614645088f4705ea04645dd814d1df224b450d85cf01d228ec05787b714ae15f434984fb1eb6077406e8df31a9e) (ReplayFast.packedGroup 3 0x2c7a38ef9000a2f34000801117a61acc5ea8bd709c213a42618079003500167168e451aba37cc05188e717a62f440028e6f022e1f2c6b98bd717aa1e841a0891d002604645dd8fd51eb615f46a484930fa636945d489271bbe0064021800c8027352400f401180222f545e8823500022f5c4eb810b002a23c4093885b034219a2008cbcd17a22f5400880c9046a1154000850717ae0aac0038bd309f6000c5e784c30e8e0b4c079809101c500460058f471eb615f45e98bd1000a39bc6ae87a11c5a0d046f980a3123a020c6d28f0d11ee000c59d8d49124e296c7ea8e4517aa2f345e78d73011a27ac3598a3b0022)) (q (ReplayFast.packedGroup 2 0x29b40038003000a2e5c3128bd2800b000400885c10b9200145e88bd5046a00045eb894d13ae16a4093810b10b602445fb89e9122e07ac0078db6800b2f3c0008bd1000a2f340088bd30ba62f54064823508aa141c5eb82ab000e13ec00188f71bf20b4c079809101c500165e78bcd13d6000400885d31f0a) (ReplayFast.packedGroup 1 0x2f4c000800917a10006001800117a601b4002400197ae00040178bd3000e2f540028100800f00040018005064a190461340058006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808200800900000004000000000000000008000a000000810240040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808200800900000004000000000000000008000a000000810240040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808200800900000004000000000000000008000a000000810240040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 45, 52, 59, 85, 87, 103, 174, 204, 207, 219, 229, 235, 243, 250] 0x40808200800900000004000000000000000008000a000000810240040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j11.mp hpred)
