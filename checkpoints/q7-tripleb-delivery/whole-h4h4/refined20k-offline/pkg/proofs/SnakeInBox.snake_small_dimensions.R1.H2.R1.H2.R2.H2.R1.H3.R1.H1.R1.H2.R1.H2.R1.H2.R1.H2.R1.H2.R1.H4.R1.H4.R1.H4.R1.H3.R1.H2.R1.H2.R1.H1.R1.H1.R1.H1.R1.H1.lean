import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16e2bc548a7)) (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x12e25449883) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac658ab)) (.fork (leaf 0x106a0b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee19c31847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2844e81d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da2f4568a5)) (.fork (leaf 0xe615c29843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d439835) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b432863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b61742d81b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14622c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d62bc558a3)) (.fork (leaf 0xe214426811) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f897) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1d42a845) (leaf 0x120890))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc33857) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee2dc53897)) (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a2444688b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da394568a5)) (leaf 0x10e1a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15e2b45588b)) (.fork (leaf 0x1a21842884f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xea1cc29833) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842e859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1aa25449815) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822c457891)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635c69853)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xba1642a815) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023045e8b1)) (.fork (leaf 0xea1a432845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b616c2581b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15226444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844f899) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe616c2a853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x79072)) (.fork (leaf 0x13225c4a889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1021fc3783f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee19c2b847)) (.fork (leaf 0x1be27c4b81f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1de3b4758e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d636c6588b)) (.fork (leaf 0xde1a433863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2744d895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722a453889)) (.fork (leaf 0xc214427849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae17c2b817) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021e434839) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1642a853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d6394718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca19431825) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1b616c2984b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x18628c41803) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43584d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f89d) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d62bc5582b)) (.fork (leaf 0xe615c2a853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1762d459893)) (.fork (leaf 0xf21642b849) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021f43d83d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda19426845)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de2c45782f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1dc39857) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10f1c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba1542681d) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2744680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1de3ac578ab)) (leaf 0x388590aa14c29051822))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 87 [88, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d62b4558a3)) (.fork (leaf 0xc214426849) (leaf 0x11b806))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642b855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xea1642a815) (leaf 0xc758730c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ea1d432835) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19631461883)) (.fork (leaf 0xea1b432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0d40e815)) (.fork (leaf 0x17627c4d893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16e2cc53837)) (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13623445883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14227c4e89b)) (leaf 0x14227448821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2c45682d)) (.fork (leaf 0xb615c29843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1101df)) (.fork (leaf 0xf21d439865) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b617c2e85b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x2022043f861) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61b43582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae1642b853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac658ab)) (.fork (leaf 0xee19c2b837) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd219c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0d416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16e2bc53827)) (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c428831) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822e45a839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae15c29847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021e43a859) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2744a88d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da2b45288d)) (.fork (leaf 0xe616c29843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea1cc32835) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1d432863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x13e2744d88b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d452895)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0xba13425845) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 83 [87, 91, 19] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d62ec578ab)) (.fork (leaf 0xb615c2a853) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f45689d)) (.fork (leaf 0x1c619c32863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21642b819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x104a07) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20230440841)) (.fork (leaf 0x1be2fc5089f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de2fc588af)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea39452865)) (.fork (leaf 0xf21dc2b837) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d81b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21742681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1622bc568ab)) (leaf 0x16629451883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 87 [88, 95, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15e2b45582b)) (.fork (leaf 0x1a21c42884f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842e821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e22c457891)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xb215422815) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da39471865)) (.fork (leaf 0xea1942a835) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x202304588a1)) (.fork (leaf 0xd219422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1722dc53897)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1922a444809) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1c22844f891) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2c45688d)) (.fork (leaf 0xe615429843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642a849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2022043f87d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xb215c29847) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1101d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3cc6a8d3)) (leaf 0x16a2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15e2b4558a3)) (.fork (leaf 0x1a214427849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2744a893) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x123896))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2744681d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d432835) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x118a2f)) (.fork (leaf 0xda1a432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x19222424809)) (.fork (leaf 0x1762744d893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea2d452835)) (.fork (leaf 0x1b616c2981b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15224444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee35c63897)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e821) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1a615c2a853) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619431843) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x6704e)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b819) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778ed)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe15c27847)) (.fork (leaf 0x13e25c4781f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de2bc5588f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121812))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc33857) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742681d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2a4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 87 [85, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d62b45588b)) (.fork (leaf 0x1a214426849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39863) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619c32863) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x5)) (.fork (leaf 0x16e2644b893) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1622b448831)) (.fork (leaf 0xf21642b855) (leaf 0x124898))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1aa1642a815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc39857) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1d432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xfa1742d84d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19623445883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1be36c4f89b)) (leaf 0x1c22844e821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622b44682d)) (.fork (leaf 0xb615c29813) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d439865) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61742d84b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2022043c861) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1ae17c2c857) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0xde19c31847) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc728e3)) (leaf 0x15e2a4538a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16e2bc538a3)) (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c437831) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f22e45b839)) (.fork (leaf 0xbe16c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16625c49883) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822c4578ad)) (.fork (leaf 0xae14c23817) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e43a869) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635469893)) (.fork (leaf 0xce18c23827) (leaf 0x131832))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2844e81d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2b45282d)) (.fork (leaf 0xe615c29813) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc32855) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xea19431845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea2d459835)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd219c32863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762bc5588b)) (.fork (leaf 0x1a214426811) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1822f45a89d)) (.fork (leaf 0xce19431823) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642b849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac5686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21a433849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1be2844f88f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa15422815) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da39452865)) (.fork (leaf 0xf21dc33837) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4d81b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21742a84d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2444688b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2dc578a7)) (leaf 0x14e29451883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d62bc568ab)) (.fork (leaf 0xe214427811) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439853) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f4768bd)) (.fork (leaf 0x16a2744c895) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822c457831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a433865) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa1742c855) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d432835) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca1d434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xda1341680d)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1722dc59897)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19226444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43284d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844f891) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da2c4568a5)) (.fork (leaf 0xb615429813) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x1422644b889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21842c855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61b435863) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613425843) (leaf 0xa213c2684b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0xbe1642b853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1dc33857) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d636c6584b)) (.fork (leaf 0xee1bc34867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf616c1d81b)) (.fork (leaf 0x13a26c4681d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x10315d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1bc3582f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2d4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe214427849) (leaf 0x11a804))) (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61d439853) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822c4578a9)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123816))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e42c839) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da2b44682d)) (.fork (leaf 0x1aa1742a853) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d432855) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xea1b434865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d81b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13224444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d62ec558a3)) (.fork (leaf 0xae15429813) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x6604c)) (.fork (leaf 0x16e27c4b817) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642b849) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b88f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1dc39837) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e2444788b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1722dc5a8b3)) (leaf 0x16a2a4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d62ec568ab)) (.fork (leaf 0xe214426849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61cc31853) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023c460881)) (.fork (leaf 0x1aa2744a815) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1622b454831)) (.fork (leaf 0xb215c2a849) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c69853)) (.fork (leaf 0x1d21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1622bc558a7)) (.fork (leaf 0x1aa1d42c855) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21dc39867) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca1d436865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xba16c2a81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15623445883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ba36c4e89b)) (leaf 0x1822844e821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da2c45688d)) (.fork (leaf 0xe616c2b853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1181df)) (.fork (leaf 0xf21d439835) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1c61cc33863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b61742d853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2022043f841) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0xee1bc33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x17a2844e88d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b452825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622a453889)) (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1722d454839)) (.fork (leaf 0xbe15c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2644a893) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae15c29817) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e43a839) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2744a81d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2b44682d)) (.fork (leaf 0xe616c29813) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19431845) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12222408809)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b617c2d81b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e638c59873)) (.fork (leaf 0x18624c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4e891) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d62bc5588b)) (.fork (leaf 0xae15429843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021f43d86d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21e434867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba15426845)) (.fork (leaf 0x1be2844f81f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de2c45788f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39867) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1da3ac568ab)) (leaf 0x16629c51883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 87 [88, 71, 119] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a214427811) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1622bc48831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1cc1a833)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1aa1642a845) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea39471865)) (.fork (leaf 0x1ea1d432855) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1a432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d81b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21742d84d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x11e23445883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43284d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1422744c821) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da2f4588ad)) (.fork (leaf 0xe615429813) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x10d1df)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21e42c855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x2022043f879) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xb215c29817) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2b84f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224447889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762bc568ab)) (.fork (leaf 0xc214427811) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61d439863) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1762cc5583b)) (.fork (leaf 0x1be17c2781f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x1ba2744681d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429815) (leaf 0x11f80e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d42a835) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19224444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844f899) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2b45582d)) (.fork (leaf 0xb615429843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619431823) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6a054)) (.fork (leaf 0x117197) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21e42c857) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de2fc578a7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x121892))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d239454869)) (.fork (leaf 0xee1cc33837) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17a2744d895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742681d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc5b8b3)) (leaf 0x16a2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 87 [83, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1762bc558a3)) (.fork (leaf 0xc214426811) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc29833) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c32863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a819) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4d897) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1622bc5388f)) (.fork (leaf 0x1aa1742a815) (leaf 0x120810))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc39837) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17a2d4568a5)) (leaf 0x340380600a113c26048020))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da2c45682d)) (.fork (leaf 0x1a616c2b853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1d439855) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2d459835)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x12622c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d61bc3584b) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c2c857)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c31827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1ba2f45089d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c437869) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x16e2a4538a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ba4597427587ea2cb20a0cd731b11020e0a08b2481030204041827884e726cc597424795f6091a138c707045d09b6593886710da2142135cf7f02763e020bcc941128a0692059c0b302f22c92134cead1d85099e78d81371e39098e7d08262827b2c941a0813c84cb24743a3881b0496244a0a7c14f1f55098e0a78fa884c31424596425f86162e54183425d89fa2cb212dc7430e0909663aa8a0e84af220c43e42559106221c59e42519ea2166c7a9414f9f4a053c7d3424984922c92125c8bd11760472124c7b717b21ee2123caff1679091645c88b70239090e4098a9684672ca44788bef11d108c643a8be510ed08be4cc88b90e9e1c12114c58b17621632112c99702390886596821f175e0fd210fc3f91659087645a8b308433053c346421786820c4210ac3af0752046a109c5650ada01ec2cb812284232ca458088e6841f2cc4456820d95ce2b32105c1310fde20643f44201944e28b459e41ff93a6275c09341f9828e052409140fb965e26ac07d89ae83ef0ffc202812283eb3f1c7eb41a3834638820f9c1a31c3d07c60d18e1c83df068c70d415782ae34da0f6c1571a6907ae0ab8d3283cf055c69841e582ae34ba0b7c16f1a51078e0b78d2683c305bc69241df82de348a0eec16f1a4105d60ba8d0a83b705d468441cf82ea341a0e6c1751a09071e0ba8d028387002c67d41bd826632920dcc133194506de0998ca0836b04cc64f41b382d6320a0b8c17118e506c60b88c7082e705cc632417d82e6318a0b1cc5502fa058c62341af82fa310a0d6c761122506ae21e811a83532cb42f581a787220fc20d2c13d1649068e70a80011c2d00c65928b2d009e0fe4018813c80572c9409c802b027d06865278a51023906765938855179e214a0cdcc7b18fa065e38d8b2e82f31cac594417599fe04c4680416f9a3a347c0b6c805165105a66868b7d1a1d057669c8d3b02b7073440a8b2682af34ac09a8d2c824b33ac6748b75197d0466669811919a9002e0058ce519a633540aa800b02ee04cc6728125192a329465b800b026605ac672812519ce332c6668cbf1966328c0cb8c9282ab32a45b88caa824b33546698c8b16ca3232005c19b024a04cc6538177193205d4644817118f2056c0ab815d02d205b40aa800b1faa3f4c604400b8016305a0aac155184905b60b68c2e82d305a461e415d82ba31320abc15718b9056e0b78c6a824b04cc0bb816b02e205cc65d8cbd195232ac6528c95192e322c6468c8518e63194092816302b631146238c41186a030c619412598aa313c628812502f1066e099817702d6333c6688cbf032632dc6528c97032f320c63d8b5d18f9064e65f8ca916da32aa0bec17d186204a4619417d82b630d20bcc7a9164904ce64d8133193905de0b58175190d05ae0bb817902d6058c0ad8c5718b231446228c47188230d40608c3282f305cc633417782e231d20bac17502e605bc634417582e231da0b9cc5f000631820b8cc6d025631ba0b7c15702d6316a0abc15d02ae312a0aec16902ba30ea0b4c16d02d230b20b6c16d02de3f4c7e88c0682df002c60a416d82aa308a0b5c15702c631220abc15d02ae30e20aec16902ba30aa0b4c16902d63f447e78c0482d7002c609416982aa30820b1c15702b630da0abc15d02ae30a20aec15d02c63f3c7e68c0282c7002c608415d82aa307a0adc157184e056c0ae8fcb1f922ffa0aec00b1819056e0aa8c1a82af055c0ad8fcd1f9630020adc00b181d055e60e815596423062005cb1d181500260048bcd001505460048bcb0015053e0048bc9001504ee0048bc7001504de0048bc10015001e0048ba5001500160028b4d000d04d60028b4b000d04ce0028b49000d000e0028b47000d00060008b45000504c60008b43000504ae0008b41000504a60008b3f0005049e5918b1f1671048e5908b1d166d047658f8b231669046e58e8b211665044e589800a821b2c44005410b9616002a084caaf0015040e556800a820328fc00540fb92da001a07cc95b000503de4a8800a81cb1f9c00140dd8e76001a068c735000d033e3988006819b1bf400340cb8df6001a064c6f9000d031e37b8006818b1bd400340c38db2000a060c6d7000502fe00386d3000902f600386d1000902ee00386cf000902e600186c9000102de00186c7000102d600186c5000102c600186c3000102be00186c1000102ae00186bf000102a63578008814b1a1400440a18d06002204ec5ff0011026e28b800881330e9400240978746001204ac3a1000902461ce8004811f0e6c002408b86ce0002043c3650001020e1a8800881030d3c004407f8372001203ec1b5000901ee0d9800480f306c40024077835a001203ac1ab000901ce0d4800480e3069c002406f82f20002036c175000101ae0b9800080d305bc0004067819a0012032c0c90009018e063800480c30314002405f8182001202ec0bf0009014e05e8004809b01fc000404b80f20002024c077000100d60398004806301c4002402f80d60012016c067000900ae0318004805300bc0004027805a0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2e06c800b1ad505c60d78d5081b30d3c0ed81ed03c603640b88d18869f06bc6aa4327835e354a0decfb10379053e7d1814e84ef3e4413b42f39f1a0d3a135cf6904d50bae7b3826a83e73d940f942df9ec607ca0f8cf0d03e107be78581ee84cf3c2413382df1e29099e1338f2083d738c40f541e79c5e079a0f0ce2d03c1077e71481de834737dc0d141cd9bea07320dacdf3036906c66f781b085c736b4170cd9705bb361c16dcd7103cb35740eec15d1a95071e677819a82bb0b640ae81e503ba344467681c682bb057469e42d999ae0b166568cc082fb31040be41f5987e05f20dec1f5037a0b6c7de41bd837a3f120fac1f5058a0b6c7dd42c5837a3f0a135c26b1efa0b747b9426b84d63e1a0f9c1f31ef60b747b841f384d63e120f8c1f105be3c620f8c2671e4907be0f782df1e2d07be1338f2283d707ac0f782d91c7d07be1718e4c83d70b8472d41e783ce07ac16c8e3c83d70b8c72541e785c239620f0c1e103ce0b6471d41e785c639220f0c2e11cad077e0ef81e105b238e20f0c2e31c8d077e1708e548347068c0ef83271c09077e1758e12839b07cc0e683271c0507361758e10836b07c40da83271c0106d61758e0e836307bc0d883271bfd06c61758e0c835f06bc0f580d91a2a07820d7c15d1a81066e0cd81e703be0734689419b82ba34fa0bec1b5058a066c0d8817d035e0bca0c9c65903250f0e18c818f05010c8e76d8edd056a0c8a1dec12b0e121c12042c12b011a021215ec12b05790afe09482be87672aac147858e86d300041b8852106d105ee09881d1033e05ea144c74d0511096e095825a845f04ac11743a78f2e2f4c3ce43a594162f7450841bb86122e2c186418b826a16640cc8223031606ea1d1c857164d0e86000895c82a30544355439f93622cba1cec9ad165d0e6e0008368873326bc5974397826205ea09bc1370a350e5609a880a870704ac042438187aa2caa1bdc12900650de61e98b2a86eb00141d34373826a06ea102c205164d07ee0fd8b268407080c593435d82621fa2003c00706b90dbe1f98b2c86db0f74595436b87b62caa1b3c3d716550d964298b2686c7054458a436187f62cb21afc3f116590d6e5688b3086b32b2c598435795a62cc21a6cacf1661073e5668b30827304e459241b782561c120b9c7b71649002600486b2808b011459540d9839e0364679812519d233ac67a87cd164a335466c8cc302e632a40788caa82ab32a43b28caa81b30d340db8cd519a605540db8cd3069a03640b98cc5195a06d4162819b036205f417981af187e2d446204155997e330c0aa817281b332a406c8caa83fb07f459340ed877a0f0c08d40e981da03a408d43559ada22246b743538a56046a1a8c0090d321aca09fc13f16490bce1798c52836f06dc66e427784ee3e6a1a7c2771f310d360db8cde8337066c63f42c5858a323a1a5cb2b008200d41eb434995362a8412343479eea17ec7bb433f84fe2dfc141433d8bee179c59d433b879e07dc1e5818d0ac601fc14043399d12101c74543379b7e23ec6e043319db6276476e408f96560f5404783d68657225c1208127000a048a193cdfb02ea37e2191c9e716790c7e5988a7f15990c5e1ec8b2a86170e442c7430596560bfe1ee8b4f07b10ab649c8b2883872cb41d58503055d06e64ea89d1167906ce1bb85970ad1064e5678979165d05de40c881d023905d61a38b29128e2c920b7c6f302d70fdc59641698bf20ab20abc1290dbd050e4138821023904ce4c1897f0239046659281a516c6050a08bca0d17e62822005c16905fe055c0b781711a3605d40dc81b3001605ac0bb813319f633a467e8ca90326045c6558ceb0ed631f208bcc83192e04646558ca919d633a46458c8d022e1e7c5924119994a324c6518cb91996046467041b3836632cc0e18125198d06e60e181250372332c671800b19f90bfe0ae8d4482d335646ab82ff1a8e05a46a442ff82e2345c0f181ed03b705746a1417183b60bfc0db8ce302e206e466642ff99f206dc66e8cd319aa33dc6758b7719d106de0b88cc9198e064c0b9c163195d05c60b181b31969058e0db82ff060a05c40b982f302c50c160cd8c8085ff0b1464842f385e62c9462886f3189d0bce627805b18a10bae70380071c110b8e72080051c850b8672789731ca10b7e78782611e210b767b582951ed909de13b8b3085b73edc0a88fb8837b3efc0048fc0837306cc65c81bd058a05dc64a41b383720b6c0cd81b285b70b1464942d99c6a0e4c71942c99b7e0b646e042c7966209141128aca858b322c0598c8c858733a467587d90fae049a160c00107620dc41b442bf8e8a1b9436f42bd93121c3438242bb965e0aec5fa89b0857726a459742b98846107409142b79282200c43a42b59db63b744f78b2e85672cc45658bf515a106ae21c81aa80c7019c031827c85632a3c5f48a94855f2cb40fb8123009e0882156c3910b090aae4288b2685532cb428382a780aa0fc2152c7c7024d0a8e2cb859902450a8606d80df02350a7e0fb83d6853b26ac597429b93d627c409342998a4a2a3214bc27d16b20a0214ac5dd16550a4e2cc818b0ad10a462cc818b0ad50a3e1c88b2c851b0e242cb858f1706162202dc05b16590a2e3ed87dd16790a263868794850f01cc091422593320892142c74f1332282a13bcf951f2e)) (q (ReplayFast.packedGroup 6 0xf5c0e6826903ce0f6c73583271d020fb474b83f11d5607d475f814f1da6128477482631df60bcc0f782df0a2611022a8ca1117b62822238cae708e1153e0d0896f07411526440880110f906e65538aa90371151e4c5898f02390ee60ec800d077200e42a045459b9e36a46d94543965a05ac5d682748a83046c150837a8a7f204437281568a7b058c14d81268a77260429cca1b141514de40882be853f039c2984219895e086211fcb2b0b960a7a11dc23b047e2cea298c0ad070514be2728b3a8697023c1a581228923144c79d448f8ed21d9c08e43bd89222eb424740cf965e033c1de452d92361c643ca452b800612ac091452783ee0d8214fcb2b075a0a7a17fc18704f50246048809505fd1496194827a8827104c59d42418166020a09cc14b000d014e0d28053027104fe5928147014e04fa11ccd6d1ade08e41208122854b1f14152407984f601e413f451f82da16220a6c14b029a2cea28dc17f0a3306541cb40998132048a215c93d0855145e2cb84a986ee158a235cb27031e0fa601d81c903f90d1e09a8126864f11ac1f4426788d6099a16dc347064d06c622481b083c311240f0417d868e05f416d8dde83cf11240f343d388920f4a0d7c347035d05c61a3817081b30d1c06c42c5868e05f416242d9868e05f416c415d82fa0d1c0ae43c982fa0d1c16d8dd883cb0d1c0be81e483bb0d1c0be81dc838f0d1c0be81c6824b0d1c0be8124878f002c1e442eb80160f1a0fac1f505d509ae0fa826a83e707d40f942df83ea0b7a1f7c4a907dd0fb625483ec83df11ac0f741f188d63c040f8451589523cb2289c4a91e5d14463a687510341143e08d81ab071e122a286c91b09e9142e0fe802f0405074e0e881d30235142609182a306ee159a280c30f16e60c4227dc745104e055a0ebc1d703b2046a27cc4d1026e2cea27ac93d104a244a279c98713120472238ca1b08e113c65958039083d13be6df82d71b8112b625284ad167513ae5958405007e0daa1dbc3b1076e046a274cb31116a2c041ac44e7885a22d459444e3863606ea26dcceb0f9a33a226cc17d068e07741aa814089a7286c3a98a0a89a310042018b3a898f07dc1c3836089870df40cb829c89831bac3718156897b063c02185db040d12e619c8e7d096f397473344b59d263a5419c8e5d07f1127e0a782f304c612821e2c26106bd002e1a383c5096a356c259849f001512d60d7800a896708ac6a344a99e4e108479443479a1a064468741f5868e2cb20bec4a902fa1ba40fa44a9964e2cac0fa804702f911ae782846b1e0512867da81bc893f05c406c449d8eb61c8c0db449b90262c9a24cc0d5039200da0e5c1cb092f17ac2e3449386aa3522244c391090f17ac2c24485831e07f2241c801111e21f2240c11d028611fe3af86f102ad11f61c884fd092911b63ad875f023900de02a8036818711b45964037806e0dea060c0c3018205ca23bcb3116020d3223acb010cf61252238c7190539096e391825a84bf07541a0825e88df176c14a8b2702ee2a42236c38d073511ae5128b2e88d300ec1bd44679102200443f44659102049a231cf451ea9066e0cc85990451058e6df88fd1b8104960b1812503351186749845f9cce39f2115cd6d045635ba22ecedb09623b7222dc589175e16321b2c093059a0cfa155c2ab06c911666b688971add115e33d834c88ab36546ce429b9b7e24046e040d19db60a6c76e40cf81a2033c1cc427394e2073a06ec27301ba0a72229c335068a10ea228c6610b2a1622227c3c10776046a226c24d049e046a225cd6d111e35ba224ce2306fa389221dc5950875111e5928341027111167698ee881c3015c070409d813a2cea221ca9b15422cf2155cbdf0555110679d8f491ead10ee2c98b3a886f0d0c59d4435901a204408e44339b3a36ca218c70b036d0c1e1838b89061910be38c89270f2910a648e8428885b19ec1ac442b923210a64078912884f075c0ec81aa884b13fc06b84d48847148c290811a8843294c598441f86ce2ea41b5441d8e2a1f143cc441b92320d4e40d8912838314a41a940e1806e03840e0837a844f0e3c1cd42238446089c091441981de13fc26a441796622b8c52281ce882b2874597437d86fa2caa208ceeb1d9e3ac475d440d8b2a19842c7440b9d6e3b42203ceb71d950fee7478ea487f3398c73c41df9cc639fa0d8c1b103bd0fde6e28dd8869f37146ef42c5858a36ba195cd991b5d0b8e6cc8db483cb07946c442e19a9a35920aec15d1abd0b766a68d5e85b70b641718dc685b30b141708db0858b0b1416e8d9a858b079416d8d8a83cb07740f28d7483bb05740ee8d6082bb071c0ae8d4e8067003c006812900aa08540194277911e08e4195427182561c74138416382c60d3a0cdc16319b2066c16c8cf0838f058c0e382c519b509ae135827685d70bac13b43f59e9a3d721f9cf4f1eb50fc67a68f5a87df3cc47a043ed9e623cfa1f4ceff03e10f9676c8eee87c73b5c77743dd9db23bb21edced71dd90f667568ec487af3a1474d43d59d0e3a721e9c1eb1cdd068e6f281a287a3379c0d143cf9b7637421e6cdbd1ba50f266c88da4878f364c6d3400b801636021e2c00b1afd0d3e66c81c682c70d3c0b18cb0869f32b466241bd9f5e06f20f6cfad0379078e7d78fb283b73eb47d940d981b235a20d7c0d91acd) (ReplayFast.packedGroup 6 0x38c59881970262024c1f681870a360e5c597893d104a05b45948981116a2cac24e84f506ee152c59685af122a151c08b8a31145215641a48a8e88870a841b88b2a86930d242218ad915a915662d78a4f03421204378883510fd00060008b3101aa2c9417283010baa2cac1b882a10a962ca445a891d09e90d3e022815684cb0d3c0da410591560994337862b164d00060008b2d165615645d9810506f1156600081050701152e59380430cd510ae59888b5165109965958381008610ac5934001966209942ac865901b6037c21180d5164a038c17d83010baa152c597866f164e000405780ab0ce1000600086670496073c0d0893d0ce9152e150817b072e05b41568b29165e22d4333854b0cb219bc593880f1226115c1d9851310fa293c418864484cb036c06f842301aa2c9407182fb05ca1754598866f164e09943378b27030e18ac13d4265854200045958b2d042a13ac5968b2f127a18ac2aa827b0322191416b85f30ce202ac13245f3917629442f94645927a19d433888bb14a2191233ac0ab04c919c62d7853a8cdf176c595466d852a2a3a335cb27030a19a62ed81fc8ccf260459746659276227c20d450596560ea420f40098a0a002232ec5a90cb9162603985888cc70ecc548465f9656176c1bc45a9966226042d4465d966226041a68659031e09ea32dcf9d0cf63e7a175c6551b1e0baa2a2cdb90a890b5e0b6867b08b50b4e16b82d30245195e597897514360e6232acd8304a63612328c56d16fe15a2327c093067d192e2488f4887ef0fdc0d845479656048c01f823e808f1ba40238b2689e703c41aa8b270472054c2b743a1823a151c1d041dd89e62cba0e3c0f1164a334c26d81dc82ab071c078cca9195605540788b248c931454740464783ee0b3426841c7838e049426d8cd4873b065c1ce464590560d72224c37d0891190e1bb81b316fe15b226ec4d709b916ae26985aa868f12ac4f583468c7f115c1228b28845f02cc1178b2885733a2415c8e8a895306d46e48ddc88e318fc1ac407d964e0c640c783c30a16080c2a9807d054612a4091444988e22cba0dac449036906c622481b0839b11240e643d188920f420d1c4490345190626284cb091518fe5f68356868f0d1c091463d904a24f443c463b8382172c2e3463980e601c410144418892368c1e68db703461154220405f892a017c245435b8cf60d6a106cb3113020832223cb2500b2111a31bc18d0b3215aa31ac3311d8d11566e68545066e1152319cb2500b20462001c45d01a2000c1514631966222d457f834c8c5f35b444e8d6e8403220c44382008c5b0014093462b915610aa08ac093022918a624385eb00ef01dc2c7420b82da082a313cb2d06c22d540b54625915a22bc08e43958fea23d444083948c472cb42fc805906bd14be276852e8c43176c595461f8bbe16c454945f3966217fc1ac441d8be62f3c20e461d9662291415f44499bd60cb46f440d98892036430d8d6281b303646bd461b9ada35bc5c88d5a8c333a8474f8985165d184e4a08612812b2cb41c28495012a087a30bcb2d00b2140c1af46158e1a06da309c0ef1649184654a8be7151900ae59284ff0055183e0b485f9072218365e185868c173d5c7698f491dd2168c248422b9a920b845938d771af208ac6ad82dc8a732cbc50e8398826704cc29c46098632113418445dd8bba08945044607828621d21a9c93b0e8e0d4a302c7471225180e7728ee706623b1c20346018502154c03e81f680b71bcc02d8b248bdf17bc0ab45ff93022cba0bbc0b102ed137626e8b3a8bf70c6c07183088be71c543e2879a857f26042f4417782ee0afa2f8cdbf05a637022f7c047165517b64b7897104890c3e1848b6f061d17a65718512879b0f346db8da88a272cc40e78bef06ad0fbe3ac875d03410fb60c3817a805f15a410181fd005e0a8a0f8c1f107dd07860f883ec836b06d40f041af835e35ea224c0d91af90fbe28983ee84cf144c79e41eb84ce3b8477c41e783ce11240f58e708bcb079c736451583ce39aa133c2670a2907be77e81ee8b2303cc2c845e3965e034444a889106451786078874b1649177e2fd8b2c8bbb03c43b28b24865b0cb44978b268bab03c43b18b248aab152c2a685548ba70c6c226830c8a1b1d1c286446f8b9611ba2e8c4fd04c2141c2dc8b24897b0ca425e403781a600da2e7cb2d072217ec2c2409181222caa29bc6f10a6d17262908439071e0b021a8c5f306860d4220fc41f16550b8616d82e08b8b1c34393822e8b73286c3a48a0e8b6f04c408d45af92e225bc08e45ad92e206822d5c285034116a6573834c8a6b2c041a645338a6614d408d458d8b1a10ba2d3c7550b4b24e445a84288b473bec0f7420f96622944107437b80ae0dea2d0c31d062a2cea2cfcb3112e216760d083588b2b2cc44bc8ae7114a11da2c8c0f50235163637483808b17038c08a44fb8de213ea2c1c4d106d90d8e57983628b03140c26a457d81e60e0a2bcc0e701d6046a193c32707d915be0ee81e5028208ac6ad45619dca157e28a8ef704cd15761d68b2a827b2c9402c813c8ab71e645e7879a88cb2214232415399d633a40a984db1649155e50d8a12840b2c9c1028b530405059e0e281c90235058621d816102ce0a8a2aac2a30aa709ec030828089432ca46d483371b663722220c3d31bc2))) (q (q (ReplayFast.packedGroup 6 0x334598809d0bbe00bc412809c805f2a345488421149e0fbc5948b31116a24ec4898113164e0bcc1a683190ca215dc2ba818f0d0e177c1bc8675122e00bc0df82ad0de213ec47088790f161dec3c2810907321f0c0808246805f11ac593802f0d16097402f402b904a2a345938b25084219442ba82930b921a1c01584210ca215dc2ba84ff0d0e2c9c18c846b005e1a2c02f402b964a13fc0b382ef060210f4056802b013112b6256848c86f32cc445a83788883033404e85df104a17ca066c36b01fe033459284ff08822cc404e8417117a22ec2d7444196522c9c0c7868712e61a241498651165a15dc2ba8b2b0b922c9c2e08099087a11ac0b3868a819b03fc2208b27013a0dac5948b2b0b92063c3438b31116a1a241bc82930ca204a42ba8577165a113427e868d038a0332220c09d1662105c45d88bd0b5d0dae07f809d16622cac59381850eaa286c596897312de25c41b583910496105c343818f088215c4593818f06f22ca22b8cb250ae210840d0829305e61c341578683073115c60c78b31039e0bc417985710ac511060d9859708420bc42b14379882e2cc433a868903420bcc0e742eb89620d1a11ecb2b0086160a07fcb2b0bb62c9a04ecb2b164e03fc02183191baa397c6a48171165a39d42fc85f70672356c6b185db06f2137c27684e51de23ac47c48ec71a9205c406c842b05d62c9c7af8b291b5217a47998251031e1a240fd809d05263d0c11e823b1ade1104342cd77071d0de61bc83808be72a445fd8a8c844f0edc11345ab997e3524593814101e2112c16140ff96523e245988f43197e05546a48b2d0bf2356c16e85d1072239d4115838f1baa2cac59385e91e6609440c785db08d63ac434386890ca20a4c17985770a2603fc0e2868d1b522cac19c8cbf02aa08ac1c78e5f1d8e35240b880d908560bac5938f5f1de2286c22086850b5503fe5938b2b0bb611ac5968391063200bc02f868b1b522cac59683391cbe37546a4817101b20bac2158da3079a068c1e98e7507ae36dc22a8de1039a14547408e9706920f647c48b2706323b1c7af8ef10c3a3ccc128818f0bb603fc28584431d62118422081b509e617cc6ee468d96560eac0d585c101311a1634284f28d1717240d5844d01991a2621085710a2619642b146878af615cc32845e9966229142f4468592e61702341c0a709621232340c5db00f919fe13b8d6e8cf31c3c33c467d9d26110a1f0c09304f10de61f0837887cf0b740a043bd80ba019c1de436b84c20f9c507841506d504ce3a781328cf3228c24e423b9db63b7427984af094e08ea1bac3ff06e919de056848a8ceb22cc12d453181d214c2338c1411b3d19be0a0832a8cd73b6c76e845d068d199e7348e7c868f27c41a3465b9d2619562218eba896b12d42214645964e0c640df82048a7b2cb41c283ff043d12861cb80050a7904166cf810488d72c9c18c846a87d30fa459341059b5212846d9810481ff3b1c76080fe8c3337740da45f3803e008c2f882391b9212560a08d9f1b65022604483828133125402f80988b832cac0208405062d03fe76983e508220c9c2d183f109223d247ab82df01fd16fe59886250419028e04480a307050dae1b58b2a87370e2c1cd423f96560eac11f45bd80be07da2ddc46108850dae1b68b5306d500be593818f005d0cbe19784ac8b633af476786031d6100ce01c80328b130ce472e43fb87f20fea2c1cb2b09be0e022bec1a1056515be2dd85b10b7e17042de8497165915662d7853a8aab2b641a643a78dce1f1c1d34353916a0d4a1aec80306b914ae49c89128233053408c44dd9ab61372064c0c90f31118673a8b2d1656397c19c84608a37286c3ca44dd82ba1372282c1f301fd13ce22e812309573b6c2558edc89bb050424980f0896b39d45968e691cfa12d2241cedb1dba117429580d084b71c3412d43979b7e0b4c6e041838b5e28bc50940cd83060e5a065c0c70f3603140658878818f031c06688788407120c2a4820285e7063c26e426385e6098a275c975145e16e226ec65915c6159226cc65509e5110630c865b088103c632a80f10add127e32a80f109b10fee30c83fa82fb03c432a817c87b318641ec42698c3209a2162c0f10caa0b1216cc0f10caa0b620aec0f102b90f26078865507910796078865503c904960788124828319540a043c78caa0f1a005c655001636446d3414f8cb6053a131c65b04c5110e30c8ea8885719546c7438f8caa36321a4c6191d550cf605180890af90bc632c81ce855b24f4150c6f10c0d08fe26e8582830b286c3aa8a0a82f700ec0194107830a0e5a050c755122502762b4809d0aca02842b440ff8cb609ac24f4001965e000407f8b3112de25c412580fc820b372c6ca832a81ff17540718b310a762cba07ecb311302105a000c1070001036e1678b3a80032cc41a4800101fa03fc06d80df0846035459282fb05ca0c042ea8b2b0a962cbc40d8b2b0262065c0c3898102f60e5c0b68195055a2ca459688b5093a13d42d780930ab208fc0fb8443151d03f61a4800101fe036c06f842301fa035459282fb05e20b942ea82a1071e2cac5978981165a085428284eb070210042eb81050aaa024c21581f7031a159c32c826f0c9a115c2c48007067a163a221c29506f10d2622185d506020b9417d80df01aa2c9406d84230002) (ReplayFast.packedGroup 6 0x22ec2d742c1943628bc27582c11425055e4b8815686bb10d41ae439b86e20e6a1bdc44d0bf5037e06f803906f516fe73a8e5f0c9107760cb81dd036d0c964b789710b7d0546192815085572c9c409846505551bd60cc81228de70684598431386320c4a311cb2d0a0e0e4431144c7898e048a376c25306b11b6e18d844d0621030639480c0893f011c595415f82be1b6a162c155058903c624f80f1164d149631b8ba90a4914ae45a852a84cb177c2f58610844f0a6c594419383262cc20d7c1af1ada03640b88d491a8e2e3c6b7414184ca05020f2c1ab044d060e4ba8182820b0794082437b80220dea286c8ab0a191b0e48e86c28c0f181c596442988522cb2204c7470811150e2a18b2c894f227c253436987520da236cc9990db103861e080e085a7240416940b7932e02da353c6a704551ba600e801904711b06011801f047110c64cc84308c07204c548402d86c200b41af40419656010437445058d822cc2160cb291406141430180ef164a2cb459584cd058216440988b310db216ba375c18d05010b061c582c08c0703d4079842283df180c0f746e9880a107a371cb2d09b20e441b044dd8bbe2a4a162c4dd05891b860fb868f965a087c5ab83608a0b2cbc3868505165a13342d78b2b026216441b8868e8a0b03cc07a842282c33d547c4850482bf0efc596410982c204240af82a2842322dc0ba880304211afe28e86a3077e1afa36fcb2d0bf2016436986228dbb2b8c3654369871a0da236dcb2d09fa06a21f3c68506aa08aa162cd5b164e351c1aa83e680ef01dc2c24163858a058c1fb46d99172127235cc6b902451b5e1c886288427048c1bb82128b7313bc11c4287806a0a1a1c3c12303ee0e1c3134383930216e2041cb25028e020a056c0ad07051b5620782808da72ecc1b7437b83a60dea22acd9d165236e422a46d180b606a2367cb2d072213f431180ad089d1b3627e839100bd04160aa82db1ac61a1408246cb966226040e746c9953e2a3a223cb250a0603bc22346c783560bba132c2d904c906c66d581b08d8b02341674225966208940e7423984720d5459346c3964e0cb40c781fc8d8322d41ac44e3849e138a242c485164d05f634a869b167505060aa82db1ac61a1416e8141020a36540be8da88d7f17340e546bd8032006c00e81c28d77118c0f946b985460e1c2c74525831a16642b344298a0e06a2204c93d08510b3e0c7852481b7036c20482ce8d6f065c1cf46b5830e046a359c3e9080d1ac621c868e8c0f0ffc358443784d20f6a209c70d0ab5103e1ff84050c0d0b3e6df8dc105920e5c167840f08250cce19984368c0f0b5430346b1870a0d82357c38702451ab60cf81aa8c0b24743024535966222d429a427580a209d2141c08d05051aae09181f700a20ff2231cf4304a2118a16ac2d505a2048a354c5af14251306260811c8d4f0b841aa86848d4b06642cc845a8a87014420285428d4313f426a462d9b92073226bc3f709ae036a169c8fd0c5a0b4a113c227023519d628a86748d3f3a5c1a4469d87ee0cdc30f42c58c3e0b1419b83f68d2f2604598469181aa04fa347c3bb07351a3614d868b89de16f2061c0c302350de65968e7506720de2253c939104a129a044c0890235121619484848d130c64226830e837b2c9466a8004829f053c0de44a792360282041c0a70105099613284a702f91a1e77281ee8cff07240f7416382c60b0a33cc0d70b010fbe2f28e8085173b9c0f741ed8b82049a002cda9165236546ad8d49197e055416e8004814b33ac1458ce8800b0fbc19580048137026c05241db83b607b22e0c88b111a2cf20acc3ab0b0100161fb816309de17046758ce90586056400283968cef049416e46759d0219a674b842a8cab13ac66a46479daa3ba230fcd951b5206c2303c6470596134206dcdbf1b820b2406d45f380aa17660fb82208b83352459383f703620a6c2dec67f1ad9153e3ad846d07db200c30343d98dde21e21a9c91d06a502de05880b70a9d04ce055813287a3148c12683ec8773004400783b883cf0f440f341a38346079a1e9c3d107a5078e0d183d2829f053c0f141db829e076a1a4c34907b116c61a48ec088570d2475f41af835e10aa06cc0d9085507366f181cc871f35e41c744818b5e12022a5c54b166105de0558176857f0afc59845ab925616aa069c9830cf100ce069803287930a5430f41c98b622cba0bdc1c902f5027e046827a8113027c04441b1879206c22d5ca2306c506d66e4826482fb05f40da45778e9e1d4c08e437f965a07dc091837f043d128e0a082e2826f128c09b454b95be0d5a0c1ca1b0e92060a115c22b071d110e74a844286432c9c19081c50a9514ae412852a814b029459d4575966203fc2894571832a116a230c4610ca913661c885bc8963019c24644af99d605646744133816a04ca0bdc0eb02f5129e19b8daa8883059c184434784ce3d22063c4b1018e0d1a1f7ccbf1a9216ac0a0800509b10fa672f8b2b165a39d419c83fa819303243ca43799cfa19f2189c44d06250dae0c785d90ca6159208cc11916490bbe27f8676855b3b6c76e825d894e12bc59d4165964e010c334410982ca0582080c3c1093103fe527824504b60682066cb270bb60fa204ecde1039900be235842280572cac2ef809d01fe0dac066844100562cac1b5844101fe)) (q (ReplayFast.packedGroup 6 0x28621c842480532ca40ad80a102e2036400581e31b2a36841e683d308aa1a9c092849719aa00a459888b509e908ae5948da9066e10520f1c4a702b506161bb830482b702840b880d91baa078c11b41319662260412d820f0ab1028659680a10262056c59841319baa078c11b80d9035e0b6c6ad81250262334a0adc3ab12e62cbc4c08184814302846a48b310b4e2ca2050c0a105b603646ea81e3046d02866a48b31092e2cb4050812519a633540ad862b1baa078c11b81af0c46356a0adcd95078e056c1a98b2882b70354596822b1baa078c6d48237079e06bc27785f11ab607dc1a085f90c4e0e3436d40a19a8e08ac0df8d5b035e0f9c6a381c51a92056c0928cd301aa335449e891d0606028426f81ab0b010286050823b165d0f9e6ea81e3046d0b660d08442847708ec45e8b308477049466a8747166222ec2ac422b875e08ec115823b05b6036400583af001a375406f8d5b1ac60f9c6d183cd07a6115459484a71b2908ae0f182db01b2002c00683cd1b4608ac06f852c84770ebc11d81250932334a11dc12519aa125c1d7800d164e351c0b880d90476036400583af001a0f346d180df0a5908ee0f183d31baa037c2968da308aa2ca43328d94846f36a4594800b079e0f3419b8d951b4108d611d8235046e0ab20d8c2d90d3a06c203fc07f052d15e654383248adf2cc40d0820c88ef094c23b8b28811306ac0444443823a1fbc1ae43f9888639d41fc456589be19e22abc6e90c5e12822aac3710ac9096e45c825a804b00943504531802a004c2984519917624f430244fb8d4617ea1ddc5df00b60452189c8fd16510b0676d89e71db90aee73a8b2d07aa0f5c2c485148507117425582ae84bf0eac595423386ee048a0d3c7b30f6a21d2098cb2d0a0e0e4436f8b2a822b2cb427e81a68227103c141402980522cc2042c44d0109043659782bb07320df4179410b837e085a07bcafb0aa903860a3811480531a9c0aa8cbf0f1a1e1c59486d9005206844b884fa805300a412f86a702aa32fc594810d0eee1e440928cd302e217fc0708d630d0a35b46b780f7021605c4353812519a6055465f810d04be00a43c38b290db203846b1868501ae25cc2d78b2d1656140c26f84d502622cb41aa8b27020206aa085ca1314621ec451487b511320ac40898247167a042c430885b1519042e119810b06ad03866ad80e112e6188a070cb2d1ab6035c1608b2d01ae03840df83410c460eec18942c1964e2474160834107820eec2e9402980522604597402984be1a9c0aa8cbf0f0e2ca436c878d0aae11fc0d08b27021a133c0928cd302e215bc26284cf09962ca42f68b2d16560d6428c81010c462c046ad86cd07221af46b1864105de1a1409786c1005115be15881130ade055465f87910eee284c5148a310f0e1b643c6847f034235b46b780f711322cf42898ad9165d15be3428d630c46356a23fc82712e211fa2abc10d099e1a9c0928cd302e20d543428d630c46356a160c6110bbe2cb41c8861684bf043412f8b2d0d7e2c9a12fc6a304bd0436353812519a62cc40aa8cbf0eee1e443c3817116520b0436c8d5b1ac61a146b68d6f113203dc0868981165d04362b7810d0aad0b062bc82c1141515e64c08b2e8adf2cc450585ad0a25155e5988a0f141628a42f682470b3d097e3538155197e04946698171123a035412f852d9ab60d54266452788aa027228cc67b06b1110618c8440858b0b1419543d587aa39d474042dd82aa0b720a2c147014e0512286c9750aad13366b186848827286c3a78412892f04943a48cd482ef25c40bb41278a46049a17dcb2d0042008c17d443584ba0e620c0c87911b621ea060c3ad030102c60588b251282120451780c0882b36dc6e64099805a02621cac4af09410dfe4008394860313f430342fb89fa022a172c97104490b064b986228533177c293428f965e10544c08a0e8513260450d8a0e84eb260c12d4259923a206c0504223884216cc33640eb965a07dc2fc8275098d011e011801f164e06241118644805f19642a940298b5e0dfc2db4025808e00bc487851d0a42148c5988591117622f42d782990bbe009401780471662148429185d50b2222ec0754025884600a409480250bba0a3c1e240eb8256156459740e7831e142a045cb2d07561b82017c047005e2c9407580e70845012e40d8604805f2cc42048b271656176c595804708122c9c21082fb05ca1434017818f009609ec32c86cb165d00a6045802902350596593818f02c9011e0238973166217545958b2d075614ec5974047808e2cba0c0c5cb092d049e0c08518820f0a542e58a9281fb172c2fa85c6819f172c2b785c6808f2cc402388b51651011e59885d50002286c4c08127099a03cc07a80cf164a0b0459686f706020bec17280fd16562c9c0c785db073607f4285811b008e041c2968639036601f4091865908ae1b32101c02b0b1d049e2ea8001166226040678b250dee2c9c0c78a1b06020bec172853b086a25c459580fd0bb607f4023852d00fa2ca407f82f0819f000459886f71302286c18082fb0baa0b94077853b04b210d44b88261165603f40678b2b165a0f442bc86de819f20945938b31031e176c0fe80470a5a01f432c82f1034229f4144870d019e242c06580fb1652080c0934579871a15e237bc5d5166216945944435917a) (q (ReplayFast.packedGroup 6 0x36cc0da84ef01790de6337849302c10d3e6ca8cbf0bfa36746d48db31ab60de20e6cd95197e17f46ce8db305b2036422a862d039a0d3c162461b8b6207322dbcb271a8e0d542db45bd9d761c122c1c24d049e1724235811a8897291435542679e6e099a1cac4ab04710de631c815d09520d3e2e0839485873ccc1a7423399aa2c9465f8445079e3b3c75d82c306f1054e2e58153095e08cc1c742c38b0606c2113cf431e66102c2f7870f1d8e0cc41a741639baa365431c40bb82c602ec34641f39e6609440f94161997e112c33741059eae058205fc62d09de1a2a05ecd95197e17f46ce8db3020a02f405f8227058504166ca85fd1b3a36cc6ad82dd0b7a19b408242c38586186a082c105072a06d2345c62d039a0a6c2de866e84d73d0c1fa8f451eb209ac0a786bb04c5112e22582e10cda02fc16143f39b2a356c0da868b0209099e37c826707e51aae54f881315250d3e1ee834e8d1b36541fb839503610d3e0f08687069d18e66d48db3165212a434683288bfb0b6431c44d596622c044bc834c82c312440b044638c9a05f21a7cf431e66094437e419f8abe1c220b4c05b069d045e5948b31165e045c21088a50419045e598819f165a0e442fc8b29033622945978ae71302083422b820f149e05a4146846301a611b459585af022e086c1e24463964a03540fc863283e73cdc7ab846304d607cc131814e887f3d7c37d419f96562cc45978ae7165a13f406f83ab072217e4594819b114a16540cf8b3116522294146867b0b51067e355819f0d9a260422b419f887e06ac22b819e88e32cc44c684708687399c2c084110dfd0ab6131814e801317f4004414586820512004c3430011085e06a821682770ab409d832288033d7c16f43df880213941ef44c188da13021dbc4df076e13521b1ca1912520d8a148c5db052113a621084e88e03078475d83f11d9e07d434387008e0b0f7432381e10e090fce0fa83f28e230f7432386fe8e1f0f8c20381e105161bf2385cecf0cca196a37dc3f50df51c2675d870683b7098c0ed470787c63b3c19383cf0e0b0fc42d1870383ea1c0632583f3829e3d5c1f946ff864e168c37ec3f10c961bee0fa8f5703b60fce16f826283d73b940f5426784ce0fca37cc2671e95124624883f28bdf3b5477543e39da60f8a1e7ced31dd50b8e17183ce878f0f1c1e743cd85c60f32005c00b079916ce1e383cc83eb3e240fa426b9f1209aa131cf8904c506de0cb81b680e316642b3807108b504c63a4813088631d4c2f741dd816a07721aec74f086102c605580af016102e605a80b906b9030628e80c085f70bec59642db930616ca078c2db01e1037e00680de85b7055416d46a78bf21a9a37bc26907b9186e17081b4882f105c59741458a0e01640a2419f833e05a2208cec70821178e13084fd022d104620883b11da5160676383e31da63ac434243b18c36160215ac2b505820ec22e0cceb0fb233a22c1cceb19d212bc3ec866a876317042f143858762010c2ed83710b050bee1c282fa882f10fc20b46ed887e144a1bcce6906f10c4e6e083131b7d1b86011802105711b4e00c801b0571157e72f8684839307242af43c5965a098436983c48dbb105430243f987f23aea259cd63096517d659583ab080a17d233ec67d0b011a9e35286b88d0b399c31544a38ce2128a315c5410c5519d619c867489732cb41c885070dbd10ae2ef85eb0d090e3e151838e873f19a425c842a843308641cf43e59cd239d425a8e7d1d76160476a83e503c23ba4775869d86623b1c76740ed965a17ac0764685904a2a3233cc22b1b2a1152298ce670a610a9e02d82a68c672c941a0863283bf39a40ef466d85c219bc0a985bc86230c445c6830c83933b1c0e4466596560ce459642b985722caa322c61b06911906595812303ee17d231cc1550a5a35222fac4df0be918be1aa86770cdd16b66ad85ac8c5710ac30dce751cf9186606f811a81cf2c9c18c80e68bdf25c42f7418596560ffc0c243179656134418b461596560ffc1bb83168c0b027432443fd809e0ff22ffc26109fa284227bcb2d080213dc1b0438f8a3a19420aac1550d0a0e3c30d82dc85230a4410945fb83ee17d601f841e8bcb0fdc11c866e8653128c29385b0821705c40ad82d91a8e334c65f8329021517765928cd309b60572259c685096604922eac66f09660b82180cb2d07560c02153c05910e903b61c88507165a03b4153811a8b6f0b7433745b38e9e18522d8cda90cdd0dd61bb83748acf15ac5d48566824b0494342838f0c3619da2d6c15b1ac60e3c2968d490ced078e1e381e288573a6421545819d3216c21a4ce990691159674b85b087ab17941ea45418bca3a0a28ac51507a914c628a8e82839b372c0e645279b9618620d7c1af1b410cae0d78da2801706bc00540d981b23682171c0d9001503c607882e285c303c419542db81e2367a0aac15505c10b660aa82da824b049417040e98c4a0b62044c0e90111146635184270d41077605581dc898f131c5964141902e146207ec3ad01f90416082814081ef03dc59844f58756159224bc6dd16610e6e1d4839a851f137c14740df875e037a238c4711661110e21e853084b7262412d442588421bb21f3cb2d0756045211dce5f0051078e1e681e2846f0fac2a041e38a4e068a0d9c421148a06ca0adc12505b5) (ReplayFast.packedGroup 6 0x9441aa8eb11e6636746ad83ad0b9607040e585131a8e196416e85250652054c1ea861f04d239a42a0862b096a3aec07983e50662191c2d184911e86192c0f9856107d2102a079ceb11b2a32fc2fe8d9d06aa356c16e832919aa2c940a9861f096a3aec16c80d908aa0274734862b03c60f541348b2f13023bc41288f33165a3b1c1f18327048e08cc2d18ecf0922158479b86f903e502be5958b2d01460092030c2c3015e0182051c5cb01820efc2f5839109fa060c2138361005a093c07986a10796028c1c741c193022a1c09984d3034106f635981ea836319941fd419f8a4e0d3c14c418383b2109c0eb81c1073502c629480b082b314742e686bf039625cc3a4853a81df00945938b2d0a3a17342ae81ca81630dc43584025804a2cc2044c31d09a101862e28182804b01840128b29164a02c41618b2e80c32cbc5948061197e0b646ca80d90bfa169c6ea81e308aa027401282bb1cea17141aa82511b3a36a46d98f5f165a356c5958e5f0672192434f81b1165a2cac19c8cbf05b2365406c85fd165201842d38dd503c6115404e8025057639d472f86490d3e3d0c19882511b3a36a46d98f5f1e663ac41ca81bd00c22ca42d38319004a063c4c68b2b0bb62cb40bd8379061e07a40e28d95197e17f46ce8da91b66375473a82d901b2115404e8e5f0c923ac41ca833903c60aec34f881304a23d7c077850307561af4186861502ea08441cb8cd5095216ec75d822707d20fdc16285c9033e06ac0448ce90b82059c0ac829f023e07fc0cb82210a72196419d41bd9de213ac3888cd51d760d3c2dd41b19a8e0a6429385bb1cce0ec40d88a510306335405d83e91d7a3ac41134061997e0b646ca80d90bfa11541e68b271b3a36a46d98b291ab6352416e80bf03ce00941288f5f1e66397c28a8b2f1d6209a41988f43073e2ca45958025164e063c4c685db165a05ec1bc8eb1197e0b646ca80d90bfa11541e68d9d1b5236cc6ad8d4905ba02fc0f38e5f0a2a09a4597831904a23d7c07780611baa0c3410884930b7606f43428ebb07d2089a1cfcef109d602f434285bb0b7908462e287290422060a030cb2f031e26342ed817b06f20c6458088b509d219740c986bd052201841e143958cd20e7c37086d3072e12a21bcc4770cb205821a1c175054d0b0e58085c5030622dc1f941b19652009459385c50b4e37541aa8d4704a226345808f5f1b2a356c65f85130566152c56c88b70bda060c3088cd5154e2aa405281b107d23af41138eb08583169428885048533356c2db41fb8bb62caa012cb31165e07ec0128b291ab6365465f85fd1b3a0d542d38dd506520a9416e8d47165a26042e88a1b10260e445958299165605ec2ed8dd50756172435e80ef1b5218246d981e9095218541cb42999b520d3c6d98cd509521d2412d8383074a1ecc27785f10ab225cc14c82b6854b32fc2ee41fb965e32fc01282c11d62365465f85fd1b3a2cb40128d5b1a920b7459487550a56247c48b8939116a20947a1898114362c9c18c818f1cea0b6406c8455079a2cac72f83390bb60f4c1eb82691b5202f46d980bf04b60a945278a5103421aa424086f1146228a424f80f703f62cf444c8aa710f10a965938319031e2cac06685db0ba209441c88ec71ebe3ccc6ca84e705e20a9459385db0632063c14d85c900fa09ec0b3843d00910a9677881610aa62cac19c8e5f1cea192433483e306f21bfc152866e8583375424942a5872a11120b0c24f089a108c2aa402596622cbc65f82d91b2a03642fe8455004a2ca42d38dd5013a078c59682a51d620582152cef11e86094415d8e7507de120c7af8f331cbe16ec1a1424788ba07dc27985d107220a0c027897306de04cc26981a104c905865948e75197e0b646ca80d90bfa115401285a71baa02742af89811436094459681e305760fbc24188131d8e3d7c5958e5f0b760eac73384111d763b3c11382c307d23b6c76e89eb02c21d244a0819f01a20a94373855b08fe26842ba416182c237541fb8d95197e2c9466a86bd0cd617041628da8833f119c1dd8548804b2cb465f82d91b2a03642fe80251baa078c22a809d057639d41f784831ab6352416e8e751d62157c59783ef1d8e3d7c5958e5f0b760ce473384111d763b3c7a18f331d8e0f8c0f082511b52160a024c0490915009665f82d91b2a03641e685fd08aa36745968d5b1a920b7459483910eaa14ac48f8917164e0c640c78e751d8e3d7c6ca8b2b1cbe16ec19c85db019a0f4c73383d7165e3ac44c082691d7636a42e88ecf1b6602fc1f7855f033e104477883ab0b920a6c161845d048e09ec03e81c502ce06ac024802509160cec2738361084215cc2b34247858222d449c88250cb20bc422b834d0c62108412382b5154e21f440080030a3d067e7638f5f04a23d0c7998eb1033d160e37e870f0d0e12dc1fd457d82c22cba25bcd9508ba12ac0b085e4892736542fe8d9d1ab62c9c6a482dd0c71120e34f8645067212da1f9c25b0af902ee6ca8cbf05ba19bc05d43799cea2cac72f83390c9219a41f187070dfe3aec22285bb02c206d2189c319031e05ec35e844d0846154c148429b964e176c2c140bd9b2a33545938da91ab632fc6a482dd06f22c942fe8d9d1b662ca40da80bd053617041f94161862617c424140bd9b2a35245938d5b197e0b740b085fd1b3a))))) (q (q (q (ReplayFast.packedGroup 6 0xfa205dc0050e922cbc29d8a8b017502960028b2f09d63b1c50d898107061d247788e5f197e0b646ca81b101b217f422a83d3165a2cac19c8e7507ae36746ad8f3306aa10740528dd5013a1924128869f102602ec7af8f431d6219a41f18707064e3aec1f885bb03ea0ca40a782a504c61ecc3da87a705be104c2ad8f570ab2072432585a3088a3b6c76e89eb134211940e780e510fd02ee3a4853b12e60e0c13086d115062ca412d82b70ab102963a48141081222f42ac4005965a2cac0638025000a02ec593818f1cbe32fc16c8d95036203642fe845507a60ce473a83d7164a029476380db1ebe335479982e706061a6c34a8205046a09445948eb11b5202f47a18269039a399c2dd83ef0b02104438040c7800a1d544128025165602ec59385db031e2c9459680a50a0e0b9c181850b03fa127c5978981143614ec4b8896f04960e4403e865905e20d3431f8421039229f438682bd045e2ca4086879b11ba031c246400599aa356c05d8d490cee2c9c72f8cbf05b236540d880d90bfa11541e98b2d16560ce473a83d7164a029476380db1ebe36747998dd5013a18e43248e670b761a7c208858103c2094400283e90cfe12447a18702817702ec2d38b2881770d545928b2b1baa041435e8b29165e040c06d8f4304a22cb459583391cbe32fc16c8d95036203642fe845507a639d41eb809d0c921a7c0528ec71ebe33545928d5b1e6636a40778e670b0216ec20881e107e207d40a7826305be3d5c325867f07d202ec6a3818f0bb606cc75883971d760fdc76782c501e61a1a081cb2b164a036c0528025020a2cb41d58391165e2ca42e482510d2a1a6c19c8e5f197e0b646ca81b101b217f422a83d31cea0f5c6ea809d0c921a7c1aa85071d8e3d7c66a8d5b1e66132c4c08f430a2636a407786591cce16042dd841103c20fc40fa814f04c60b7c7ab864b0cfe0fa405d8d470bb60c640bd8313089a0bbc1e181030af6103c1b0410584a23bc45968b2b0672397c65f82d91b2a06c406c85fd08aa0f4c73a83d71baa0274324869f01b60d540528ec71ebe33545928d9d1ab63ccc5978f431d6219a41f18707064e3aec1f885bb03ea0ca40a7815d04c612bc2e082df0cd6182a052c0a5020a2cbc4bc8b2b004a01f432c8535165101f659385db05fa0c0c03e4105814a2cbc4bc81051651040e0c78b2b075633545928d950a4a15ac2a982130b2612bc02082c509ad029606d8f43164a2cb45958e5f197e0b646ca81b101b217f422a83d31baa027428a82511ebe335419c8d9d1ab63ccc73a86490d3e058c5948b2d1656089c01284cb06d2356c6ca8cbf0bfa367459280db1ebe375405282d901b2115404e8e5f1cea192419c81b107a6145434f8355165e286c25f833110263d0c5278a510a060eac4c686950d36094479985c5034216bc09487530dca11340ab805b0442100c20781031026176c14a846f10ce09b40ce832d124a24b40c88281067e06e432c81970cad040e75881031a8e0c641e1833f0cb21934261823f07020cd40f4850082c72c9c6a48677165e3ac40b183310cd216ec1ee8ebb0c8e07841f881f5029e098c16f8f570c961a1c20583e90009040e73a8cd516560ce472f8d950cee0ca42dd856507ba3aec32381e107e207d40a7826305be3d5c3258687081602ec6d440a5964a2cac11380db004a2cb428183ab131a2cbc34a869b097e08cc5948b2d16560ce472f8cbf05b236540d880d90bfa11541e98dd5013a145473a86490d3e036c0128227164a0eac4c68b2f0662204c758866907ba0d5434a869b04a23d7c66a8d9d1ab63ccc58085130566152c7a1865915b2094c2f682b1151a09940818aa9014a057419485bb1d76191c0f083f103ea053c13182df1eae192c343840b07d20e4430f86271a8e103c1e14233964e063c2ed817b06f22ca45958b270bb62c042e28513056619642f688b700fa0f0c414840f151a0db411083670bbe0df402d843106c20e4c1d042279e862cbc1988b2d16560ce472f8cbf05b236540d880d90bfa11541e98dd5013a145406d8e750c921a7c77882511ebe33545928f331d6219a43828ebb0b7603ba0e4ca5103421d4c2ac41b181b20f320a9cb2b0b960eb41bb83ff06d9036e01280db16561a8c5c682fd0eaa2ca42d281b1165e196434b81c10a25036e79980250d463bc4592822716562cb41d685cb0a3a2cbc0e086971652144c32c86370a0e0a0c7638339197e0b646ca80d90bfa11541e68e5f07a6375404e85151cea192434f83db064e054c66a8da901de0b1472f8e67165617ac1c886a31de21a4c34c83ad1e6616ec31384110806036c2d183f707d2072479b86f904d5089e0128b2f0d2e1a8c34986991656172c59683ad164a14741c885eb1652070431384f716021714159840304a617b445b853b0aa2134c2f089c507420df420686510b42114c18842118bbe18342e741ff8b0e2f0c2c241b18d022c9a0cfc5df0766060e1548422820b2c0416040f38b8219aa05dccd501762c92077cd95197e17f46ce8da91b66067c59440af820a0fa47a281c91e6d00965988b29165e03cc057802501de2cb4595874904b6286c4c083ad10260e942ac85d115061b4415b40bb817606c2079cb2b19aa2c9465f82d91b2a03642fe845501de2ca405785a71baa02740f18b2f13022cb477880250a3a) (ReplayFast.packedGroup 6 0x192c07b81da820b2cb42f3840306c1040e3a4825b0ab103fe251861a81f716b40ad84b281ef3d5c20040f59ebe07d2079c34907c503c613483e281df1a7c1ed40e58ce2151206dc3f31661033e0a9854681972a841b140c9870a2caa063c04f014b09941b7408b8d060aba030c1d7018100165978b310116001403089790bd22ca2051cb3115ce229426a408b80c22cbc2ca8b2880c32cbc05280051656031c5948b2b00c21af459684fd01162cb45938b31014a00144528391165e2b9c05189811661028e289820f08ae293c05140c7965a031c25c8b29166226042e88391041e286c5738719114a144c2d480f708ae293c0e48aff0aee04cc1ae8271045e29f453a8a8511ba238424685ab019621f407d839913ce07b2063cb2f014a001459281311651028e4938ae70e32286c2bb80c9085e1b94074822f091a0bac1cc406181162c9c59280611651022e59480a5000a129c598808b165e029405180c701b6001457388a508ae144c2108b2b165a0eac27f85db000a2b9c38c8a1b08920a4c0158301019e0e6206dcb3113022cba063c0a3014a2cbc0638b3113022cba063cb2b0b922cb40bd83911662001457388a508ae031c2898a4f041e0eac2ed8689143611242bb84bf0b19033e1c8868303ee0ff409140c7838a1b1c0b340a3964a2cbc598825b014a0014452808b00c2028c2108a4f0342050c3788b2d09fa2cac1d585db000a2b9c4c084490862115c149802b070212ec37140a381462cba030cb2f014a018400240a596521874597408b965e2cc40528b2d01162ca2052c1c11652028e59889810c3a144c573800481172cbc04580a307222cac1da86a31662260457388a508ae14742e480cf084e0bbc0eb40a38c3a0012045cb2f0116001430e8b2881172c945978b3101462c940458b2c8147260450d85790749022e3518b2f166205645948b2700c3249c38c87490a361b940304089856a0c8c499887c80fb173428e81ca80c32cc445282750add01467a1825107e207ca024c3910bf2161a023cb270632063c06685c9053606ac19e811a804b176c321400596622cac0128b2f000a2cb42fc83d1063206fc02480510756029403083910b9213f40d58b2909ee1a3c2c8811b08060cf4075804703160d4c16882cb02fa0c22030c5c90899014659685f907060e441e28b291302286c1d289710bda03fc216821b0c1d012625c8b24804b2cb45958051075632fc16c8d9501b2351c0aa8455164e0ce459780050bf239d479981b107a2018476383910b920bec25c80c709fa015c0d5854309ee0e5c66984db0d1e113408d8b291b5203c403e840306a60b8431683ef1baa079c15d869f07ee12d473483b108220f8c0f080490d361a54207833d01160a8c0cc818d06e60094116846280932cb41e880c706a6172402b844d075616442fc854304a23ccc0dd8eb10e92028c1968ebb07d23d7c1d38ecf080e19fc33580da804b2cb427e839107a2015c0d585c9089a046c19e808b031a0eac347840f004a022413e86610091036e0f58266815f006400d80ea80fb351c65f84db01e22c9c25481b51baa0b841a98daa80c301440028b2f07a2031c0308b2880a332fc16c8d9501b2351c0aa8455164e2cb45958339165e00142fc8e750362260450d80db072212e42e88b2519a6071c26d8383074a0f1407889731cbe014430383d3072e0f5c31685bf0d3e001459685f916562cbc4c085d109722c9450d83a512e60e0c1c883c50b7e014430383971cbe136c6698ef104a23ccc6ca8cbf165236a41a985d51baa06d403e8e670b02104419385a31de232fc6d485d51e860fdc32580ae81130c5404440db9656001459784eb09722c92063cb2d164a1b3c22340bf965a0e341d4816a80af2cb42fc80570782045205ec5cb071d02ee1c38b2c80a72cb459280590dbe014c35740a5837e0eac02b80f508d1023e2f6859e80fb149c2dd403b8716185a012cb2d07561a3c045840f0dd500165988b2f014a00943518f5f1cbe32fc16c8d95036203642fe845507a62cb459583391cea0f5c0028d9d1ab63ccc4c082511e8600ec5938d49031e176c18c82dd1d6209a403e8b2f000a0184594407d9d8e2ca46d48db3017e192433483e3011e3754181807d03fa196424f847f0ae9023e7638e5f1b2a18e473385bb08223aec0f08ecf07e207d40a7826305be3d5c3258687017a19fa01dcb29165a02ec1c880a5004a1a8c4098f4304a22cbc4c084cb097e13147af8b730d2a1a6c59583ab000a136c7998cbf04b60d4c6ea80c7031e176c18c80410076096c4c08a5101fe16bc29b403b8a26036c32c825305ea0584216803b08d2017c1b3808f040e0fac15182870b0d036e40985130cb20f0c207822106c2016c2ef8265056e16ba063cb2b0672397c16c8d95036203642fe845507a639d41eb809d0c921a7c4a08ec706aa0eac6ce8d5b1a8e0b741948e670b76160420881e107e207d40a7826305be3d5c325867f07d2187c66986bd1b520a641fb84a109de17c444286ef098e177c43c40bb965e00140308b28814b00940028749165e14ec4c08b2b014a25c405d8dd500fa19642ba8b2881772cac0028b2f09d6029472f8cbf05b236540d880d90bfa11541e98b2d067239d41eb8ef101763ac413482511ebe3b1c799809d0c9219a47a187071d7616ec24940bd896e)) (q (ReplayFast.packedGroup 6 0x4fc091402780d6009c0d54143950e050a070c0d501c1050e5958b2f02862cb41d684210cf612240b686d70bd60e4400285e303520d8402d821b03ee29fc544887502ea25043488b2482872944527857681f32cb459583ad0246033c0168a1d0bfd008e55f842116022cb433d801d0046008407c8b2b028617ac35c4143884229142cb8b2f0c860ecc08682950c0503e64b981bf08422cb41c880050cf62cac1ff80f909fa0c0426f82210bbe016c542859706ee1724278845b0a3e21d40ba89391282184c59286db028601ac0f240f98dc239d40028e5f165600a41eb8003165a03e44b981bf160212ac55f842107223b1c33d8ef103be177c2f58a4514a216bc5428f330b2e061428f8eb10bb603a432480fb19aa334c23686d9034e1e2450741df965a0084011801d084219ec35c41bf884219ec146419d93022cba0c0c0d908aa10542dc84cc82d719240744163868e0fd407a81f3029d012636686f5009103ce79986491d8e03ca0a1c0e3049e023421e80ac81ff13fc2e484df01c6000c18d80e1014e00e4287844d05fd027e226809e81f736540ad80d90b5a11546ad8b271a8e0d5433b80fe81e7117c33e80f3064e03ec0ed414185c60f3419b8d9501b104ee06b80e0827324e409ac96f07da16ba03fc9410a9d01ee03d807e82631b8c075821f0bbe137402d88370c79045e6ad81be81f7168c06940ef886e050a069cec70375034619a8138819702ac15040a3964a04fc05383350959022e33381410b12196a001c08b00062cac59683ab16622cbc4c085db089208f2001ce5f0116000c5988b2b0476045c6ad8d4702e22c9c1aa84cd065608ac59483371b52034c66a81630c5a14545928b2f01462cb445285a90cf613f41c883391d8e1a6c34a86a301c6032c4c0820d041e1084527813b03fa3754254853101de39d422f867d088a03443438ecf0cb63ac2069c117164e2cbc0518b2d0116000c5988b29114a16a433d85f50d462cc4452881309962604069820d0d9a083c2d7842101f60a8c33140a3965e028c59440e9886e19a40f640d1966207c40ef400396622cb4001808b16560eac59789810bb6112411e40c588a22cec044c5e70b2608a2030c4370261000e5988b2b022e000c5948801026a2c9c409808b01c6229459683ab00c20a540c2864109fa2cbc1068a7101f60222030cb270fea2204409819c80072ca419b8b2d0722045c6ad8b271a8e05c4296832b1026022c0718b2b1cbe137c19c83ab00522cc43508b2f1d62260406588a5087210f42ca861d15ce144c1078457069a3b1c7998421149e2bfc03081fd1baa36a4115809d0a2a031454d80fb04e633540018163086e12a4342844503c207d43438ecf0cb639d422f40c59cbe2cac0148117164e2ca4596808b1662038c5978981041e22945738513149e07f46ea8d5b1a8e05c4296832b09be0eac350843d08721874030822b013a14546d4834d15fe108479985951d8e115c0658eb106720cdc4098e750c9219a407880c516522cbc5938b311302083c5738513149e034c07485af0a6d031666a8163095206ec22f81e10cb607d476786871db63b74068816b056a27ac4f883b30302031415541d783ae18ea101ca2f0e9214320facf431e6609440fa41fd9272123c20d41f58c9610fa0f9c26304a203da0f4c4df076a052a0e5c3bf0a31052e35184270831022e04584a7165104361bb8389040503ee5388a51149e204c4a080d301d21204378883b10f103a606980e881cb11742fd84f281172cac59881e9165a03940e580fb16522c9459788a513022b9c22b8a450842176c38c8a1b08920734328810d052625cc2cb808a81f72cc4597898115ce144c59440e5964e2cbc59881f31baa045c6ad81e919aa351c33b85ad01f60d54072809d16562cb419c81cb1d8e08ec77881f5148a3ccc7588b291cea0aec72f833706aa192433480f1064e076c2d183cf1d9e196c22f814b095107b6193844503d907d64c08ae70a262ca20efc1db03be291479941f3964e07a45928b2d01aa2cc45958b2f15ce26041d68813164a141c28e83911652229422b831f090e06c4314816d0b2e022415741e996622cbc4c0820f03d207342d780d3165107b62d181da81170e44283808a83d721fc0b6821083d32cc45978981064a286c1d241df83be25bc4b886251e8609441c881331e662b9435582e506b6082c10841df90261b2479981db9e86094409941cb96622634597820f0396293c0e48577115e0af414489c70b5107360e48a1b0509072e5988b2f131a11c419289c90aa103761be80dc838f01541dc41bf964e351c317417d910a0f620bcc2950309052e6d484948277204c76d8edd02d627c44f583b30a3e11940be887b10fa016c4a18179029604ea044c089164906ee758868508be3ac438583ce837319dc0aa40519d9e192c2b08050836317ac18541998bd60e44313418b8caa19da044c083068604fa001c0030a3e02220bec93304ad05ae2cd837f0005058e2d68d5b164e351c1aa86770929057659280d50c650566323869d0bdd054e7588b2f1cea397c22f865b1d9e1a1c0a9828a82af12a42ab8154801706bc00540fb81f60caa0aac4a30b62149a0a9c4b70d65050e222814282630c9c0984143864e168c099414183be0fe2099c64b092203d407b82ac826311141f885a301ea) (ReplayFast.packedGroup 6 0xe44592881300da204c59683ab164a0e4410883bb02da21fc12a8a29049101b6308817d020e27e45038a0105d606140b9864100b6063410f8563081e0df435b827880932cb417d804880af2c9c14d86c500c5012e01b8f330062334c5928b2d160213f401183911cea3b1c0028aff17de19ec21e84390dda2cbc758865915ce2b7c6ca80571ab616b44a08b2b1cbe17d419c83ab09be00a41eb80631026012c595800506360e440b3818f097a010c2ed80690c2a107c14882a3050e180403782370b0d012e6a380fb0c92012c15a866b0dde07ac0be404b8cd203c433b835504a23d0c22281e102661a1c767865b08be05540258dd480c70c6c593816702c9015e59680570d5a183a01bc6a3160219ec59684fd0bd6147436b83bf0722163c04c8b2f00461bb4573865902be1224013802d0d7200142e3854d063601a2018cb2d1602018c018867b072213f401b848b025e04542fb8095043e017c002802317de01b459580030c822cbc01984f5031a260418d869505e20bd436a406d965a2c0403180310cf60e4427e8037091604bc08a85f7043e01cc002802317de2cac00184d909ea1a54207806d02fe093414b8b2f0cb226040e7406d86d2046a01bc67b16022cb41c8807300462fbc0368037001e1bb420b86591656108c0384037800a2cb458084390cf60e44039811b00c603b401b82a90bbe01b4597802301361bb454683c90cb22b9c59580710afe063459680050066137c2cc80630c4600dc1c882a90bee177c27e8055043e00c42358075032e032c4a08b2d000a054436c840f0b5e0dcc401888910f901d618d807904f20bd40a8840e80db2c0421c80630cf62cb41c8807309fa008c002806d001e2c04597867b165a0e440398023000a1bb432c8ae30846061c59585f50a12024c07f406d8236015410f86ed0cb22cac0fb809301fd01a602e83e080c72cb41d58b2a80632cb401883ab165500c603a800501ae2cb427e839100620154041821f03ee2caa018cb010cf62cb41c8807308462c0403a8b2d0cf600c42f385f701221964596839100e6001406b84fd1656000c35e8b2f15c6172408d81870a1204fc02e80a701261234040832f04f100c603a800501ae2cb458084fd00460e4433d835f0c4e00b42c78585012e02645978031024606ac096806900da123403186ec81232c0403a8005165a13f4011839117de19ec376847500be030c1e48b2b0122070a061c82710420892031c65915ce018a03ac67b16022cb41c8807300ea17ac36b83bf055214ca03ac67b16022cb41c880730186026c03a40c3965e19ec5808b2d072201cc27e8023000a2fbc106898105e20634068818d0b322cb400284c90976132c061810f01ae2cb427e839100aa0aa401b821f0bce17dc54683c9165627e42b181510066103c18d837d052e09e4174819704320462087c1ab084615c2068c0770a46108c22780550552087c2fb8b2b09ea00cc065c69505ea103c14b407780ee18dc0fd849b0791030e5968391033d026e596825f000a0e4415485df0896040459340758b322cb4002867b0846116c1d981950896046c0648b26806f204c4148037164d01ce21e82ee8047026c0118b2d084219ec2cc845b00ea01cc1c880770bee179c0028003031a0c6c5278a5115622afc2bb80c314a2293c04d857700462cb4210867b148a166422d807500e60e4403b85f7000a0c6c0d38111021e2cbc329864d020614ec59289731656107c06884d0818709e4329864d165e040c2ac85d114362c9459580d1029a14bc27c870d0869026e0118b2d084219ec0a18a450b32116c0ca8b01072201dc2ef818d15622afc5f784fd02ba065c597809b08fa12340d580b3025206840ee80c3053a0df4015856910260a545038a9081872cb433d8b0107221084011859908b606540ae809b08fa13f424681ab01662fbc09481a113f6077204dcb2d0046108433d8a450b32116c0ca800502ba023422784fd072201d403980770bee179c18d8ab1157e032c06881a70ca6026c12e8221073a01541be81ab0185032e5968391084219ec01186a5032e01dc2ef859905ae293c55f8bef164a2504065849d0341069e2928b2a82bb00145968391084219ec01180030b32116c0ca807500e601dc2fb85e7031a0c6c5588abf067e09e4127815d00462cb4210867b0b32116c5978b0109fa0e440ca8bef08fa12340d580b302520b6c0d0415d965e2cb4227865309fa0e440ae831b165a04a42ba8b2501a2015404d821e82bb06ac08d83691655008e00280030636008c5588abf16022cb41c8867b02ba2cbc0d38123012606fc27e86cd0872017419f844d025215d20dfcb2f02ba2944081405d80ba12c20d3cb2f02ba29440818019034e001401186411659069e4b98b2f165a07341d58b2a82eb036436e80e882bb00145968b01004619ec1c8815d010e048c59785f512e60732043cb2501aa141c001831b0126017c04180a7010e05d20aeceb119aa00145968b0100462c940fc815d0b5a000c6ca85071b5210cc0ad8d5b0302050c5228f33072239d4763867b1656397c19c82af050600a427781a707ae18b4778816a834f2c9406a850700060c6c049805f0106029c21c817580aa12342268067067d03be59285071d8e048c27983970106029c25480550a1e157c77880ee80632cb459285070062))) (q (q (ReplayFast.packedGroup 6 0x1964167404786aa01440238b2e805f01340178356808f2cac59385db031e0c640668003008e19640b08552808f2cc44c08321165200041ab834d0bda011c0e6405f86aa2c9c59585db0d8235b411c834b06ee197c5d98b2c80a32cbc30e8b28809b2cc412982b300022ca2015c29500562caa01bc001006d00fe18d8216806f09141a64031945e1bbc39487c2805b199432d402b87560612011c4e102a100466ca8d5b1a8e05c45938355099a06bc22a809d01f637541a98cd4801301ec0c68566800f2cb408f81470bb10006003800105ee001418d8b2b0b4e0592000c02317de001c59786cb000224e42908b2b06e20964593862105e50006595802317de2cbc3658659092e0024002800306362cb433d800100f201c404684228003001c0188b2f165a001401b83910002006400e8405002202bc016821f055e177c02d8b25104a0adc081400180462fbc59786cb0cb2125c00480050002024c04682a30236108c0c385668003001c5f78023165e2cb4365865913020024580800500060c6c01b83910cf609fc025812b000201340158b2d0722019c23981f7024603ac303821f0bbe10ac02d8138805717442464001800e2fbc0118b2f092e2cb43658659000a000c1678b2710360c6c004804b04fe2c040008037072219ec1de80ad010a07dc1518123164a0dd41bb893b035a11ec05e8130802300fc20282610a0e2c9420f8761051d0026008800d000e001459585a700c5001e00280031b2a00dc0188ef116022cb41c88e751d8e37540038009001a00445978eb10c3a3ccc5958e5f00520ce406f80631ab6204c0d7805119aa334c4a085070552126402a821f0bbe351c202817d02e219ac296802b01d1014600280031b2a356c0d78f331d623b1c2d68455013a192407980e90afa12a42198da880571154302400980121874597400980462fbc03482f1000a000c18d8b2d0cf600240c68b2b00e2148404f8422801300140348e75165a00a40048005000600ac127808d0d8a2c9c5978031000a000c18d827b0322008c5f780b9020500ae00480070062375400280030636365401b8ef1004639d45968b011d8e19ec211802b0062365401b8ef100462cb458080050cf6065c04986d9165e3ac459580510bf2150c3534051965a2cac0fb83911cea00144a0805119a6141c15786270442165c0c285df00b6043414a8135048501466ad81af1cbe2cac15c8f331d8e00142d68455013a1924074811101c900ae0258b2f1d622cac72f833906e201446ad81af00da00ac40983c9060a15b4202805e80db00140018d951d8e2cac72f80511ab606bc5968339072239d42c7805f0ba200b2014cb2b1cbe0ce401483d680d32604597405f8b2e3ccc279839701d236a436e4051965a0ce47998d951cea17e4311828d0a86334c6d484f3072e056c0ba4009800e00c46ea80050006365401b8ef100462c0459683911d8e2fbc33d8b2519aa188c0ad85ad01b211540f1809d057600247998b2f1d622604178805101260234211807700bd014600280031b2a33540ad80d9164a188c2d681e308aa027415d8b2d0a0e0c6c1c88e7500d2093c03c805080d300145928eb104a23ccc0018d9519aa056c06c86230b5a078c22a809d05760354596831b07223b1c7a1842300ee012c00b8da90866017c00c802101dd017e15c8b2d0a0e39d45958e5f050605aa028c005000636540ad80d90b5a115404e831b067e0b3c02e8b271a8e0ae40248e5f01e5012e22682ff0235002630e8b2e800f002400280031b2a001c6ad81af165a17ac0188dd5006e3bc458083911cea3b1c33d8b2f1d6218744c0851d1e661b5c0d8807d0b2e36a45938d4706aa05c40c084cd013a078c21982bb0096157c078832700a22c9c4098b2d006236a433d89810a3a12240b68037022e3354669894108520a9c50d8a83074901460288019005a09842838b251656033c07c8405051e2a0c4b7816f00fd01467998f4309e60e5c22283f70b46022c0284009800e2cb4018800500060c6c0118b0107222fbc33d86990d262e342da85c30dae12240d8816d0b2e164c597898105e200244c08b2d0bd6001401b8391003200b40738507164a2cac07c8941080a2a0c0b7823080130a8c049800913021742004c06900ba06440c7833f164e0be405c81030145001e02f8b2f165a19ec2e181b109121b5c2da8693006e00242f580050636008c1c88bef0c3a260420682f10b260424595854309ee084c21d8333059a001c10485d10351017e0ea8b2d0a3a03f45954009801202a41a8404b9b2a2cb402484a919a60e5c283802c809304946ad8355037100de0ce803112e600dc1d28a1b165d00de011800500062fbc01b82f100960c6c0248f3312e600c47788b01165a0e4473a8ec70cf62c9466a80870a0e2cac72f8339075e2ecc1d484b900520f5c758805f165a141c1c88e75000a02343628079164e03ec132864906de03a402784f280bf08542118063030e01c4063850880972cb41d68b2a80932cb4127824d042a2caa01bc023057e2cba018c03100462fbc597898115c6073a018c67b1602012c5958b2d000a17d41c884fd00be0a8c0248003165e122c0598475006e00c40118aff15f62fbc4c081cf05e22b7c5958b2d06d2015c59289411656137c59683ab01c61a8434d869509fa0c6c59785f50546) (ReplayFast.packedGroup 6 0x54095824f011a174c0478075000e001405380d5001e0034271801301be001477880a71baa000c6ca80d5049e030c2d9803316522cbc30e865900fe00440d182bb0636023413d8191164e025404b8075010e04ac0478b2d067239d472f8018800f0d34289809101321bcc07e8005068a2cb428184df0756008c00380a1019a08842bb81688033154407d87770ee601bc1d1820101e5003e5968b2f165218740538dd5010e000c6ca80011b52141c25c8d5b035e003c129824d084a0d3410a865900320a0c0768061013a004420a84ef0521003e0028b2d01aa141c053831b061a0c2419a834500d60064003800f09ea008c050804d00aa0882026c00509be2cb41c88105014208840138451018a13e405b80b4801f001459680d50a0e01ac14180a706360c341a2833509722cbc594861d1baa003c1b8852100c200140018d951ab606bc5968da91652027400884150086176c1b582c9062d003e0028ef1165a0354019800f0a0e01ac14180a706360c240018d950972356c0058b2f165218747588ec704a23d0c7998dd502ce042c0d182bb0099015602a84228047008c00240619de2000c6ca8033001e12e46ad800b165e2ca430e8eb11d8e09447a18f33014e37540d182bb01f20182035c005165a029c06a831b0612000c6ca8033001e12e46ad800b165e2ca430e8eb11d8e09447a18f331baa25cc1d583a917663bc403181670216068c15d803109e6013607c806080632cb41c885070149003e0028b2d0a0e36a40268d4702e2031c5938033165e2ca40538dd501aa000c18d84b902160e446ad852d03460aec7588039001e005c12685230ba60c24035808908a200c44b983ab1766062c06b855f01ba02940414031800a0d1419a852f1b52000c6ca8b271a8e05c425c852d086600cc5978b2d014e375406381a30576141c00c80070062157c06e808309ea11e401184f8814b013c08180a48047194c2eb8022810736a40018d95164e351c0b8852d086600c4594861d1e66020a01cc033165e2ca430e8eb11b52000c6ca8b271a8e05c425c852d0866029c6ea80c70216068c15d8b2d0a0e3ccc10a80190062157c06e80390166020e778832703b6168c23080e680730014596850701aa00e402a853d0246033c04184df09d5042e00280031b2a351c0b880d9165a36a4594809d0022105402c84ef03ee02fa076c005165a085428184f50872046c02585f2809b00145978b29165a187405380d5063605ec021818f0bb6013421180ed16520004129819302c103b6186844107520dc432883df08a5012e00284df0636024c09d80390095028e0518ec681bf001406a84ff0356045400a83b68167172408a404d800a13b4085403380662cbc06f80b30099037e0028b2b014e035418d8311068a2cb41d685cb01be001459580a701aa0c6c1888345165a0eb427680a101d9037e08680ed01430014001831b01bd00ce0028b2b076a137c3518033023202842264119800a029c0a584fa822b00142268051023500ce5958033165900c60538dd5000636545948049095201bc66a80310941021e0438b2e821f1bc40bb410d800a1a4c085c65302a1029e3aa80a6806700140ec80328213132c7784103839a2cc207fc103166103f60e48b3081f714ec59840f9965a39d407a40318f8e00c206bcd950866035c0aa8dbf1b821ba422c82d281eb2cac72f867481e3351c6ca8d5b035e115404e8ec7009219dc1f784a31d6203be1ca80f081db066459640e782b22cba016cd950866055c01640e599aa01260248b2681c303540a240df83ee103c32740dd81e218d437b40bf8bf202fc06dc3d10c3102d62528122803725bc00d808e815700044b7809f1406167c00dc0b50156006a06bc1b5008e19ba05bc4e5026d02be0bc8a908153061c2b340a79652029c0578b2680af172402b40a7800a2cac0218b29000208740548b2f010e0acc1a684210cb2029c2ed807f06e2059c361402f816e000c01740bb817603d2040c003010102e605c8152800f048400340d18002036a018c9410061012e001804a80370004163401980360062004c0090009033e18d80e0811f000404740cd8636162a011c6950045032e0008504818f050459440c38006365406c81af0216356a05ec0010146167a053c5db014d01266a380488177098c0a740038006001205cc003000900460088b30816f26045984037806e2cc2047c08f166100060008b308167070459840af8b4e2cc2056c25b166102a62958b30814f0bcc59840a38b8a2cc204fc5ed1661026e05b8b308133293c598409795b22cc204acadf1661024645b8b30811722e4598408793022cc2042ca51166102060958723036e012a03fc0050006093c362407d803202ea03dc2610a06283a00cc019003a0aba03bcb2501aa07e4283813c80eb001418d8073800a20a44098164803f007c00d83710179017e02f8b2900e622d4598407380e61d24592407380be094c27d81e91655017e594805f00022cc2038c40b03dd01be5938d4700921d2466a402d88be00b2036c59d1661017e5988a0506b22944527857680a302342214047800a2ca45988001165e26046b78d6d06aa2c9c0238277047201440c786e91656010c2ed805f143a01b404681b300d101b659385db031e0c6406682a3084615ac2b4865901b901a6001804d06ae)) (q (ReplayFast.packedGroup 6 0xd640428007164a0264236834d0cb20c6c040810f00d900260028b2d09fa00440078b29043a094c00580e306362cac2fa84df00460eac0048b2d1656004400640098b920e440048b2f0c3a2ca2004c0090d3617dc33983090d420f9c01381fe801300147998253165a2cac1c8810500260a8c0318e751cbe2ca410e8dd5000636540038cd302b603642d68679013a19241288f431b5210cc18d807300523b1c0458091165e2c9404380151d6203bc004865904de36fc254846101a63b3c0f083f1017603dc32586870cd6027c26080990a2500560028b2b00c62cb41c88b29043a37540018d95000e334c0ad80d90b5a19e404e8f43063601cc59289411ab60ce473a80291cbe3b1c1298b2f008e36a419f840f083e0d8402185df1a8e045c02480f102fa3ac433b81bb0cd6128401680b907ee3b3c0f881bd02c500260028b2b002a0014595818d00120a5c211840f09e100560fb84f10236108c0544013800a0e44001831b0042024c1b2833f05aa017403380650ce613e2008c00504a60c6c001808d067e10f4594808b0122002c0718007164a2cb427e83911656137c01183ab00e616bc350869b081e0d8420f85df008a2a3404c8480801f2cbc594809f000e080c592400b965a001400580e30396137c595400b814e0014351800b06f602c4595400b965a2cac0ec86a30181001e5978b290022022c0058087000e1874007825301222cac00986590206144a009c0050006063418d859900f2149404684210a46148428e811b00c601d40948611044604742ef856306fa026c1c98b2d042a0aa2008c007165218742cc818d010e00041a683590cb210842b38b2a801f2ca430e818d010e000404f801b16560d34210800e8017001c00580871652000430e80ab013e1084595834d031a003e2cc86590acd002e0028da90006365400385f1078e002c6ad81af082a2ca4007801103ce0aec5968b2700262cac00a8eb101f203741d58f331a8e05c42968433010e029c6ea84a908c2039c0f081db00e20fa41fb811719aa02b429b857501a21bcc32c82530722099429280510305005600280070b322cb41d58023031a140c06a808716521a8c0e385eb0a3a007c053805f03ae159c2e9812b0cb2193419a83450a261344379822100b614fa009c61d1651003e0028007001e2cb40808189010e2ca40008013069a094c10e8015000a000c18d8b2b0192137c02180230756046c089841e802b001406a83450d360c1a009c005000e003c59681010cb201fc064811a801f09340e28126801b001406d843906d1002e5968007010e2ca400085f9001610940cd400b80162cb42fc8005165a00fc02881d1089e00ec0e9400b800e2ca40438b2d019610842fc819a800f2cac596800700b22cbc043800b03ee0034009800f14360e92009c00b000e2cb428183ab01d500360028b2d000e01dc283800c801f001459680871652023c09580be801b001400e800706820354029400b800a001c0708b2c800f3ac459580a71baa00cc0018b29001a00446ca8d5b001606bc0238d4702e2133433c81e705762cbc04385e904a23d0c7998e75165a03d406e800712e60eac77883270266168c073846100de03ea003c0051656029c6ea8da9000636540238d5b001a351c0b884cd086600cc5938813165a2cbc0438b29000e1184024806f095233542778a1b015a01ec047807d055e177c0574007800a2cbc0198003165200340088d951ab6002c0d780471a8e05c4266867903ce0aec73a8b2d01ea03745958007010e17a41288f431e66039c0f081330b4601c477883e90bea137c0078971015625bc0478421006e04ac32c804b03ee142427886b4801f00145968b2f0b463bc42fa80a71baa00340018d951b52003c0158641072e11741fb8687022e3b3c66a82031d8d003e59585a31de22cb428180a71baa00cc0068b2710262cbc04380031b2a36a454882b10bbe0264042807d08ba13bc34383f7143615dc767811714263b1c5178cd4800f397c0198b2d071a005c00a80a71baa36a40018b29001a00446ca8d5b001606bc0238d4702e2133433c81e7057610cc5978087000e17a473a8b2b06720dc41d48369021210e400781f709de12a401c80f2801f00145968339014e37540198003165200340088d951ab6002c0d780471a8e05c4266867903ce0aec5938813165e021c2f48e750c4e0c142ef8295020e2a44042809f017a03fc07280f2801b003400784cf000d003e0068973165e003c0028b29010e17a40c7831b0002040c017851303f6048c32c85171655003e002800d12e62cbc0438007031e2cb406a831b029200f40278a1b0a0e0e940fd81a505da081c242803500610036002800d001e07e400c800500262cb4088804080330014007800d014e3754778803316522cbc04385e90006063c6ca8d5b035e002c7998e75165a0c6c0008da902460e5c22e802f082a02740d182bb1656397c19c86491d6203a405180fc80270014596804f16522cbc04380d5000201a450d8099010a040c07f80fd0aee027c16d807b0481003e0028b2f1652021c2f48b2d0932003c2cb8025165500365968013000e1a6c34a800c80270014596849901921132007c005010e2ca4000842108460234034400d800a2cac02184df0142107a003cb2b000a2cbc06a808716520004053800f001a) (q (ReplayFast.packedGroup 1 0x41d28b2f165202b40474001965600140008b290012001c5928b2f02520342000cb290002021c004834d0cb2000c2e48057000a2ca400080870012) (ReplayFast.packedGroup 0 0x165e286c0038b25010e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840080050000000800020000000000400a0009000000860000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840080050000000800020000000000400a0009000000860000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840080050000000800020000000000400a0009000000860000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 59, 84, 87, 101, 103, 114, 157, 175, 204, 206, 219, 230, 235, 250] 0x4000840080050000000800020000000000400a0009000000860000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j8.mp hpred)
