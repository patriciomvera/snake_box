import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x159eac556)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3346588d)) (.fork (leaf 0xf21dc39837) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722a453889) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1528f4)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1be2844f89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b635469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1656c3584)) (leaf 0x1822f45689d)) (.fork (leaf 0xee1a433847) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021fc3d86f) (leaf 0x122894))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1da2f45682d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x63e)) (leaf 0x1d234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1822844f821) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a228448889) (leaf 0x129822))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 48 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 51 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(finish h)⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1606b9296)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842c821) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2744d893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x15687c)) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3646a895)) (.fork (leaf 0x15e27c4888f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e22c456891) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14f8ee)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21e434867) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e234467851)) (.fork (leaf 0x14624c41803) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2c45782f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2023e460881)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 50 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15d6b3564)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a3144684d)) (.fork (leaf 0x1021e43a869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1548f8)) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea394718a5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x112a23)) (.fork (leaf 0x1e22c4578a9) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1696cb29a)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e2344678cd)) (.fork (leaf 0x2022043f861) (leaf 0x123896))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1e638c69873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x107145) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c629451883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16626c49883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2d452895) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 49 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1626bd578)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x19e32c6388f)) (.fork (leaf 0x1f61ec3985b) (leaf 0x121812))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18ff1862e)) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1762d459833) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x173ee02a0)) (leaf 0x19631461883)) (.fork (leaf 0x1d61ec3686b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233448851)) (.fork (leaf 0x1922a444809) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1121cb)) (.fork (leaf 0xfa1d439855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23646b899)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x4e01c)) (.fork (leaf 0x16e29c4b837) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 50 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14a864)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da374688cd)) (.fork (leaf 0xee1cc33837) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1722c454889) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1538f6)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10f1e3)) (.fork (leaf 0x17e2844f81f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2744688b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1686c929a)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xee19c23827) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ba2744d88d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3785f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b633c668cb)) (.fork (leaf 0xea1cc31853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c22844e891) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be35c698c7)) (.fork (leaf 0x13625449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x10d1b3) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 52 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1616bb574)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31843) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1762744d893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x15787e)) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3746a895)) (.fork (leaf 0x19e27c4788b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x150870)) (leaf 0x2023045e8a1)) (.fork (leaf 0x104169) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023846f8d1)) (.fork (leaf 0x17a2744a81d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1c234466891)) (.fork (leaf 0x15224444809) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2744c895) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x5)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 50 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x15e6b5568)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x10915f) (leaf 0x19222424809))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1722844c889) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1ec3985b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2b45582b) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1558fa)) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1da1b42682d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17e27c4781f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc48831) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x16bed029c)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433829) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744a81d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c64851)) (.fork (leaf 0x20220430841) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xb6565234))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1662ac51883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023fc70881)) (.fork (leaf 0x1722dc598a7) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1646c1580)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10a163) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6384f)) (.fork (leaf 0x102a03) (leaf 0xce595242))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2c45682d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2b9)) (leaf 0x1a232462889)) (.fork (leaf 0x1021c437869) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4c821) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14224446889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762dc59893) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x176ee65ca)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ec3786b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ae35469893)) (.fork (leaf 0x15623c45883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a23346584d)) (.fork (leaf 0xf21d42a835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b235464859)) (.fork (leaf 0x1ae2644b893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x72064)) (.fork (leaf 0x1722dc5a899) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 51 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(start h 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 56 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15aeae292)) (leaf 0x1822e45a839)) (.fork (leaf 0xc217c2d84f) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1622a452889) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17aeee2a4)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e63ac71863)) (.fork (leaf 0x17e2844f897) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e635469893)) (.fork (leaf 0x15a2444688b) (leaf 0x12689c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x165ec4586)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde19c31827) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021fc3d83f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1131e9)) (.fork (leaf 0x1c22844e899) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c63897)) (.fork (leaf 0x340580a012223846010) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x10ea1b)) (.fork (leaf 0x1e62cc49833) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 51 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [73, 121, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x160eba572)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17627c4e89b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de344678cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x120890))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1762bc558a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1887092ac)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3646a895)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x16fed829e)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433829) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c2344668c9)) (.fork (leaf 0x18628c41803) (leaf 0x124898))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa25449815) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2023c460881)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 50 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 61 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15deb4566)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x10415f) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1722644a889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021e42c839) (leaf 0x11f88e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3945686d)) (.fork (leaf 0x15e2b45588b) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x181efc2a8)) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b42682d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1161f7)) (.fork (leaf 0x1822c457891) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14e86c)) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2844e895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233c66851)) (.fork (leaf 0x20220438861) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e61ec39853) (leaf 0xb5563234))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16629c51883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a62cc49883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 49 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14c8e8)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31823) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c23746689d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1f61ec3583b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2b45582d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2b5)) (leaf 0x1b232463889)) (.fork (leaf 0x108a0f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a472869)) (.fork (leaf 0x1822844f899) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224447889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63cc758db)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1518f2)) (leaf 0x1c631461883)) (.fork (leaf 0x1d61b43582b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623445883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba344668cb)) (.fork (leaf 0xea1cc2a835) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1b235c4c859)) (.fork (leaf 0x10e195) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x6704e)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 2 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15ceb2294)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1be17c2d84f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1422644b889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe1dc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e6f52a6)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d2394718c5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b44688b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc56831) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x168eca29a)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc69873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61d439853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14e29451883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee35c63897)) (.fork (leaf 0x1a625449883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d459835) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 49 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x161ebc576)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c31843) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1762744d88b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3446788f)) (.fork (leaf 0xf61cc3583b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x114a27)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x18bf102ae)) (leaf 0x1101c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14227c4e891) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1aa3144a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x172ede2a0)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e234466891)) (.fork (leaf 0x15226444809) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xf21d439855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 62 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 55 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15eeb656a)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842f85d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b22e44c889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1d62b4558a3) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1857032aa)) (leaf 0x1111c5)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea35469895)) (.fork (leaf 0x15e2444788b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x16ced229c)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21a433849) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c234467851)) (.fork (leaf 0x14622c41803) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2c45788f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11b806))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023f470881)) (.fork (leaf 0x1722dc59837) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 60 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x164ec2582)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c31847) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43d875) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2bd)) (leaf 0x1d232462889)) (.fork (leaf 0x1021c436869) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239464869)) (.fork (leaf 0x1c22844f891) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b235c69897)) (.fork (leaf 0x1a224446889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1776e75cc)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e6394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b6354698c3)) (.fork (leaf 0x19626c45883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ea1d42a835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15229c52889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x79072)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(start h 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 56 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15a6ad292)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21dc33837) (leaf 0x11e80c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22a453889) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a6ed2a4)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x14227c4b88f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x13a2444688b) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x165ec4298)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c23827) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17a2744d895) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021fc3d85f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xee1d439853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1101e9)) (.fork (leaf 0x1c22844f821) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1a22c448889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 51 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x160eba296)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x10218428821) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d88b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x120810))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d62b45588b) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1568fc)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235462895)) (.fork (leaf 0x19e27c4888f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x16f6d729e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x17a2844e81d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233c48851)) (.fork (leaf 0x18624c41803) (leaf 0x124818))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12b826))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c470881)) (.fork (leaf 0x1722dc53837) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 54 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15deb4294)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x12222408809))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1422644a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021e43a859) (leaf 0x11f80e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3946686d)) (.fork (leaf 0x1762bc568ab) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1816fb2a8)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e26c4781f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1141f7)) (.fork (leaf 0x1622bc54831) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1696cb594)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744a88d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c66891)) (.fork (leaf 0x2022043e841) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1622bc5388f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15629c51883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1a626c49883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2d44a835) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 49 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14c868)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac31843) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c23746a89d)) (.fork (leaf 0x17627c4d893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x19e32c6384f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62ec5588b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2b3)) (leaf 0x1a232463889)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x151872)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61b43584b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x11e23445883) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1de2fc5782f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a2334658c5)) (.fork (leaf 0xfa1d439835) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ca2b452825) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23646b859)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6604c)) (.fork (leaf 0x1ee2dc53837) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(start h 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14a8e4)) (leaf 0x1722d44c839)) (.fork (leaf 0xbe16c2781f) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13225c4a889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d22c454889) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17def42a6)) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b43582d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1be2844f81f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2744688b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e22c4578ad) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1686c9590)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13a26c4681d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc3783f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e61d439863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227448821) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625449883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 52 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x161ebc296)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b62744d893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6388f)) (.fork (leaf 0xf61cc3585b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1578fe)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14227c4e899) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0x128820))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1508f0)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61bc3686b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1c234466851)) (.fork (leaf 0x19224444809) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x85)) (.fork (leaf 0x1ee2dc59837) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15eeb6294)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10aa13) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b22844c889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1ec3983b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1762b4558a3) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x184f022aa)) (leaf 0x10f1c5)) (.fork (leaf 0xe21bc35867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1aa34c62895)) (.fork (leaf 0x13e2444788b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c4568a9) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16c6d129c)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be35c6789f)) (.fork (leaf 0x17a2844e88d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61cc31833) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c62cc51883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16a2644a893) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x164ec2298)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xde1a433863) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c6388f)) (.fork (leaf 0x104a07) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1da2c45688d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2bb)) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437851) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a472869)) (.fork (leaf 0x1822844f891) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16224446889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1776e72a2)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d639471863)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ae35469853)) (.fork (leaf 0x15626c45883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1d42a835) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x73066)) (.fork (leaf 0x1722dc5a839) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(start h 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 56 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15b6af292)) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2d81f) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc39837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d22a452889) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x153876)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1be2844f88f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2444688b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14d86a)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xce18c23827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1161e9)) (.fork (leaf 0x1422744c821) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3646b897)) (.fork (leaf 0x12e25449883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x110a1f)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1616bb296)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x188f0a2ac)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1de1bc35867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba35462855)) (.fork (leaf 0x15e27c4788b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e2d459893) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1706d929e)) (leaf 0x2023045e8b1)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x116a2b)) (.fork (leaf 0x13a2544681d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233464851)) (.fork (leaf 0x13224444809) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16a2744c895) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x20238460881)) (.fork (leaf 0x16e2cc53837) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 61 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15e6b5294)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10815f) (leaf 0x15222414809))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1ec3986b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15587a)) (leaf 0x1ca35462845)) (.fork (leaf 0xfa1b42682d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x15a2744680d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1e22c457891) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x14e8ec)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a433849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e895) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c2344678c9)) (.fork (leaf 0x20220438841) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622bc5382f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0xe618c29833) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c629c51883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1646c1298)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1622b45288d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2b7)) (leaf 0x1d232463889)) (.fork (leaf 0x10a16f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f899) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1762dc598a3) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x176ee62a2)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d6394718c3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19623445883) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a23346588d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2a4538a3) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23646a899)) (.fork (leaf 0x13e2644b893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x6a054)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(start h 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 56 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15d6b3294)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f636c6985b)) (.fork (leaf 0x1722644b889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3346284d)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x154878)) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d2394718a5)) (.fork (leaf 0x17e27c4d897) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e635c698c3)) (.fork (leaf 0x15a2744888d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1822c4578a9) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x168eca592)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2744d81d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x123816))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e3346584b)) (.fork (leaf 0xee1cc31853) (leaf 0x11a804))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16629451883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 49 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1626bd296)) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619c31823) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1b62744d88b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de3446788f)) (.fork (leaf 0xf61cc2d83b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x18c7112ae)) (leaf 0x1151c7)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844f89d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15e27c4780f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1736df2a0)) (leaf 0x18e31461883)) (.fork (leaf 0x1d61b435863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ba2744681d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e234466851)) (.fork (leaf 0x19226444809) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1de2bc5382f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x10f1cb)) (.fork (leaf 0xf21d439835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a815) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x87)) (.fork (leaf 0x17e2dc4b837) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14b8e6)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1021842f821) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c23746d89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762b45588b) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x185703604)) (leaf 0x19e324638c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19e2444788b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c456891) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14f86e)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf21a433829) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422744681d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234467891)) (.fork (leaf 0x18622c41803) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023e470881)) (.fork (leaf 0x17e2e45b897) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 60 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1656c3298)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c31827) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4784f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x122814))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17a2b45282d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2bf)) (leaf 0x1b234464889)) (.fork (leaf 0x1021c434851) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239454869)) (.fork (leaf 0x14227c48821) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x16228448889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x152874)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e6394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1962ac45883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21dc39867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622a453889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x2102202402803004)) (.fork (leaf 0x1822e45b839) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 51 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7e3a380fb0e890476065811d02850b2e5f88a3905960b1c15e411d97e60474090891485bb228c4eb42db89ea139208ec0cb02390b663c3878b18110b4e5f98917195a24520bad08f02ea4242168cc6907bd0b362d682cc859f1a74645869e859b216c312869c857b0af45f842cb97e220dc31286748593072c13142c790960b0e0de8264857f1ddc64b8778854f0a9c5f942bd8cea322c33942bb948628ac1ed429590960a5215cc745192e1d0a15bc8a51281047608e8142856b04c40a142b3928632b44a042af96121c5c59288cb15dd0ab63798bf8854f231c4438916854709e40de8268854305ac372871d0db90a560d8826c852320fc4228c088517254c4a68142850b19e45f84283884e09ce28484de84b3277c12c426187e60f6412fc391072604f212dc23b136a09664f1814284ab19f45f8425395921dea128c50901460882075c0e901d60502127cc510fa909365c084e6849725d44bc813e847f08ac61d8226847b0fcc5f8423b936204744da423987120e1409e421f97e20ff404380cc843b14245fd421b871e0e3409e421986b60d840a04217a16243020cfc19f1dcd08560cf8ee48427067c7714211833e3b82107c19f1dbd06060c08dfc841b06046fd420b830237e2103c1811bed08160c08df4831b06346f74203831a37b20fcc18d1bd507de0c68de883e706346f3418f831e37320f7c18f1b9507b60c78dc883c7063c6e341dd831e37120edc00b1b7906660cc8d6c83b306646b541d7833235a20eac1991acd02960528d468327064c69b41cd832634d20cac1951a51061e0ca8d26830734640c181871a15070e0c18d06814f2fb405341bb912e2fe20dcc3eb07b106b63c08c810efd06a65f880490199069e3c286eb0e95069635d86bd1811068e02d813c833f3b6c0008edc833b021c03e419b8e9631e43a441979a7e35042f7418f9b8205ac6e1418d9bc63794097c12f17f506266e78c371ba106166ff87191c0106066f8816f1be505fe6d68dab1b0630c46c2400b9ae2002c0c581991b4e05fc6ae8d6d1afa002c0cc80a51b4e05fc6d48d911b26360c6c28d791ad6066c6ac417f9b32353c6178d50801706740cf81991ade062c6b081971a9a064c69e818f030206140c4818d02fe002c85f90bd1999002e0058cda82ff05fc674418d831a33ca0c4c1891a0106160c28d1083030604690418f831e34ba0cfcd711b0106760cc818b014a36546cb8d831b0a35c46be8d6d1abe066e6a38d3f185235020c1c18319ea051467b4183830633e20cccd6302da35920c5c0a5032e352a052c1990336062c0c381831a36347468a8d091a16341467c80a519ed066e0ca8d2a8333064c69c4197832e06540c78d2c832f064c69d41959a46000c69241939a6205a4699418f8302062c68f4181830a060468741858312061467f4189831a0624678418d831a063c85e90bb1995063e0058cd8831b05fc673418b8302061c6864181830a060467e41858312061467741898312062c85d90b91991062e0058cd6831305fc67241878302060c67d4181830a06046764185830a061c85c90b7198d061e0058cd4830b05fc6714183830233ac0c18185216a42cc6614185801633420c1c17f19bd06060c08183216e42d466241838016334a0c0cce102ff2fb466e400b97d2333a004c00918ee002a0bbc00918ea002a0bac00918e6002a0b9c00918e2002a0b8c00918d6002a003c00918aa002a002c0051832001a0b7c005182e001a0b6c005182a001a001c0051826001a000c0011822000a0b5c001181e000a0b4c001181a000a0a2c0011816000a0a1cbef17d630120a0cbed17d2300a09fcbeb17de300209ecbe917da2ffa09dcbcf001504e65e5800a826f2e6c005413594de002a099ca6d001504c64618006824723040034121917e001a08fc8bd000d047645d8006823722dc0034119916a001a08bc8b3000d043e4588006821b21f4001410b90e6000a084c86f0005041e435800a820b21a400541038e16001a080c709000d03fe383800681f71c1400340f98e06001a07ac6ff000d03ce36b800281cf1b5400140e38d9e000a06fc6cd0005037630d800681b7186400340cb8c2e001a064c613000d031e3088006818b183c00340c38c1a001a060c60b000d02fe2e68002817b170c00340bb8b82001a05cc5bf000d02de2de8006816b16ec00340b38b72001a058c5b5000d02be2d98006815b16c400340a98aee000a052c5730005027600385710009026e003856f00090266003856d0009025e003856b0009025600385690009023e00385670009023600185650001022600185630001020e001856100010206001855f000101ee001855d000101de001855b000101d62a6800880e7152c00440718a920022037c511001101b625d800880d712e40044069883a0022033c2e10009019615e800080c7050c002405f8272001202ec1370009016e087800080ab0434000405382120002026c0b30009012e0588004808301ec000402f80ee0012016c06f000900ae0368004805300bc000402780560002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8440e683b11d8907361ce8ed28387070c10581951bb207e20e1c1851c0d065e0cb820703ee078c6ea4197830a38120c3c1d5070a065c0e6818703860e7a227c59700922fc2226cfcf07ea3f321b8c3a1026a04fc2d48370827714245fd412782d2028c09d411182d6056c093811087730fbc1dc444b82d217742eb407d82d2021403e437f8f120dfa224c169014601f2223c1c7053214cc0b2826e888b05141b8431382d60c4a221ca4f14ba0f7a220c16b02b204a4088403997e218a401c428385062ff221ecbf10cee321412a40a784ca3104134404180821824053443b8bd605b440489fb0c3d10e65fe84e718d2138a21bc4e717f910d626f8bfc8867112c5fd400180022202214caa717f1109600288c482ef05dc29f40d181a22fc2211c67517e110860b6861e85830004160441f800617120b8c17114e5107648f8bf2883324745f9441782d6044220ac16900f903360668bf0819f033c5f840d381a62fc2194c32917e500c60a28030882711345fd441188aa2fea206c45317f5100e2288bfa80f3000c03c42b182d61b72003c00705610cc61988bf2865f0cbc5f9432b86562fca200caa917f10ffe5558bf887db2ab45fc43e5922e2fca1f0c17717a10f5648d8bf2801300245eb43d395462fe21e8c4e117f90f360b485d6879300242a741ed88ae117460341d78e2e2c243a44049809216645f9419583da075c6da8db71b5a36ac0bf819503ae36d46d586b31b5906565f880f11b3236746c48d710329075e0eb83c9079a075c6b881951b1635cc0ea8385032e07340c3839f0386340c60f8d04879b075c6c28d891ae206521e4cd831b1235c40ca43c783620f1614c826e806f3e8c01b8fa4878738cc3c68e348783051446685ab0b010e7e1cf8d1687170e2c84243bf8716420a0ebc1d71b45065e0cb8d42870b0e146a943bd912628ec4d843bb92322fca1dcc3f307f22fcc44989b886c73d4c1b18f54876f3a143fd8e86876b3e8c4f28fa48767216c2d08780835f1e640d78143000a05021d8cec1053a3afa1d7ce931d2a3a147438e7918a639c21d6cf5312aa3d52196c32d17e50eae0668bf0847b04b422941a9847a06a21d4cb0306f50e9e297826e874b0f7462d83d6874725ec139c27317f903565f880d5183a03421d0c71d0e4604fa19fc27d04c90b9e1738bfc83b70554132418f8e621ccc09f418d889e2fea0c5c1450b0106263968727027d06061a5833f07ad02964c0897d027d002e0c483a1030206340c98de1031e002c6b880a51af2076c0bf8d8c8017076c0bf818b1b2236940058dbe8743061470541899c3e38741d081891c190e860c98ddd040608340f7c1851c11064e0f783a103ae36940c9818b1b250e866dd81d71b4236646dc8dad186636aa0ebc1931b1e35c40cac1831ae9064e0c180a51af5060e0eb83a10746064c0ca839f03050e8e0cb8d4487430e146aa439f9a2a16bc689439d9d9a001c767439b9e16001478643999e320e6478c82ff1e350e665f988cf1e350e5e7ee8a611fbd0e3e5fc9055162a415a1c5d081066e41fa0ecd0a102ee428a0ccd0a9001242aa0c5c0a51afe06641c2818b1ab902960ec838b032e02921c5c3851ab1065e69f819717e2024c6a043899dfa22a477f43859a9e18246a84381828605b40a0437f8b1e1d32087cbf90236043c551437d946e28c4604437792ae0dda1bdcaf319662bb21bbc95b02850dd65818af086e70d141b543718c4616242c0436f825e18243f8822086db232c5808af086d7238447383d886d340cc22d903486cf1dec1ab80bd02850d965fc8aa919522aaa06ec0c701ba1a7a1abc77701ea1dea1aac38306f205020ffc12503fd0d4e5768c9b15e90d462728bfc869f18ec1a6c85b0d390d1e53b8a79027d0d1646583f317e50cde27b8bfc86671a8406183278d5a050a191c40b07b50c860d981b502790c760758043019d0c6e29983da863312242468c06862f19ec5f842e3906e034216fc0eb0282010c06b42cb838e0594299829904c50af60958220827706d403e4113846206cc0898200826b237c472813e820b04d4082813b18110aee245848f180d0a9e4da8ca9136d030e35080c30d390a565528bf883ff08c411441fb8442089c02e811d84660502086c9f913fa050a05fc1fb184e07fa01cc5e10ce9009e013852f17f900de4fa89ef028500d671c8e4e80673a1411b8e86804f00cc01c80bf004e2fc401b8bf30576009401a8295057a000c0a28b09054d04264ec8c8713a502fe01a803717e600cc5f88039000600940a28bfd16120b1c05f871705bd02fe5308bf317fa2c245f88a390596047416382b90212042c09f8603017e0b8c4eb410b8dce2fe2084c11d17e6042c4698917110604240a180c113ad042e5f9810b021a245a18ac9d91912275a189c6e70db905ce834817320d50a5641b884b052a0c3e6278264856b031c15a430d852e0b22163c837058d0c2e0a1888d13710a9e1698bf30bd21784153888d0616050c09f87850e221d22185c2d317e617a42f082a7111a04fc36f8142860b0f6c63283d686033ddc7c542f79fd605c47f642eda1160bb2177cc6709cd0b8e17185d9028505d60ba909485db05d484942eb91aa245a174c85b10ca0b22173c4e9189a137a170c2e10d450b961338c4b04c50b8e5f9810f022e2452170cc7f0d49)) (q (ReplayFast.packedGroup 6 0x6ec2f689b08b7732144dc45b98286168c19945b7964a16b40c484e28b6b129424345b396262fe22d8cb110de20ae22cecb250b5a250216bc2d70581166601f80308b2f181c167456f8d6e1ad46044419819215ba1eacbf305160f540a141978f0a1be40d6409f8832107203fc09f00fd02ce14b80b2818b031406d869e83071e140a140c98192030434f417f830605fc0cb459180921654066458b9e623d1a2c3d033157e40d2015c0d1005603320d0ce33034238d22a5c9530a9516065fd818d18b210322bfc5ad14b6138c2bec9e30bfa27522bdd013204d156e2ad87488af33974732457792a61532086cfa3021a3e92063c0c7018226d2184c9b9019626c2181c893160203fa0e4c309060604f20e3c1c7039204f22bac9451956251a2b9c5a3128915c67e68a3b1f9d0ad615a89b8883331f420c456f81ba26d22b6c5e3027d03f62f885ed019903de6d68dab01ee03f40a0456b868e0db22b4cf9b1f6101fe03f84148acf3ba40dd8eea8167057c13140ad816602b434f45658abe09644ea456385320b222b0c28b0286228c4a4455f991217fc2a1455d87de0f621eac88f07a902d63a280b50e95075e0eb855b991e1d1a2acd02b207d155e25e839702ea0efc0f782ed04191556452888914ee00022a9c7f9028515461ee8c5f07b1153e7328e788a97152c655854e8a9b2fcc2c9854c8a9f169459289468a9b2c241ddc3bb194a0f522a5c5a5164a25122a4c5e3079904c609889d68a8f17ac4dd45458b1a04fa2a0ca5b0a81150e12c8143114627622a0c6070b5a1a7207fc29501fe0fb229fc263187a09a229ec587031514ee3538c870d4114e61f280b708390c2e12d82590bd60c2a293c259028622344db45218d5617f4351451f89ea0f4228ec89316fe26c228bcbf30b2a2c441f24507906e141a1decb7f077914565f98491008e0ca2113c2251872089a27cc13f09f2062a289c6ef157e0f4a288c1cb0991141e38988288a072ff419b81b706a113f62fd86ab0d5113ee2c5818a89f31ca4392813e89ef054409e44e9910a227c00044e7963e1e2c3bd44e5852e09ba271c941128a045c1b344e18e3e1c6c09f44df8b1a062a218cbfd08622fea26ec29d0c121a72094c1150252105a26dc893098113665f885e90d560a1226acbf907da0ffc44786ef0285047e1ff811f0529134e41887211051044609e8321022113462f78bf0899b1c845818af6899710bc216813c89930a5c13e814904dd0ea639083a8898f18cc1e644c5914a0002260ca21136112fe807902888df403c81142119ffe3f4c10844699f523ef2233cf7f1f3111767bf8f9288af3d647b741cd839a3d0a22acf2d1e850e767968f4887330e741cc44539d163a7a228ce8b1d49106e10d8e748763398473a439f9cc239ea102c2051c9d06160c28e2a87373844715438f830a38921c4ce111c49083e0fb83b11eb507de0e6839b1e8907361c481cd03ee083c778438987123cba0e6c383039a117475b43838702115c750438186f2115474643798436114c73b421b84361144731421b840a0e7c728420583e6081471d41f3830a07cc713419d82d2004c10d819c830b07740c28e12863b007400d831d17e106be1c1895912c60de41c041ab8f2606ac0d74217965a2b12055c41b0155060e0c1846e832f060c6ce8197071e36ca0eec18303ba085c6cf438b88ce0e2a0b9c17308d112f62338468897740bc82244b9a062410a25ad02f208512c6803901c8957401c80d44a99f920852253cfa11f69127e7cf8fb4893b3ddc7c6449b9e9e3d9224ccf511ec9123e7a88f668917082c79c419f9d56067a242cead033d120e7418e9688ff3a0474b44759d063a62239ce591cd9002e0058e4688e3002c722446f9b3a07720c1c46f030635da237cd731b15066684c8198841b425c0cc4203a13242720f7d0972139064e0c98e2e8387064c716400b8326002c7184195838638520c9c46f03de083410181950326377a237c1c31c3511b60e18e168333426c0cc4175a11a05d21c5d07d071511a683d838a877f41dc1df4173a0a605ca233d05102e50e168278384872f41341c242159fb60852109cfd904250bde7eb82f7072e3f9217bc2f71fe50ec67a0839b87123caa105cef90415081e77a820683f33bcc0fc43999dde07da1c4c20f07320e6c77683891e010e6e1cd8f0e87330e6478e419f9d7a067a0f1cebb03c5075675c81d4873b3ad40e6420f88ba083c1ce8eb307623b0a1cec39d1da1117674e84579d12115673984539cbe1146726839f9c6e081671181f3830a383a0eecdb1032d06161c78185040a07cc6e98daf03b906160c28e02871f366c10bcd731b0d061e682818683b3340c0c34199842e06640ec90a6833306648574217842e0e3c0ec90a4871f0664856417382e6419c1c7905c82e705cc8384385870a41941c7905a870b05cc8374215842a0e5c7f4421585ee3fda109c213072e3f9a109c2f71fe9084610883971fc5084617b8ff08417082c10883891e1108461cd8f1684170e647924207840e082c1c48f0684170e6c78a420787323c8a0fcc1f9040e0e24782420787363c4a0fcc3991e4107de0fb81f907123c0a0fcc39b1e2107de1cc8f1e833f067c0fb83b11d9507de1ce8ed883c708540f183b11d91078e1ce8ed683ab084c0ea83b11d8d07561ce8ed4839b) (q (ReplayFast.packedGroup 6 0x26c29345438afa150a381c5a50f121dea380c92706cd1bfe0c186f1033518fe231863e8d83022c06b405f80be1042322c6030d390c36322825a846b277c36041fb814207ea117c235045e301a0b0c16106191bf62fc844a8def08c4092863c8deb0a7442b82a28d0f2fc4074868689b32c0c5fc431797e20c5c63c84d88a4b3ac41468eae832714940c986f31c51064e0c98e408de738cc71a8c471c4113ee31684fa8abb14ac1c3855c8ddf09dc0aa83c68dd71ae435f8142885706cc21584168dc720c425446e197f210a465383fe8dbf18cc31b813e8dbb17841e646db939e32dc4e846d995ea326457546d78a66057c13746d584fa099a187c29d0b5a1dea133c30f04cd1b4e4da86110da30fd45f946cf83121dda272c1b109c902c62c780b08d9b1e14376874a8d83224424540b18162183a222c0810889165e09a865a8acf06ec19844b184f2099218bcbf10bd21aac18b448394b6165a222c3a10889091e74282471d0d11d624184751d0a3a1c73e8c531ce110060e585f0826f0a5409b840089570cdc1624215842a12c20fcc215095507560ea81f8832b065472045258326390a258c52509610bde292901884170bdc7d48fc2840f081c2b3820b1e7519de1038f368c6b081c79a42f785ee18d2109cfc704250a36146884b17e118561a386c08113022433b45558a6609e40af84e48a23025430a44c791a61552230c52f0a21051e3d685e3098d04a60a38128847b2fec284823c833b00340ce40ef885a03ba1e0c58d07810da6819903506d211821ddc3bb17e51b2e298833706a10e6e236839a8d8f23ac474813e85830b0409e46c591262fca361cfc5042509ee2d6877684e309ec1388c068d8304fc0c486fb0f4a0ac235ec595089e0ca235dc58909510ac637482b08d5f1abc2ce46b597fa14bc1a846af914a16da34dc7890ef91a6614c823e8d2b2df41f04693853a14fa0fec27903f910365fc840d09521c8c1a34691881a2fe22c1c58303151a3e20583e28d1b113c3a245179126145a226c44d09551a2e7948f308d0f2fc404580d488df40f480f846e8d0b3eb4341c6351f820bda340c0210032047405082268cff2ad481a41fb8042006414c81fa8cfb2fc41428c79062d060e3c481828cf71ee43db813e8cf3040c0a14677868e222c0004675875a2fca234cf5318c63d52108c469042119ce52a86718b5a2512336ca550d39198e0a78153027910363788b0305290bfe17f88cf17e50e362ca884b0e8903c65f88d8501e10476118811c85e30e1c27a84ea80cf10cc033840c85af1e1437c877e858b2ff428481b7087107b64c3898b027d03be1c682c505e20b5a076c0ed01de07b40754661806204f232dc5ab0e2a195e2c4818a88c3118460343c18e2a0f020c8c1150321195674286131d0d19465f9832d18ae0caa326c525202d192e2e68bfb0c8f04ac2c046458bd2050a321cbfb094a1032231c46317f5190604880930981134615683d287db0fb45fc40938126134231fc5cd000605021f6c42919220fb231ec229185a0892003c0ed000d18e6389874a8bb73cf47ae8f5f075a3ca422a441d883a14e40908142809b033402680ce864f1aac19345bb825e06322b8c5ad0d41155e07680ef180d12a63788b030e8903c60bf81dd01e23662245c5bb136507660ec8556871707641c5444d889a12a2108c5db089a084217bc44d05ed11b62b8846c8733159c1cc41f98ace07e2103c567040d070e2b3848a832b15c40e141878ae206520c2c1870ae206120c9c571032507de2b88567030e07da0e6c1870ae2159c0e6441b8ae2061c20d43798ae2061c1bc420f830e15c42b3820f1edd0e3e0c38571071d0e0e2b8818707050e060c3857107023a7a102c571030e08120f9c571030e07ca0eec571030e07720bfc571030e05fa10dc571030e086c73d4473801611ca25ec1d9097905ce0ec8172870b07641c2439783b20e5a258c5db096112ae2ed84aa842711341094215889a3f2c10a46358bb6400a292c5db20091286314862d027d0aa628684a1081e0aa429283c8882f04ac20b461f82b2057409e461d97e20fcc015461b825a08a230cc16502ce04f230bc0331d25185604b85a1066518361bf858f0f121832309c80b100e050a308c9b3194a26d2307c74d0c1b32443a341af9ea606bc7aa460b97e20fcc01e80cc8c032fc413c80d485f30be417e813c8bf7053c19f45f79b5a1acc6d5426b82be0a5c13545f59122050a2f9d0330b9a40d22f8c29904d10d7e0c3857103e60f0c01a435d86ba0d7c60345ef949e2862069cbf1019e309c06945858b3616140c545e7811608cc10045e586c63d1c7938f30814f09e429780a68bbf232c57845d588ca2fea238c88b0529002e2b884710bbe38840d085d50015177e0e1800a8343068470645db9ff210c47fd45719b9e0ab46e841d9964a41820c3c187089e0762226c44d0ae22fca2ebca3f17e117560ca81928ba718d430083cc8ba305542e7c4a3090d137e2d384de80a3014401380308b9b2afc55e81428b9704fc0c485ca8a27144c5fc45cb8c72169c0c540f19b5a03c46d545c997f22fcc447841d02460f4a2e3c6350c7204fa0ebc7890e2e075a2e2c03b0061170e05880b90d3d170635180af0d3904c608d813089ab2fe45f9814309aa223c091841c8b7f1abc3588c088b7b) (ReplayFast.packedGroup 6 0x1f4626582c484631bdc11847cf831e0d1c57947cd9c7a1e723e5caef197a2baa3e4c115082d174e2f185d28f8f3d743d047c582de1baa0eace8f03a91f0e1c480348f4f07040e2813c8ba71e9c2e941d59e8e3a8c0ea8f308f8305a439c42239892088a3dfc0351ccd1eee2f484208f5f216c13d4793806a0ec238ecf331e8d1a9e3c982248c8b3e5c2d9cf5d0f423e0a063c6ab018e1a9a2d2c0351cce39e22acc55917e50a2614485b28ab30cc4610832e87070e0c1cc41d9896a19342ac81d88ac709dc0de87ae8a0310c423ec36d17f111ee81984dd206911e63c286ed0e9111de13c83c6877b288446a8a1881970fcc5808b7f077a0ee42f187390195115e09f81478c06051a1c6cbf911262c045bf829480b301642d68a5b0c890cb6280830589de10da163c45508ad076e3d287a7027d01ce4f1861080db0f6c18286d280d332543bd403197fa11dc23c8031072a0b9c2848bfa806311e40188bfd00d211dc0de882704aa2fe403684ab17f501b60ed8721165600c43168629068e2c0c57b847908fa2ff4163860d0f72160c32482b90dce04d2034c47d08f201a42b18bfc80d300c423e847917fa06f413282e500e6076c163847708d611ec31386230b4a0e54125822b07a20f6438e806909de2fe41388b030dce01b41c6832c8b4b169419b873117f5169623c847717fa06f40188255191611f4172829d03b60b1c5958bfb094612945fc87bd0f7208d452d85ad15d21eec2d247bd8b5a322c52d87bb0c421aba3ddc5fd0d3d028605081408b4b0a740c181430b4a1dea346c29904c50cb6346832c86e304fc0a283708f731c5c58186cc8a87296c2a143d794c2294c1eb403188fa2ff40188479058d165e03b859680632ff40de80308bdf224c4d742858f7217ba018c47908ee00c41d18bfa80632fec0ed871708f211dc12a846b08f611f43988bf9066e2c0c366860d046a050c18685e9147e28e435e832917e60ae41568285007a1aac01847478f12163c3a3438f9c420e3a3dbc40707ce0f6a3dac59d022e0cca2e6c25913ad076e5fe84790b9a076a3d9ca3f144a0f623d8c7270df61c3a2f7c6050db917365fd8479165611f45fe85cd17f21cac3d88387072a11dc25582350dde0ba42f747b188ee11ac23d847d08f216d45fd45cd8b9a06f45fe47af853e0e9a2e6c47905062fea1c7c38f0b991ea612c85e9054d1dc651f8a2507b51dbe147826e898b222c262451d8bda1472135c1b104d517361e180348b3f25cc2e6430986120a2a2c1c235061910ae08a842a8a2b216c28a451f864e14442d08c870d4d0efe2cf818f0b0604fa02cc13500b102be05780b90ef50a165fe8283082e097a12acbfd070e147a018c43d089e00c202cc5ad14b6030c357403184aa01641424027804e00c20e6c1cd08ad0d7e4ac814285db0efc17641bf837e35c41af41d98ee2076222bc76f08ad12763b7849c86031dbc18041859ae206120e6cd71037e073220dcd71037e106a1bccd71037e0de21c7cd71071d0e0e6b881bf07050e066b881bf070108166b881bf040907ce6b881f282ff35c40bf4035837e00d210dc1bf1ae2086a239c1bf08e5002e0df800b1cb239ba0bac77102e90bb63b882ec8f431dbc7b9479f837e39523cec1bf1ca51e6e3b78f748a3b28e428e45cd91c21732027c259062900c602780308f33102c1eb45538fee154a02cca3f065100fe01f80588c63296c2ce45ef8e1614522e6ca25178218c42f74521978218c441445158c4a296c29085b8841f2fcc1f9851483ef06fc3b78d7103ee115c3b9820e89bb118c0b685cc8463049411881ff09ba08923cbcb030e422bb23cac5ad0186138a2cdc5ad164a1dea29ec59b0a79114622881d48f2704bc3bb4781899613aa3bfc06302811de62c981428eeb030c38a47739e7a11a23b8cbfb210e143c844476f9ed225ec7b543af9cfe0eba12ac28518f609523b6c973144a26d20dfce49037e392a30bce711cfa185a3b5c3f307b11d4603d85ab0ea11da651d8bf28ecf193481544f791ba238c09f415782ae13da3b2c71709611d8e22983988c5f18bc471865a8ec30a6429f475b8532055413e852d04dd0f7e1ef8c6107b91d5620583da800304fc0f680008ea304d42ba422b872a0f5a0eec11d045503c66b881dd01e11c1e7338e790e0d1d362d68a5b12951d0631a8f4a8e7f28e42f689ae8e77208c74d473991a6236409f47378f561eb409f42438432090c1ae41dd8bee0772048c093012226ca39ac2591382271c2e044b195e632d457844418a5e12c20b1c4cb0881056e0ad816304bd0fa620283e907b51cce0ab815104bd1cc65fe84270589076e13b81bd03b50d567a983551ea91c960ea8e8f1d4514960d8826c83ab14940ea43998a4a0e620f1c52503c512162928484833f14940cf41f78a4a07da0e6c5250399083e292820e8e371cac42d877a86d7232c5f9838707d60daa02cc05900611c5652a84e28e2313c40bb442384ee1392046cbf1147216542114083811a020c2d686ce8e1f29e415845799d260ebc1db8578883b29e41d440cb8196268c4d0841c88c7118c2ea81408d37169434d470d9146277c18a470b8b5a216c1ab47099ea6258c7aa470780663a3a31fc5d50c7d19e605a86790e951c164f180c113ad150642f85408b6713cc0bb4493892616cc5f9457d812e)))) (q (q (ReplayFast.packedGroup 6 0xc145fe4449813618a220bcb2b09650bbe21781cf082d0a165fe82ef086906d60da844882c725e4142414792f2051a007c00f02c5068e38b837480cb0124066402980ca00a40d143cd8bb20f32441c837024119f6355867c91031bb40cd46a596562bca08ac2ad022a0ae2060c6ab01821a9243fc28d106e09a21b3c2cf0bfa0d9a208cbfb082230ec201426b851a09aa20fc953083d21f6295850905e10cc645182b312862564198487b864e050c2fe86a4869b169c31b834c90f31bac34f4877908612a21dec97307791b6e2ff86da90eb182c09e4873906e1c4c30641218e261b3208cc1190242250a1a9cb0106a51f0e7108e0d07861f0a02fc05f0865191e5fd85090c8d142e28584348e0f293c18a422d825a0a94116414180ce0502175cbf311262fcc58082ea8db310c436c8c9b10de2fe2368ce650c2e39fc2bc43dd94c2294c1ee421b94761b4201ac0f108da38a43e68e6704361c1c01a48718b2a2c443a7486f96062bb22b6c6e90ad9052e738814a80732fc451c8038908f3c9c42343cd8bf20f322ebc431100d0fe61fc85d69077294c41d4321827a0c840958228873f09e40d885f0806b03c42368e290f9a0e2401a839f1cba0de401984508ba312442e840898e72022409f486d8b26183a0abc1570922121a1fac63b07e921ae5f98b1107c9141e42d850687eb21641fa486997e20a1c1bb43618602127a1adc5e10cf90d661f9825f0d1d09061ad836104810aae15583c885ab0b541ad8358848b20c4378874a8483091412043d18bd60f423c1c1830f05219e2c387a90be521963c487488a2f2fcc51c851717e5218633c83fe8f771a94646869e8cff28e42ca82d28c872fec09686428c8b278c35587ba8a8f1a0c3228fac88af25cc2a340578282086402b8358887b092c22b42498bd626ca04fc09f17e5091612482450281070621383048253070409440b98b1e10f405c860e838b19fc819407d838a01f22decb7f0b79217605685c30e9116162c2813e90a7142409682208c37142430d485187360f0c3e645318a622ff2158cb7f0dd20ac42f68833025e093c11441e39d1e078a405c635101517562ea81ae8d8b03c4362418f831e1f72427c04707e6033a39fccb70e7d0ede7b0849c84a31d8c1db8250909b0eb479446c587361f321f2c6c507c9212e4498920908f3cf41d682c688fb10c423e45018a0210d2420c431086920f645286309077181c4ea466d8cda0c323e4c5e9077d08e611c87c8801329445c68861001119b6446848a833316b4336417582ea066241cc9d51956274a1decbc10c760ef2178c1b705e120d65bf8072905f16b406144fb8b5613ea039c5eb00e520b606e80c90c2117764f185dd0c21147e04a851e84273eb41094525852e14923bac85b14aa1dd2415c6771e9520a67d782128a8f278c2a3481f82aa1102401c14504bd10ae2f4880282a30544215420f97e60bec10743d18f46154c3ea420d866e0f420f7c1ef041920663858514815f02bc0a147919b5a1bac6d5478f8f1e1e4460448178bd617fc210425584aa31b416d481598da0f42262ca770989203e0bf8388901b1bac067480b9e961ff67b0879e8583097c16047d3870e1f261f583d88f630e441c987de8f37097c13944158146105216dc38705b51b3e5bf858289ff237c09a89370d9d0dde02383f301990c1627f830482e30ddc0b844838b5a217c24146c9829e1ff22b1c1490ac50e7e72e8e65073e1f4a1aecf9d1f6107ae28481b7058a07ac31e42519cba0de4019876283a3074412841718d9205c2121c9e313ad0906121824106b9094615282508c530264047830c850b18a414241b3829e06ca367c6fb0d9d18fe819863f2069087e077821f027912162d0877a877f050c12c842085a318b403b83be83a72894168416383a6004c0b14441837a1102103c485040d067e0cf8206838712140e14203833e070a0bac175040507be0ba81ee893b1e6c24e47a58f363e223cfc79b1f0d06560ca879e8327064c3cf41e39d52078a3cece3f0f39172e36385ca85c70a3417141b383661f22262c97509890cb61968bfc8b2f01ec2cb475b83961d6a3a8c0770ea115f604e857c8ddf14cc377444580ee1112044c08101110c3e14b830e8aab06c42aa45d39302174a144c4970511114e3d287b08733114c1cc47e783961fda224c085089103de6d68dab0fce03da302c38707de154201fc2fd007d15260e781d105f1108e302854887030524211414b87020e6201fc14b007d07860db81e10451202642b83f58f4620a2025c221009608a2168c3f505a21dc23f4ce8f08a11c1e3f487068a3f025c28f41b9870e06e21d3c1cb05320e9a403cbf91602224c14a452584ee14921deca53077920162fe84208ec306c43b0480393c626da400c035073d1ffe17983228ffb054c12f47fb8532072c29f4453883600cc22947a19ebe1e823fbc66307891fa63f48e8e8feb04f40e384168fe70be42cc47f194aa1672041c85f01051f166d68dab0f8a03da3f7c8eb11d218523f5c6dd027d1fa61db8e708bb7176c1cc47e7800a1baa3efc66304c91f765e087db91c21f2a3ecc2f720551f5e7a9895d1ea9176e3c9845286bf3d4c7aa870906bd11a63d084690bb51f4e0198e8e81071bec04145199d4e078a231c4cb05cd0fc6819846320690a2628c83f10511) (ReplayFast.packedGroup 6 0x5fe0bf839a81970fbc065407780ee138201ac0350835071e00681c687db0fb4370442385fa1662000c4f700010fee36f84f8817302e45f8431185e61a3a168c09d062101ee03d82d087eb25e437e43658bfe0d92072c5af053a0394350427f87f609fa1efc8cd09650f1e06180ae87571acc06b436d8e26060c228428788ea0a1a1acc27d0fbd067e28c819e850f1adc0cf4203964a0db20acc72b0fb5046608c819308da05fc6cc81951c42061c706856317f9046600582871cba056472e811904063a6c0e183ab0aaa0d620acc47f0406070c74d8769106239ac0ac42879cd211d410181c31d360a1c36843af91ca1112143c287106e0562143cd8501e211b442887111c1a11845fe41b582fe11b20accbfd036209e435a852f09fa05fc0788d991b0a05641e3871110b6061c706828702a6053c29081b486f30d1c1d4435985f614cc1f9871310ae065c418827917fa1ad47358379075e399c211875b088e11dc3e1816701e20d6412f82611b0a0f7c59283f50c76284c3f8442397fa14cc42b81b11b32296c0bf8bfb0f86109c0a882830e6222ac3cd839503ea182c3128e710c0e1f8c42c870d09310eae08c82031d3639743d18279164a0eac413850717f2068c229842302690eae390883104f22024286843107e62fe45fd8b030de2107453b82c50ff212841d5450d87522fe20accbfd0a1a06c413c852f074e05640ae825f06e62fe43cb8bfb08621e6a286c2790a622f0440e45078e421e8c4188adb1596108c5fc843107e62fec3788347058a1fe432d83ab83ea0eaa136c61f09c9046672e850d04da06c45fe87a30a0e14c408c84fc8a0f14bc28384fc84db09b45fe852f073d09b60d882791b3205fc23688510e22383414b814904d911162d484448d6b2ff429681b104f2155427e871102fe061c6cc883d1c19141e07885071b0904660bf80f10232361227ec46d10a21c442648e0c82332f041f98531104e2c9442b8d990b5a1ffc52d86b509fa046435681430df21e0a40ec4e502b205740dac26104be06d23b4ce71006622ba0acc15909c91d962548bf888ff39c4005803308fd15e630486b30ec914360058e6b08e90de67358e7d0af10b0e13b82c282970de40a540d5908e2fca068c0d50ed20342128c3f305f60f6a0a5c25102950f2628683c88bdf2dfc2f7420f8376224c10747f98092011c3a247a1910e2ff2234cbfd037a10e21b2c5eb0ff2278c210410388d21f1a07dc0fb02060d92275c4f50a56109c27544558f8e1e843b984548d1f0fcc3474287850e2ff43ad8823103a0e9c2978153029e2c9412f83730f962fe21eacbf316220f521f6cbf90dce0fb4444813e91730bec2958486916f1c0c64a869a8a6b0a344188268882b07bc29a8174838f071c20a419b9606066a44ec52f0701221e21388a0907b2ff40db829902aa09ba15ec509057906d60da82f88eab04d441e43e597e62fe458083e48d6b16b442f86b48d4f16b435346c187e60bcc3aa40e981d21b023efc15504cd045e47081168e2338841e1862a8d6f1b4428c451b8d6e108224bc2770fbd0ec61fc8550871f0e3c1d8427f84fe146c24b8710825310bc094464597f2131224cca5b0c8a2272247c48f09321dcc7a5438981e20e223f8c5ad10be13f427146b58c0e1a9e52d86a8856f051c09a82b68233228c08c8941062a0e541b941178fe22c9408b86728c5738a43e6435b97e22894315835a8c872ff41c386b4843726e410d8886844f089c353428f851e0a6c603427b8c8610440c6812f04f522d60d8827904d109ee595827a856f296c15b843c8fdb1dec3f6877c916725cc4dc48b1964a18bc1a381a28fb72c943ed48af9cfa3a4a456cbfd039622823c1c7130f0522ae592827a870739740198382914f136424884b088532fe453c80df0851148639085208ca7197432982a691432ff428482848f371e6c5fe48718dda21c2402c5e910091386581858909c1227e58e8af909611146378874e8837106c01984508eeb16b43ba489d82860c9c2d186a8805b00b419748058d56278c40245578a1e10da22fcb1107a503b6076845908be155a057c70b015d040607d81010fa902ee06186a10176050a1efca6114aa0f7a06ec5ad01b919fe33f8bf290d7163443545b18b2a16c23bcc7790ab5205e2a98259102e050a140c5eb0841029e0de80a682ef0a040bb4001827e229400044cd868e133244dc1530da9226659287028ab71c5c0c1855a8e0f2fe43788b03023e0e84430431184b2228c4b98706804f0c44013415785f6055a44bc2fb0ed515ce4a98572912b2fcc51083e4823f2fe43788b03023d221e4d9848b01260332442c29d10be08a243ec6090c0e089219fc663067d088e1118220898b237c262481597fa20541a8484f94721654588884a8f93223449044e189c21d122ccc5af0b31143e2878bfa86531b4c0dd83288f63026c04780990f911d963138a5305c113e609f85a709f106560ca8e330326061c7068c451c691ca65fd850f171d0ac63d582b086b30bcc1ac466d947219b20f5c1eb17f90816213887c806b081401a4701924a1c02314cc690f6113fe49a84fe85a30204168426b906e09aa2eccb250ec9141e3128506838307045fe44fb909e2fc223ec42708f912ce39484fa86ef0ddc5f8442392f2108a16dc2db17f9095612a8bfc860b)) (q (ReplayFast.packedGroup 6 0x1a9e79e85190e8218e439887248d2b00cc0f14693846a050a345c1fb06a9143670683c30a1919fe5928717116d19f60a185fd0d260b3a299c53302ce0b92215ca390b2a2c24465842b05161f240a1466d84b219b227ac4f50a120e1c3c0465797e6224c588867e802b2ff400a87d28c9b189442d862d8bfa1aac35345e38dda066a0fbc27704cd073679e81cd03ed161609a87f08aef407c25d40c197e216b43138a5501810c6e203831a8a5316ac26a40c197e2030433e42b391962c942d68a5b0566152c451887a89930fbc3884445888a185a204ca5b099102c60588bfc8793102429483c88ae706bc39f43a187420dea291d0470a45123e5d4848e8a8f1be42a341a5834a050a2b0d047072d127636383a109390e1681f8384881b2fe45bf8893081911c65fc8a7708e115361c2854c89c340242bd440d8d221384206455b97e6232c2bb454d82e61532282cf8f096615a436182151f06141224ec5c70b0902de05b855a891f288c4228694847b277c16e406797f604b4284823d00ce1dfa1d6c48f075a127224cc3b709320eb61d6868a8a0b402428240bd816e02f2282cf8f203e3e5c25e86c30ece12ec29085048417407c414876709760f440f782ed072e41048139013076a082a058c0b1014d148680f9041204e1482058c0b117f114161e885048a9b0bb40f741a19f2e1c242d9418582fe06840c241d9893e15a422681d88a470f4481f850583de0e5c17644d79e7a126c426844684173eb410542f785ee40b225cc64d097112f67ce8fb288eb3e6c7d9439b873611d2005c00b08e90f4683a84bc82e741d40b942eda0ea0bb21b6c83106d9020604783d080ef020403b42ab8a460aaa030c2f300c11356316865685a3025c168407b91ca01ea259c4b30ee506fe07881be88872c943a6443597e6232c21a8142802b0bf400a4435851615320c2c1850f9902c6058846117f90b9e07f84d481b70c0425340b18aaa0b9c21883a9178214dc58188310de21c8405a8bfd17f610bc6368b7f098a175c3678bf30bd60f441f980b1025a141429885e309ae110c0a28737049e18f406d42e797fa14bc5fd8bfd0a120b9c1c9839108690af61fc83f3057913262b985608567296c15940db8bd617f43ea80db0f7502c605884c88887293c22144c793c617ac41a85ef12f60ec21e8c09b07a107b60f684c7027d074609681d0817b02f43a146578e3e195a2cccf290b15119681990350b0e119407b445988b2301a24ec48f0b32127231ac2ff06e907160e286351811104e3958b250f95008e0118398802b005420947739e7a20ac31c475f837615623adcf331e8e040a0e6c84d03991cfe79482c680471bf401187c48e633a1c11b8e848047008c01083548e13023c04a835e8dfb026c04e835e8df3006400d83548de7096421e46398ffa213435044c997fa06f426441d98d8641d40ec45e387e6097c37045a9924e24bc3e544c98b5213245f845a990621bc458186388a0b10bc370414d894a109c0a6428588620a1221ec5e312f218420a6c14d0c1502c60e58297113a02c2080c7f3099502c65fc843d0f462fec41987210de2066c25480b10d76095408085ed16fe092c3ea87e30e1d10f628287ab17f216a421e45cd9eaa1c24495892d0b991b8629883d88d9f2fe43908b030de2047c430450590662fec2828bf88d8b00fc12f4505852e14121eac59507a919ae22a8f82805f39c4335402d805e00b231cc75f0c711ade3df85068d6b2ff4213852b0f3508e64518424802b005c00a82f9047114165bf85ed0de2093c0db861a8557141420782aa896720ac25946a19e6219da2d8cf290e8216c42da8f308d1f14c4130466b8f7e19aa341c7bf1001040637886830bda2dfc32e824f020208d440b81b70c351a0e36785ed16fe040221ec4c5087919de23685b08ceb1f445fe448188621cbc2408aea8bcb216c2b840c78476031c0a143b38f120eca2edce710066176a290c521202512ce3fe85e5096519ae73c85b580661c920ebc59303ad13964b9830a88bf2c44366818310da050a036c22b00d9104e5fe87a704a9100e22f8bf881a3024c33580d0873b14bc272415f82be16d216acf33073907765fd841318da100a030c4af00c2102c16a40a1814207721e3c5ad078e15c232dc625066518d68198abb2069182e24888b886ab0d5433a4499876e166424c45b18ffa12cc2ccc7731e8d0996146883104c9098e14e885b04c5029605282a681e303c43e6879d0de60e22221ca61088631a41ed44e5853e098a0fac1f103ea033221ac61f04f213921bac43517f210c41ba45318a5e2fec28482fd04be0bec2a482ff164a2fe442081a286a30cdc1a84525900200cc39245218d060ed47d6414982921492208cbfb09461042121c5fd04850af64358bf2839f073c15e4271891209c2275c509036e13aa28ec8430b6114361c487928a0f39c40198e7903c513f631d877482ff05fc3e6879d0de6203a27cc1b50e2113de70683c30d8913862c6834688e7224c5bf873f0a390a1e2398286833f0e6c20d84750c2e067a0c2c1b5030912ce7b1879e893b3d8c3d244999ec61272247cf610f4911fe33b848e88db19dc7a644478c6a123a0cac1951cd111160ca8e6a801706540054193832639a220dc1931cd50e6e0c9800a837f06fc73340f181e20e6a1f7c0f108d9) (q (ReplayFast.packedGroup 6 0x42c18980b503361d1407a82590ca60efa094c24b0105028611a90350b0e219c12c83bf1366197454d8744810712843f5403f807e04a4231406197fa072c5fd8bfd00720a9430d8bf10bda20cc5fc8b7f098a01845fe8bfb007204b40e8820b007e132c0f54061878a1bc439b824e80732ff40e58bf10006005401c87ab0f5a04d42948737098a2fe201cc03917e2000c39580150bda20cc5fe8bfb0a122fe443987b916fe13141e286f1049e18f4097870f094204fc12583cd0d2500e6001801500c22ff45fd8083085a0a6401c80a30726071c0f4823e810701845fe8bfb04e60e4c1c8815680c314bc5fe4057866e10da00fcb0316fe007a001c2b10422020c5fd84af041601845fe82a5025a102c1798bf10a122fe40db86f70d02028411180570b3e000c30488a904562fc441b87b904b2296c4eb42b18a5e2ff2041cbf908a20844389840b04160bcc5f8883717fa2fec28488730532072c0e98b030f7211742188083078a2dfc158824b003d020e5fd8bfd17e2114410888730396082c179840b03a620dc3dc845d084e411c80484311b060fbc70680f10836185c1cd83c31c420e2435b82071ce21efc73c8713076a3de480f8e5d006600843f4847f060211242158bc11f7208ac7c7808288bb12ac1d1858288a314bc5fe421197fa082c228845d17820bcc0e5821088bb2fe410582f317fa114439581b70dde08443ed44518a5e2ff21f3c873106e1c4c159866c866327044e1894084d72c942d68a5b11460cc417f859c81671c5c581826b01661ee43a3887a87bf210c1ef401f8bda069c3a3825a8033006400f410385e60f9c08144498d42080c79442cb91960b2a221d033206a161c55e887a83bf16b452d87171606165423c844303be21ea221c8a3129a110a1b8c4c506e110ae581871706f50ca619489b2878b210c1e243a196060e82211c2d908a101a6034877c883f237c47288570c2a13fc00a4185830a132217ac2f50ba10f7e3c4858f08a10f1639186ba875b0ed4342439d8df60c4a0efc78903bd06fe0df8e78872f210c378824e85cf14e4173431b811e026c33e42f79f1e0762059c625016507ee4f181fa84231e64364821085671e14438421184ee0f12105cbf917e2195a0fdc5e9135d04a609486c483ef0e441c9861f0739077e35685a3083d012e09682970a12012a0e6c193073506c60de8254820710141ed40d590160762010ce210a19007e14c81b1003e00840fd8c3b014100e60d88156802b2ff42978d8307de39740c984c900723a6c14386d10a32135c79e8e6517e22fe41da80151b32120c2fb8e71006639e41c787250ec620ac24c8f331e8e040c1d684a7039a189c06a8bfb17fa06f42848427086e0a0c2d6839307221864592826704c6077c0cc83df057d03565f886270906296c2d683b517fa06f479e904717f6407c284825504623de48048f8306ba07e47c78f970426082c3b3845d0aee03541e881ef05da0e5c81f8587056615ca0e6cf3d1b060fbc72e819309921b4401c8e9b0a3239945f88015090639c473c80330e4a20ac14384d709320ed46cc85f7071e1d8c7998f4702060eb42538bfd037a38847dc831b17f60a0c3d0839307223de47c790090c323e0c2b4844d1f2e1b0c342901305ee15dc290854d03ee38341e181cd08ba08421efc12f10f9084610884bf08dd0c6e7dc8f3d10563ccc7a38103075a129c5fe81bd208e2fec12a8f790a090b2e145884e82a31ea40a140a597fa0a0c34683930722186200ac039002a0a645fe81bd0a660b2c35a8bfa802b2fe46c183ef1cba064c26486d100723a6c28c828717fa06f47328e2117e20c6c5fd83df1c1a0f0c33f8b030e2e0e242928015144a1f6c31785d917522ec41a38a790bc2095405289dd13c209643c785e2802b195c5fd8fb9002a3de43b987170cae411c1da8bfd037a3cf414c850910fe40243dc8151085616621efc0390ec10c6e5fc8d8307de39740c984c90da200e474d8519050e2ff40de8e651c422fc473880331cf21c943b08e0d07862c0c38b83890bb60f7c51289730c5e17645fd8431068e142445084370bc20cdc11d89b108920c6a1efc3b51e7a20ac5fe86570eb60eb47998f47208e06f47dc8bfb04aa40247bc815086372a4c0c1819a80732fc45fc80390cad0aa646584128107219c0ec403980722fc40b1872b164a189452d80830b09055e13b87f682a3407c7c78f3d09ae0c0424f81d90a0a40cc81a85870baa1f1a01ccbfb17e22ff401c852b036e1e840a8883717f221cc21383a30a1210dc19b823503820a0c2cf87b905f60e441c9851504b20c34154848b147e06ec018861906360f14138848682a32fc45fd8bfd036e00e4295842707462fe43d08509086e0cdc11a815117fa14ac28481b7084e10dc19b83a305061e84592839107261ccc35a8157084600c40dd848b13c6060c38d403997fa14bc7c7901f17fa06dc5f88bfb0a120b6c7bc872b164a39746c184c91cca0fbc0c986d10a0e2fe479e88370a9600e43958b250dfa1a2c40c40398ffa1d0479483df0b2a00e42b5468b8dee1a2a2a5cd8307de39740c984c90da20e6c7328507040e135c5fe81b717e2167c5fd850905b63de418090091f72411c1da8bf903b240cc81a8587157a1b1c28a442b964a224c46585010a9625ec21546c783f6189442d862d0c7d) (ReplayFast.packedGroup 6 0x142414284b116461d743ac853b066616fc5ba811e808b2ff4297820b17fa2fc45fd8003027a2fe4025862510b6147c0db850914b60b3430185e50d620304144872b0b5a2c94304822704661acc118859f0c9a09dc1c080150f5e166c1e382f30432049c081836f035600141178257023a1254028804500f2064412f818081831934395817116060ebc034837111220d1c5d58bb30216066c09b82d880972ff42978d8307de2fc400185f71b32061420d813d0c2e0e6c7388e5d0a9e00cc0f182071d361c9423f8bfd036e2fe45fd8509203e082c80482db1ef20ed42d68a5b164a012c0a48015071e0d8c3b180fb0c72036c0b98fb9089a3e3c2b486c30ece12ec07881ef05da04042c3831b025216cc16a82cb1e51012e5fe813d036e2fec28482db076a3de46c183ef17e2000c2fb8d99030a106c30b839b1ce239742a7803303c6081c74d872508fe2fe480f8e0d078607cc2ed80fb0c72036c0608fb90096360c1f78bf1000617dc6cc8185083604f430b839b1ce239742a7803303c6081c74d872508fe2ff40db8bfb0a120b6c1da8f791c1a07cc1e185db01f618e406d900917f203047dc844d0e2e407c10583631f1e15a43618767097603c40f782ed0202048481a85870af61a147cb85b305aa3ca41018a3911260b2c54581fa80973cf400a8297009607fc1aa8f8f02a105ce13b8149036e142416d8627144a25cc29f82c3053a1cbc28f83570c52140c2c140c18e2e2c0c0018bfb17e228944b988e10bb2030445884310bc20d6c255823b0d5a05c6581815c80c32dec030415f964a16b43da867082bb060c4408142807f163c2c4884308a61ee4125803e80cf0d1c33d806682b71d043fe856903f212d407881ef05da04043b386c304263ee47cb8bc10b663a6c0ea41578976148a0a8c0fb0ffa15a436182150e3a16cc7cb86850fb212ec078815103dd01a6262806882a30bb42708120827b000c2418bf0825b0d1c38341299f2e12f436187670aee03c40f782ed02420eb42bd4127895a0a6c1e44121a0821582088d03f02e5040681f856081f73ccc23640f1a08e0f42071d047071503561db849e817311547c2406580ca2fc2052c42f0201028e0db84f481430fcc370408d8c220ca2030cba900c1020e296808280132ec4004407b960e123a03bc20709ad01a61d7834707410026591800880c328bc57f83e0800701840018bfd17f606f412a40618a5e2ff2007c8370c1a04842c1400397f22fc400180610cfe003c5fe81bd164a14bc03b871716062fec0348bf10006018433f800f17fa06f4592852f00ee01ec5fd820b072a0e9440a840b002a07c414c826880d302341c88393092e01a400a8843007e12a2046cbf100f6082c1d2881514c2102c19b8565002a160c5c68b85108600fc51e8a33084501a65f8820b08160bcc3b8858302a22dcc5bc870d14b2292449f82d900d101ee51282d112e6054203bc7170dda0b5c3c2829d0a7e066a030c00f17fa06f414f852f05ca07dc5fd815d037a0182007cbf9001e2fc400181630e42131441388230b2e0d1c033c39d027d003e5fc8bf10b3e000c0b18bfd17f6082c0de852f001e0bec0e087b7011a107c59285290999003e5fe8bf1000614bc0de81630e4220dc5fd83a9083a019c1bc8431026a158c0a2807b00ee13543e582ad0dda2a4c54785a9127624f40078259084a097c0a1850b0db5023617d84270a5e06f414f84a502be1b5c15582708107109c17a4067883e104a030c81504e6132c28481270146079c116403f84b22dfc11a8653102d00e616c877a804f27745248a3302e100860aa860a80072ff42978bf117f6000c5fe81cb004e1d845fc829904d20a343dc82c90e3218347bc8e9b1b060fbc72e81930ed214640e68207006639c470680f11cca39e4392847f06022c0c80f820b014a4024823803f002a008420582f30ec6074c799845d0cee10c42ec8fb900720ed443382f6807f072c28481d103ee0574231402797fa14bc5f8800317fa1d8442185ed04161c5c0138bf916fe1ee430682590eda1ffc20582f304561b4a013c0031d36360c1f78bf117f62ff40e5876109ee106c30b8519033e1c5c42185090d1617b41da82991ef2407c79e84d706022fe48048b7f08e61ee43068f2904b21d043b687fd1f7202947c78269208e07c40f081d9004e10da01cc9730455009e21f903280072ff4297820b17fa000c01c8bfb03a201845fc8509036e1a0409682a50c362fc42cf8fb9098a08dc11186091f1e39c46c183ef1cba064c01988af039a3cf41da8f79203e00fc70680f11cca39e4283820709ae0c040138431084e132c1d49009208e0514033873b0e4a12cc0ec88050c7d019e21887210252042c18987570335009e01c8bfb00c23e3c7bc80031ce2360c1f78e5d032600cc45781cd04162ff428481d117f22fc42cf81b70d0204b4152861b007e38340788e650a0e081c26b830116061c8441b8fb9098a08dc11186090dee0d5479e901f09560e8c11a827308720e4480481e5004e2fec5fe81d117fa2fec0a2800f0279009e041808d07222fec252815b0222009c033408da08e023453c80e3016a066c1ff874501f619e412c86530f6102365f88837076a3de4250813f0172178404680a11e520352041c721106e020c11a8b0314f2042c0ab83ff0bd219e20abcb0314f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc2044023a01213143788a5b0b5a2c940118e9b1062216c15b81470e6e29e40c4870680473de47c783b5016238340c387111e7a388422281191b32203c0188361089a00546c28e7100d2407c1e181110d4e162c0118128816f023c05b40bd964a22b41b581368173296c5fe8bfb0a12072c0cd901f164a1c5c47081170ce604dc1ba88ad086e0e545fc80b1066e03045f98f2902320ed47bc88e11f1e072c70681870e2238842228b251e7a1c5c1e18b030de21f2c07787dd1406285c6c28e9b07121464018802f06c2162c08680b904f2100205cc181017202c41e18e211b323a6c7388791073216b479e8f29058e3d540c282a2817302e414e84670a6a084c05e82150279049644c81250169066e0b3816517f62ff40e586b481031bc441880808323012412c821a820f16b40838a050831062606280c90fa903be4b98b7f0de2210c07740b981620f0c71087911b323a6c73883990b5a3cf405c82c7116a3d540c2c29d017506062d68a5508321c52011cd991ce216cc011866a82e715bc0d241718ba61fba0b0cb0b0f161d220a8c183028603e40d640ef944a0dfc2c1408781de011c13e83fd029e054c331821f010e06742bc80d6829b1e2424240c19612075c060413d97f240240d18b7f0ece12ec07881ef05da040481a85870be62a3412c8248826f10c40d18bf8824b0a7429a41118e621c92086cf790d42162c7bc856908ea06840864027901e009a085cbfd03961e82083ca55105d03ee5f98b0111aa2dfc5f98a2111260b9a01bc58b089215a401b40e78b262192060ca2109c902ce5bf8a211126115a022c14b008901e642f819680d313e47108e0d0786203c2d24031888e0f0c35b400b832a002a013c6830b69008616a866a802b2dfc11a801480072dfc5fc400180022ff4295800317f62ff400084270a120bc200ac71710861bc40608877003e066c2fe86ab100a28f45198649020e1e2c21d810b05c1000e5fd8bfd0002109c0e5852d04e60e4c1c8861904160bec5f880150b9e1234244832d000618943138103051e0b92001cf79000204f45fe81cb17f6109c7c783b51b060fbc5f880030bee36640c2841b0c2e0e6c296820b002a0bd470681f307861adc1038e7104e60e4c1c88bf914b616b41ca8509086e0cdc11a80b31c4200d423f836120120d8c17d86190b9e124c073838301f61ff42b481f90e2e2c9480f8027096a008400185ad17fa2fc47dc8a2505d20c5c1ab85b880431b0c3b38111082a0bb41c2903b0af61a147cb85b305aa3ca446581de802b2fe45f88bfd17f6000421381cb0a5a09cc1ca8509086e0cdc11a800314b616b4262801500022ff42968bfb084e082c0e58273164a000c52d85ad0a1210dc19b839517e200840a6814900620b3c0dd85fd0c06122c2db8069138a01e200ac0151606039e38b884307be21dc0d3801f0c9221ea03cc7011285009e52d85ad0b0e110c199808f0c1a009c43188551092071200acbfd036e2fe4000800317e200542d68a5b01650186592870a80a3216c39b84d2808b1a1416a866b1f2d00de3618767097603c40f782ed0202048423d85470af500065fc800317fa2fc42d68a5b006e131400081890c06072c2978149059d00065f88bfd000601142978001027a072c5bf85ed006e2c9452d85ad17f614240a482cf0c1217f43018227025a138c455813501ce0e5a000c00317e216b452d8bfb17fa04f401b80450002014416785fd0c122dfc2f68b25025a0d5c381814304b208d4448876d12f60ec44d74051853a216c09b4001806e04f40018bfd17f62fc40928bfd006e000c1058bf105e6014410582f307d62ff41c380370006296c2d68bfb0a122fc4395872d0e4e1cbc03c81cb0a5e190c13f826307c614fc14284ed059e101419e828f0c0612540f685670001014602880790c4e0182028cbfd0a5e2fec5fe838717e2000c0e58037164a296c2d68509102a0d4428084f109da014416785fd0c0618241058bfb17fa04f4028850903960a1417983eb070e2c942d6812d03720dac1f183571156229c3ed840506860cf41a48143025e0dbc507828f0ca215640ee84e9089e06ec22d84290b950496092872b0e4e01a431081cb0a5e05840a48058824b14bc0e58b2514b616b41b586310ce2228c0a482cf06ce18240924149853a216c29f412d8396049614b885280d31c9c3aa81888097026418d40378006296c2d6804517f62ff409e85091b060fbc5f885f71b32061420d86171ce20e6c80f820b1c1a147458183c30e2e210c37881f3037e3ca41ef82b90d9a072c35b81c3006e111c297806904160bcc02286f10e2e2fc44218b030e961e2c5fe813d0006072c36682b907be0f145928a5b0b5a2fec284804b16fe096409680c110f60c9c2fe88050876188432482cf0c260d1c22e8863110a2bc421f893307fe2b044e8821717261ca2034cf3d00d22ff4297871703962c945fd8509070e18d402540699ef204b406085150caa21ec2fe88051d36188432482cf0c2616c4034845d110a036c092843f1f1e40240d7903302b504b65bf8843078a026c11a897912ea04b2025cbf117fa000c0228bfb0416012c03c41378a5e072c29f410b94be3022060cb030e2e1bfa03cc52f0371018628f805190b614bc0e5829d0a7d012e378871710862c0c3a5878b00c21ee40e58a530c4e) (ReplayFast.packedGroup 6 0xbe1b980b100462ff4004827d005e00fe3958b2503960e9c137829d0b5a1ebc52d8631028e1abc3ca80c9114a031441088110dbe037c00187d4805f008c12e800902a6053c0aa802f0e562ff4592868f17e614042848bfa805f0dcc05880230e562ff4592800904fa13f41d3837300461cac5928bc1001205543e58bf880472ff405880090ff6072c1ac86d511361c5c2fd825f02920dcc12f8b2514b61e545fd85090f3614042408bf3142e028200fc259138e170a00ac1e910d100265fe81cb00121e1438b8b25061e14d43dc8bf8801300fc00a8b0903ae0964004802f17fa008c5fc84530de2131c4498b7f100e1de41e986f3068e043c5588ab702461ce4206858d057a212c41f855106fa0e545c68108802b002401f802f17fa008c5f983f305e61b043b583db072a2984303885f07e61c5c5fc8b030de200545bf885d04b20c544ea810f171a2e140a18553102e17ac28d86b904f2033c02487f902c20a42004c03f005e007c2e98a530c0e217c03d897300121c5c5fc845316061bc45bf817108e212742e3861504b202d42d3883b062a2c743548b85021e05ca01fcbfd17f606c200fc01f17fa00fc0348023005e01ac1ca89790762225c5848bf908a61bc42638b7f0e7217243bc406b80460c1c00f803f00d200bc3038b09005e008c5fc84530de2131c4498b7f01961de41e983db14c204c2034c0c116fe2fe201fcbfb03622ff200fcbfb17e6008c01f8bfd084e0fcc38b806b0396142405b897308720e4c1c8861904ca2fe4254801f009207d201fc1b117f900be0118bfb005e00fc58481d711aa2ff40e5860500060964379873902d61b942eb83a30f360c2c652890105720a341328025043500fe5fe8bf307e600bc17f80230e2e2fe458186f1007e00bc470403f9f721814035876b06460f6c1ca8d99002a29845bf84711b0a00fc41882450dc6051c42d80a9068e04fc39b86cf05421d4c0c4403fa0120ed47c78f791e522fcc08c80b11c1a061c3888e21088a0f0c40786b7088e0d842268e7100d22fe480f8bfb1d36044435081290ad2008436183990ece11940ab402f805e2c240eb8bfb17fa14240e5802317f21bc401f80031126175c1c680c10de60f4c1398347098e192c401403f83622fea017cbfd17f614240e5806d00062fcc01182f307e600fc0588e0d1c421c5c5fc8b030de200bc0368bf917fa072c01f80b10de22c0c38b8b25024a02d2017cfb90d8215441ed8d99072a29844078015005e20c4122885b0ff201c421881370db21b3c3ae8823031101c60fa8438805f40247bc8f8f076a3ca45f98119016238340c387111c4211141e186b7088e0d842268bfb0a12407c38b8e9b005e2c941a483430d4204dc2198569025e1b0c34d813c80db2fec5fe81b0807f008c5fd806d17f62ff40e58509084e00fc3d08439066e0302036cbfd039614242138605074609340358b0903ae1bcc18583b107260e4430c8265081901ae5fd84270a12072c18383e90946049c38b8bf304a2225c21c8393072218645fc82651172010458186f106321fe403784110c8e0d04330404184ea1dba01fcbfb084e14240e5871717e60fcc3d0828308720e4c1c8861917f2099458186f101de1fe40fa402397fa06f4011403185a20fcc3b583db072a00c2011c02317f100c6530870c804700c413280b10e2e2c9401188b7008209645fe8bfb095201ac024803f17e60fcc0368b7f0862047c0a18081088101b628481f5087101ae38b845316fe1314254843d0a8901065fd8bfd0361008e018847700622ff45fd8073017a01041b98395119623847dc88e500062fe4794802317e501060588bfb017a1c5c174889904b222ac0978a5b0b5a14240e58003164a04dc31886710f2a138c1d188a9114622941b3816d019220b408385fd018a10cc0c683bf17e61ae4020853102d61b7c220404180d6072c058806d0ed601c420b84b70156010411281e90c0101ce03988cb068a2b345fd8bfd084e14240e584370062099410283a317f22fcc38b86f1003e1fe40fa407380e600c423b407397f62ff421381cb016200c41328205074614241268b250e2e0ba42d68a5b0c6201cc455857f09c60cc44548bf3025e032417d843308d602340248764806302c438b8b25006222dc5fe8bfb04b206c405c82ff11c2239446f834506e60f6c0ed839514c215943868315171a2e142a98143102e24c42f587ed0f162fe43788b7f054e04143ea40b997f22ff401880b10de22dfc05c83950e2e2c9445b825910be16b43038a5b0a8622ac27384e305ba2e345c287e10fca0d942f58173108a1f5205ccb2503362fec5fe8137016f072c13940b592e62dfc01a87ca803f1c5c254866f003d00d612c8a0304b622cc2f585f480632fe45fe8bfb0a12072c058819b017a000c05c8fb916061bc401882ff11ca232c1a2837307b62fcc79483950046296c38b829901c214d434c8221016a04bc12c88ab0d2e1a2411e81430c260a02018cb0317fa2fec28481cb0162066c05e800301723ee42d6901f164a38340c387111c4204dc3188575086e0e8c4518791016e09640a183b9106a17ac5f98f2904b6046408b828d106217c480483b51ef23e3c2228e71164a3cf41e18e0d1b3200544078d850d6e00c401a8361021a1134361813c822f1bc4581871709521fe433781f480e7)) (q (ReplayFast.packedGroup 6 0x1804032805501b203b423c818d039e22a445b804e801f0f6c5fc82ff0f96206c41188271026180c38183f50dba1ee40a18687000a0b7a003c52f037a003c01686f5001e05bc02f83910726198c38c861f0c322c9400181bd005a22dc12c852f060a2fe472e801b001e05bc02f839107261c6430f8b25037a00b445b825907e60e5429782ff11c21edc1ed8a61081e1c0c0b781bd04f2159418a850f0aae22a449884f303ce1dec3bb878d0b76001c22c401b964a2c0c1c3839501260a9c03486c11e7a3ee41628093054e2c943e58139203e006c04583f10e06091c0b78e21032a38340c383c30c561b441da8f8f1ef20cdc26186110122402437b8f29112204640a185ff10722e345c280370fae173401c403789360d8422684b501e2005417681010ece1b0c2b487fd0e8214640f18e9b00761a0a016c5090ded003e13c852f08020e4c00782f305f205ac17e82ff00be095c1c883930c3e186404986630e320e1c1ca802d14b62c945fc84c50f96208c40d8bab104e2ecc40987030f720964153870d0abe15940a1844b170a04fc2d587510ef604cc16c402d87260e4428482c503ce0c82007c00301160d541f98e5d07220e4c02f861f1c4206543318e0d030e0f0c31586d100161c6430c8387076a3e3c7bc8395037a14bc14c82a300d60f3c205840f080e3ee479e8b25058a0cdc27984c303ce2fe48048e85160600ec341869500ee0d84226800f164a022c04983b51f1e3de413c8857032e22dc12c80910c22407c0dd8f290e821ff42b486c30ece15dc078801505da04041b483f1005a001a007ce7106421a641148793004a036409787e901a61a6c43f83e71106003c3378f2904b21d140488a93203e00da035c71907b62f045fc87da80d3280c5008aee80bf14bc23b404d87e609e417187f901ad01062ff88390aae0cdc5fc85dd0ad5009e0bf8e210786009a01fcbf30612027a01dc7131c1a38841c48d850e1621cc3268692806b084c7c78f96805f1524298842f04e5008e06d835d089a1b0c25a876701e20404176801583de14dc0ba40078526001a001c0030a5e2ff2004c2590286184400280eb01a1000e00a8bfd006a000c017814700462fe4580889300120c0c2898431068e191c401400997f22ff401a838700120e4413e8393005e00541de8bfb0006051c3318395004600fc1c682ad0dd20bbc0e4804d00462ff401a8009072209f41c9802f002a0ef45fd8663071a0ab417781c907d2072c137829b008201c43958a6100762fec28484a3084e121c21b82bb00de191c13d825f0682171201dc01517fa00d41c38bf911262fec001802f00120e4413e83930fce051c331839500e20e3415686e905de1ce412f8353028a00ec2e288270112086c2d789c50d39013606583da807f224c3958a7914ee0d1c39c86df07f614f40c84015801209f45f983f317fa00d41c3804700462fec041802f05e6000c1c883930fce051c331839500e202c43958bf900d20f6c00a803f013202541ed8bf917e62fec2848663086232f41a381450b4e09843fa83570256192c595843309a20cd43af403f97f202c4004827d00462ff40178071006a0e541c383930722198c3f381cb00822fec284800317e60fcc023808300d20bcc1ed8103002a027404c8a6104de0a6c01f804d0c4a017c052833b01ca156433285bc80bf2fe41798437051213bc581869106da301c0dd84950d7900565308bfb17e614240e5872b00be025c2d0865b09f61afc3dd801510fa04bc1d9405f97e60bcc5fd8259043606ec448832f02860cec19c833502da029402f821880d32fe43958bc10fb501462d0851f00d614ea01acbfb17f2008c01a855107e62fcc02884c716fe0ec45fe81cb00d225d465b83a300da17bc2eb81450ad901a65fc8b7f004600d42a883f317e62ff405b84310bae0c0c37480ca806b25cc01783bd17f22fec0288bfd000600bc5e080710e56008c004827d17e60fcc02382f30622020c07e83e3006a01a405b81530b8a10c419d803f10de15640268a010b7900d65f982f307c629845fd8035086202da028c02f00462ff43028bc103962fec284805117f22354142810b06a501460118bfd0c0a00bc5e08bf90a12072c31d800917e6020c03988eb11d20142039cbfd004600bc3028bc1050a1e5a038c85b005d01ae35f84fa805f2fe45fe8023001209f40e587fb11360d642fd82690c520a740358bfd0396002413e82670ff62fe40118605005e02cc5fd8509010e0a1407d406b80e201ac1d8868f098e01b45fd407197fa2fcc347806917f501b65fc8b0111262dfc05b84310bae132c17386e90f8101ae5fc847316fe25cc05984db17f6024c05b8377086203ea034cbf307e6008c179800904fa011c07e83dd17fa072c38b8bf916fe02dc21884cb00fe00d401fcbf302de08642ac81bb09b203fa01ac89f12e62dfc01a886f142a280412d823b0b421444406853a806b25cc5bf8bb11406285c5d48035047626d42d089e102e614ea017c60504fa099c3fd81cb17e6021c5fd402380122ff401783910726198c1c383950162008c3958b2504fa072c3f3803f04de232c1a288df11ca0a7418785ad0f5e296c5f98737056e04bc023821d01e6037c07e800300d2232c5f98a5b05fe124404680dd13be060a034c069104e204c34e824f10f901a6395873d06f5) (q (ReplayFast.packedGroup 6 0x9642c0818d04d626cc4548705030500266cc8e0d0e2e00245fd802108620b12010cbf30405007e002801b072214bc0008003037a0e4c19f8bf900163a6c72e80071b32029c7068d8505460a742208279007e40245fc80070002000c053801b072214bc0de8393067e38341ca800b000a1c5c151829d1d3609e472e801f0a5e001c000801b07e6110402981bd014e0a8c14e8717072a09e412f8025019e00e200fc0bf04020cdc049808b0076296c1f98b031b3206d40c984f90da21464143802708fe0f0c1da8d851ef238842cd8b25113200e480f8785003e096c6d580d30c2201a40a580431e523ee401083f10d42008a01dc3950e2e00ec2a18898807f002405f81fd00a6097c012809317e6224c1ca8717007e0fe44db857d13c6060c2cd403f872a1c5c067803880133de47c783b5036a064c27c86d10a320a1c013847f06c2402479386a10ad207e41ca8e21066e00247dc86c317f6407c017403b8f0a166a01cc8ab0b3616b444c8a5b025e03d42a1850f10fa08f443c40319c42203c01383c30042176c0a5807901ed006e5fc852f000a1c5c00d8bfb005a02da017c7670aee03c400a82ed020204841e18465008a15ea016cbf30862080a00dcbf9000214bc1f9801b07b200145fd8b030bb214bc21880b6805714bc5fd84cb016d006e17f8005037a14bc38b8b2506ea14245fd400b97f606f42978254800b00140de852f05062fea002c0050a122fea002cbf9000e00040de800b005a00bc1c983910c3200c401d839514b600bc2d6801b001600040de82790a5e0014448870d047a277c304813b006e00e4015811d044a04bc59282be807711041ca8387003614bc01d800107260e4430c802d005e2fe40188441072a2c9401c82590e2e1c2a01dc03f0076096201fc05714b62fe42d6803b028620b412180c5018603242fe8bf3114a1084408882516061b7c37586e70ff2034a01dcb250e2e1c2a01cc3b9066e11a201bc091066e10da018c42717f500be2aa8000805b00042aa87170f12006c2cd401d8b8202b4408860e80370004297801880172fe4003800b000214bc00c851f0c9e1894220881f0e321832005cbf9000e00040058bfb084e006c00e802d095600c41ca8b03005e1452018c52f17f606f4141402f906e1bb43c288830e9e083c3378667136100b61c384ea803b2fec00e838709d5007600e83070a5e2fec213802d0f660e542558234805b14bc5fd8427013a06f422e401d813a006c00386250a5e000400c8bfb0b5a007452d85e50cb2199432f802d01360274000852f1622223c14582d3124223242ae8897072a149a016cbf302be1894213802d070e13aa016c001037a001c2978029112e083450680c680530e542a18735054d007604d809d05fe0bec00e401b8036027404d802905fe0bec00e4029800211040b2816704be2fec275801b013a0004220816502ce097c2978bfb084e06f410687b30746160a00ec3d517e5006e00080a7103e14bc00380190016296c2d682cf0bfa060c129815c80330a7442d82a2800f00040de852f000e2fec00c843104e500665fc801b00321c5c101401b8a5e2fec0038bf300361dac017401b803214bc38b800706e62fe459287cb04f22f042004019800e06f4297828317f5003e29784f307ee05da005c72f0e261102004cbf311262c241e588d50c82164444a400787220e4c02f8619000e2fcc58487190c3e0e1c1ca81bd04f214bc592855b0bbe232c21880090dea0b5c12c800b008217fc2d5858d1072139c3bd8b8d170a1e1c1be83e48017156c12c8bf311962c2421a828b114622341dd84250092086c5458bf880132fec0038bf307220e4c02f86190cc60abc297839f1026209c411871916122c942ef843111960e1c2ad8395037a09e4162802d066e2fe4449800b0f7200fc1fa800880172c94157801b0ad5001e0018e5d07220e4c02f861f1c4206543318e0d030e0f0c31586d10e3218641c383b51f1e3de40de82790a5e0fcc003843100b6133c12f802501d22fec80f8bf920122c0c592847d0bb20dec79486c102323cf400583f30a5e017c1c98007005210c41c8861917f22c0c30f85d907b6298459281370e320dec1ca86f505ae22dc01882590aca050c18a89310eee1bec3f28299026a0a8c41383f4801739c43458033073e153c24d881b104e078c1b0815b07e218fc316831c800f2fec13c852f0802001c1c8839300be18645e08bf902b1001e00383f300060e441c9805f0e3218640de8279001600b45fc8645001e00dc0338163022621d2007c52f04f21002005c52f04f21004007800707220e4c02f861f0c3214bc33187191f1e0e1c1ca8bf907e609e4262803700ce40243608b251f720fcc0018e5d1c4206547068187078618ac368800b076a3de413c8e71003200cc255854f05be00ec0f1801d0f2601dc1f887e906c21dcc22685690d8612e4078801505da040480f8766806f2c944728037104e1f2a01bc8e50b5614a4032818a8037209c1e0400f8a5e09e4200800707220e4c02f861f0c3214bc59283f30cc61c641ca8279001e000c13c81bd07220e4c1c3805f000e0b1426184f3066e095c30f8b2507e6198c38c839514c2103c5fc8b0300361c6413c82ad00a60794026887501b2058c34c401b8402006c4398883046a0c340ae8665046e17e43d8401b90ea) (ReplayFast.packedGroup 5 0x20b4301834707da03fc40381430dce046c044401b8012003c413881317f22c04000852f0e2e001c00c8279012a023c04b85a10b26117c05d846100a20eec56a814c802b236426f400f801200145fc82a880170e544b9855080132fe40048e0d20120052004c52f000e00040028003014e0a8c14e81bd0e2e002c00480210036110413c815302f205ec0be8629001e1ecc1eb801f004a008c1f983e300ea009c5fd89731126205419b84c10b0619a415940278656090410080850055009629780070002002405382a3053a00140de87170016008400d82790c521dac5fd802d04e5007e38b8b250b5a0dcc02584e280370bfc00f87bd0035008e5f9859505d5005680f80210a5e001c000800500160024053871705460a7400a801b875e166c59285ad14b615c43c2869d0cb219943018029068e0dcc0d140158a5e001c0008003000a002c004801b076a3a6c72e8d99036a064c05384f90da21464143802708fe3de438b86210c4e188c1a38fb90892036c22684b50c4e3ee47c785690d861d9c08080e3002a0bb2010c0010a5e029c38b82a3053a226200dc0a70e2e0a8c14e9033206a2af42d6889914b6006c0a8401f85fe0bcc28b401b8bfa0b3a004c00b1ef23a6c00080031cba001c6cc81b50326029c27c86d10a320a1c00281bd0a5e1c5c151829d1c42361400d839107263e3c19f83b51c1a009c23f8bf900121bb444c8259003e1bb412c83950e2e224c376859b0b5a296c1018a91151e20b40128182803f3ca4350901f003e2c9458185d900d22a4454988b2803f3ee401040098a5e0004053871705460a7444c800b1ef2006c7c783b51d3600040018e5d000e36640da8193014e13e43688519050e0e4429781bd07260cfc706802708fe0d8480480091e521a842b481f9000a0a8c14e871717f2361480f801f1c42008c2188a7714f22fec0108fb90b8e0164017800517f214bc0038d990002000c0de8e9b014e0a8c0058f7900360e441c9833f1cba0a746c28009004629dc53c8e211f1e0ed47068027036a064c27c86d10a320a1c23f8717072a407c79486a100423ee42e38b03151a2a2c4558b25033203e403482b4805f40d425a80f1002a0bb40808767006a00c4031805d0a121602012c28b0471008e80f83b51b0a39747c781b5032613e43688519050e3834013847f1e521a845818e2100423ee42ec402186c240242b481f90d8600bc5fd40098a5e001c00080050006029c15181bd0e2e006c1ca839107260cfc5fc8e5d04f23a6c0058d8500120fcc52d801f0882080c10484311606039c4498469066e079c20181a90c3a21d406684790e92137402a831f064a)))) (q (q (ReplayFast.packedGroup 4 0x34000800f17e614bc0038a5b037a1c5c00c8bf9001201245818047007a11e400b8013069a005400d89d513ae143c4548bfb099600dc0dd888b003e008629882c0803f05ac36f869d0b59006e4ef801a802f004c007800117e6000c003800517f22c0c0de852f0e2e0124021803d001a296c00c800904f20d3400b863b104e2044319868f022a0d1c0898bfb0bce1a9428484cb0256050200bc69d0b59004e0078bf3000200f4006852f037a2fec265879b0002003c5f9803d001a2fec265801d0a12182400481bd002e04ac0e7887d04ae1fd40f28674801b14bc0038001001e2fcc52d83f3000a1c5c00c8bf9001200340098169010a0e4c03e853104c2182431d834f069a1a8c1a3801f000a05a45fc8009000e14bc000800f17e6296c1c9807d0c120d341a380130a6200341308bc10e2e23a4437401f827e2c0c258875d003e012402386e70e91007e13c83ab019900760038bf90012296c00e8009000e18cc2a0401d8c0e0d3438b80670989006e4f182590306007200ac0010a5e0e544b9824b0ed605ac17c400f97f2224c58081bd0e2e00240078827002a006c12583950dce29e410e86cb0529006e5fd800517f21c5c00d84ab0862080a00dca5b003600042978009001e06f412a80070e2e209c00a8bf9003216b44498b010d3a) (ReplayFast.packedGroup 3 0x5e79e86af164a13141b5874111ca3de406a87cf2012056a00ac01d002218245fd812d0e2e0024030401197f6001c297800114b6006400a801b002a277c0078bf3001a0024003852f0002296c00983f30e2e006413c801104da005a00dc01f001a132c29780070002003c5f98a5b0e2e00645fc80090c76204434781b30f72006a00fc69d0b5900560078bf3001a0024003852f0002296c1a6801500260fcc38b801904f2007c008826d05ba005a00fc00f17e6003400480070a5e000452d834d002a275c4548bfb002600645fc82790146132c255821b0376222c010801e802f2c942d682cd0d3e034c35c80ae8027)) (q (ReplayFast.packedGroup 2 0x18245fd812d09f2153c0f18447203e180c2fe852f14b6001400c8bf9076a3e3c00485f3002a0d7c00b8bf9002217f400a81431122096400e860917f604b4284860300260034000800f17e60fcc00281bd0a5e1c5c00c800904f20bcc0058255043612ac4558b25098a063c217842d06de0f6c12b834b0cc1) (q (ReplayFast.packedGroup 1 0x645fc80090006025404b85a10cb6034c375853b104e18dc1a3837a8007003c794800117e604640038d99036a000c72e8193003a1da40198e710022) (ReplayFast.packedGroup 0 0x5fe8bf9160600440038603002614bc000800f17e6296c1f980050e2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4084000a080000000a00080000000000000100840000008a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4084000a080000000a00080000000000000100840000008a0000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084000a080000000a00080000000000000100840000008a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 59, 86, 91, 100, 159, 173, 175, 207, 213, 215, 230, 235, 242] 0x4084000a080000000a00080000000000000100840000008a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
