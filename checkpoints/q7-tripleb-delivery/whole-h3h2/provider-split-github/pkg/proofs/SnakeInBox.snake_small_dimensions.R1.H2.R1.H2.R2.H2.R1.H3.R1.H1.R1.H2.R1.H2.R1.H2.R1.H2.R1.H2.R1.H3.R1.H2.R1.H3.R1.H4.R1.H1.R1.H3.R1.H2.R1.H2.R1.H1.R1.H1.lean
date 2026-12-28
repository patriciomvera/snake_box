import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x111197) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e434839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2744680d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x104147) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746689d)) (.fork (leaf 0x16626c49883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x10f1d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc778bf)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722d44c839) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e3346588b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f81f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722dc53837) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc33857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x10d1ab) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x202304588a1)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x129822))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822c456891) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc54839) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1a232462889)) (.fork (leaf 0xde1b435863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee35c69857)) (.fork (leaf 0x19224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722c454889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f42e83d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x87)) (.fork (leaf 0x1e62d459893) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3446784f)) (.fork (leaf 0xf61cc31833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746d89d)) (.fork (leaf 0x340580a012223846010) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc33857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2b45582d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ce394718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3946a8c5)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1722644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63746d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc5a839) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c69857)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2644a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021f43a85d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e478881)) (.fork (leaf 0x1762d4598a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a224446889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c64859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc33857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45a89d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1a631461883)) (.fork (leaf 0x1021842f85d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1e22c456831) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1d439863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4778b1)) (.fork (leaf 0x10e1a1) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f636c6985b)) (.fork (leaf 0x11318f) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe15c27847)) (.fork (leaf 0x1822e45a899) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d234464889)) (.fork (leaf 0xf61b43584b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4b81f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae31c4b857)) (.fork (leaf 0x11e23445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1322240c809)) (.fork (leaf 0x17e2e45b897) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x10c175) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744a815) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c23827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043f861) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5a034)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5589b) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a23346284d)) (.fork (leaf 0x1da1b42682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233448851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2f45682d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639471863)) (.fork (leaf 0x16e27c4b817) (leaf 0x115623444))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1a233c668cb)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x103133) (leaf 0x1da394718a5)) (.fork (leaf 0x13225c4a889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a23344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1422744681d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x1722d452895) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15229c52889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x13a2644a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235469855)) (.fork (leaf 0x104a07) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14224446889) (leaf 0x132834))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb215c2a853)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x13e25c4781f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c23646b899)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ee2e45b837) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1161ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18e31461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c456891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b634c6585b)) (.fork (leaf 0x11018f) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x20230440841)) (.fork (leaf 0x1722dc4c839) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d232462889)) (.fork (leaf 0xde1b43584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19226444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439855) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x110619268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca33462845)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de39c718a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5602c)) (.fork (leaf 0x1762dc59893) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc29833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13625449883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee15c1b817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c234466891)) (.fork (leaf 0xee19c2b837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1de39c678c7)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1422644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3746684d)) (.fork (leaf 0x1de1bc3582f) (leaf 0x122814))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6989b)) (.fork (leaf 0x19e27c4888f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822e45b899) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be3646b857)) (.fork (leaf 0x13224444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c638a7)) (.fork (leaf 0x1762744d81b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021f43685d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x85)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61dc39863) (leaf 0x124818))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a228448889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1b23542c855)) (.fork (leaf 0x17a2ec5583b) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21b43584d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x17e27c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2444688b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc2b837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ba354668c5)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e859) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2744d88b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x10e1b1) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61d439853) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722d454839) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e334658c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10213d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4781f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x19222424809)) (.fork (leaf 0x17e2e45b837) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043c861) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x6a054)) (.fork (leaf 0x1e62dc59833) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12589a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625c49883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5583b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc3584f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844f899) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be3746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e639c718a3)) (.fork (leaf 0x10d197) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1da394718c5)) (.fork (leaf 0x114197) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2b44680d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19e31c61847)) (.fork (leaf 0x1ce19c31847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be3646b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2e45a895) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x109147) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba3546689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1111d3)) (.fork (leaf 0x102a03) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2d459893) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc31833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a224447889) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19623c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10f1ab) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x116a2b)) (.fork (leaf 0x10e195) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c456831) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021c436851) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x114a27)) (.fork (leaf 0x1822844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f636c698cb)) (.fork (leaf 0x10d18f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0xf61bc3686b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15226444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x14620c11803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0x12689c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1c61cc35863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b627c4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1aa3144a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4e01c)) (.fork (leaf 0x1762dc598a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3346584d)) (.fork (leaf 0xfa1b43582d) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1be35c678c7)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023045f8b9)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822c4568a9) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3345686d)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3646b897)) (.fork (leaf 0x10ea1b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622a452889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744a893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca31461845)) (.fork (leaf 0xe619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021f43a83d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x5)) (.fork (leaf 0x1762d459893) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16228448889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e234467891)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631461883)) (.fork (leaf 0x1021842f859) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1d439833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1141a1) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x11518f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee19c2b847)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3184b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x15222414809)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc39867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043e861) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5d03a)) (.fork (leaf 0x1e62dc59893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe618c29833) (leaf 0x12581a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13625c49883) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x112a23)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c718c3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13683c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ba36c668cb)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x10b133) (leaf 0x1ea394718c5)) (.fork (leaf 0x1422644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63746d89b)) (.fork (leaf 0x10f18d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c69897)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2644a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3a473867)) (.fork (leaf 0x1762744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea35469855)) (.fork (leaf 0x1021f43d85d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2d459833) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x109145) (leaf 0x1f63d479873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16224446889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2ec5983b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1962ac45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc59897) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39837) (leaf 0x12789e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622b45582d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846f8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19631461883)) (.fork (leaf 0x10aa13) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x110a1f)) (.fork (leaf 0x1622b448831) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61dc3a873) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4778d1)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f636c6989b)) (.fork (leaf 0x11218f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xba15426845)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3184b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1922a444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12222408809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x103163) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5702e)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61ec39853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16625449883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a23346288d)) (.fork (leaf 0xfa1b42682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f89d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10615d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622b454831) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ba3344684d)) (.fork (leaf 0xde19c2782f) (leaf 0x122894))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c4b857)) (.fork (leaf 0x15224444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134838))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d81b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1021f43683d) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61dc39833) (leaf 0x124898))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x20238440861)) (.fork (leaf 0x1f62f45d83b) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ee1dc39857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394668c5)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e821) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17627c4e89b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x10d1d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61d439833) (leaf 0x123896))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45a899) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc53897) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c66891)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee19c31827) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61cc31833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x130830))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43a839) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e639c71863)) (.fork (leaf 0x110197) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1b235c6a8d3)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d3217bcd851b3500ce0198b3285eb275c4d642f38bd61de2165c6c105950bc659f842509060b12177c93f16790bb659f8425059f121416242cd966e073c5c4827e85972bbc13182c9949e2fd452942c78d5e1a9a162c45f167d0b0e7c881551f250b0642f89a8857f3b9c1d48ee8857b0ccc26442b79d763b3a158cf2702a63ca2154cfb305510abe21284c285572e9c265429b85363ef2154c29b1f750a9e52d8a5916990a963c1877c8207038408142a3966e122c13f42a192d62d3214dcfb702ae3ee214ac1f50475073e0e78b368527275c4d2429191b623745a641038206051a147c8cd17f2232a076cb350dfa225c0768260851b20cc5678a16851724640a14289828e098441c88d2850f022c2ed8b3c850b2cdc0bc848502d9091e16f824685072b4c55f4281874e0e8c0a2427f83922cda13ccb03159a2a2458d42778f2e0982138c7e70fda2d32135c8cf17ea234a132cb41158a3024560426393f627f40a1426191be23640a3425d83f608ea12dc57b11be2262126c95d049909561a78351028109364af8146848f0b640a04087810e1d2a11ac43315ba08d2121c133026a051211cc4ed098508d64188a5d143108be1a58349028108ae042810684530d0419f8140844f3f647f44185830a38ca112c1851c61088e0c28e2e842f0614716415b82b6352210ac15b1a8d08460ad8d44841b056c6a1420b82b635020b0c1611a7508260b08d38840f058469b420582c234d2101c1611a65058e0b18d1c8403058c68d41ff82c634620f7c1631a2d07b60b18d1483d7060465b41e9830232d20dfc181196506f60c08cb0837705a464a416f82de32120dbc16f190505ee0bd8c76830705ec63a416598ce060c0b28c588357060c62a41a7965a17820d0cb2d0bbd0676598859083332cb42c2419393462ff44d341919222274c4d0418f8c722c343ea418d905e297450d418b905e297442d41898296173c48385c2830f39144248e46830b389c0008e2882fb1e043c187850f0e051c47a88f7169905b60e28b3682d70494011812a82cf021403f41639a22053468941619a5e1b0c698415f9a3e2e14690415b9a7a054469f41138226339a005c00b19ee339c0af800b02fe060467b815b194e32dc664800b19f2337c669415f99762dfc65e415b99ce32745b98c9e801706140b08181197205fc655817d193605bc645816d02be058c0b3816b02b6002c7f38fe51835002e0058c2882b7056c61b416b82d631020b3c167189d058e0b18c5e82bf057c637416d82da31f20b0c18102fe05a40b7817b199a333c65d8cbd196e329c6548c9d192e321463b818702ca058462b8c5918a6311c04a8c44830f319c08b8c60830b338c66941838306310c0a48c44830705846234181995a053c657417f82d205f464c416982fe06040b4816502c231a46358c6318ae31646298c47012631120c0c17b18f105fe0b78c8682fb05f40bd816d18f505f60b78c8882f731c40018c7282df31fc0a58c8082db057c0b48c6c82bf058c0af8c5c82c7059c0b18c4c82cf05ac0b38c3e82d705ac0b68fe51fc630620b6c00b184d05ae0ad8c3482d3057c0b28c5a82bf058c0af8c4a82c7059c0b18c3c82cf059c0b48fe31fc2305a0b4c00b1849059e0ad8c3282cb057c0b08c4882bf058c0af8c3a82c7058c0b28fe11fbe30520b2c00b1845058e0ad8c3082c3057c61c816102c63f747ed8c1082c7002c60f416182b630b20afc15f02c23f7c7ee8c1282c3002c610415f985e056e5978c2a80172cac60e400980122ef4005415980122eec005415780122ee4005415580122edc005415380122ebc005400780122e540054005800a2d740034151800a2d6c003414f800a2d640034003800a2d5c003400180022d54001414d80022d4c001414b80022d44001414980022d3c001414796622cb45a44145965e2cac5a34143965a2cc45a2414196562cbc5a1413f80162c9c004413d9532002a091ca97001504864f4800a823b2164003411990ae001a08ac855000d040e42980068203214400340fd903a000a07cc80d001503de405800a81eb1b5400340f38da6001a076c6d1000d03ae367800681cf1b3400340e58d92001a071c6c7000d0386308800681bb183c00340db8c1a001a06ac60b000d03463048006819b181400340b78b76000a05ac5b5000502ce2d98002816316a400340af8b4e001a056c5a3000d02ae2d080068153167400340a78ac6000a052c561000502662af8002812b156c00140938ab2000a048c0070aae0012047c0070aaa0012046c0070aa60012041c0070aa20012040c0070a9e001203ec0070a9a001203dc0030a92000203cc0030a8a000203bc0030a86000203ac0030a820002039c0030a7e0002038c52f001101be24a800880db124c004406b858e0012034c2950001019e149800080b70a3c0004053831a0012028c18b0009013e0c28004809b056c000404782b20002022c1570001010e0aa8000807302c40024037815e001201ac0a5000900be03e8000805b01ec000402b80f20002014c0710009009e0368004804b01ac002402380d20012010c02f0001007e0028025000d00760028021000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x11e67cf83c485873dec161438d9ef20b0a1bfcf7506fd0d8e7b98362844b3c6411242239e2e088a158cf1505620e3479042b185623cb20c3ce43030d08467208210841b38fc10642079c76081a0c2ce0903090816703820483df38140f741bd9c0206f2236cdd3076336f41d6cda9075736641c8cd83071f35bc105c1ed1ab5080e68081aa83db0e241c7820b0406348c67f81ec871f352c6a6438999d20e1665f8cd48307314c0c1422798a2060a0f5c22703d60e147e741eb83d63f5a113c22707120e147e6438983d63f52161c2c31f1e0e247c242c385863e621bfc37f1f1a0e247c1437f85863e5a1b1c3631f160e247c0436385863e52112c225071a3c92112c2b11e61088e111838d1e45088e1588f2e842f085c1c68f1e842f0ac47954187842e088c0c38e5084470e4472f4217871e39b2108c211042e061c727421787223972108c38f1cd508361068211030e3932108c3911cb508361c78e68840f081c10681871c9508361c88e58840f0e3c7334185830a081c1d88e16840f0eac7124205844a08141d88e14840b0eac71141ef844607bc1d88e1283df0eac71041bd842e06f41d88e10837b0eac70f41b7836e08440608d27040d06de6a58d50835706ac106820503de34920d5cd4b1a9d060e0de836306fe06dc0c181ab075911a635d8b3888cf3e1c5488f8882bb05340ba815c86c3000443388411041026e000836080ff052c05c809b00fd0b1e0a682c6866b052c042833500fd11960a6817702b90d365a0834d0471062e002818a8303060459f446387322e6c1cd4461873a2dc41cb445f96721d4c5e4875088bb2d04266445989962d02229c4c31681113e2668b4088971d3c59c44498e9a2ce2222c7531671001e003881288871c1c59a437386e62cf2220c001104110fe0aa8a9e8877055c5804439800a216a21bc1590a65042e0858b32886b24f459e443392722cf214bc001052d108e0518b310bf5108649d8b3c883f05340ae437186e22cf21bac37516790dde1bb8b3c86f70dec59e437986f22cf220ec1510dad106e0a5807e821f043c5994107820e2cca084c109166504360868b328063052401841cb83962cda0e3c1c7166d06e60dc8b34836706cc59a41b5836a2cd220cc467167d105e2308b3e882b118c59f4407829a1a9a1fec70316690fee37e8b3487f31c1459a43f78dfe2cd21fac15916350fb65608b4087d72b145a0400980122c921f3cabd16810f963a58b3887c72b0c5a043dd957e2d021edc4c5168107fe0a585c2837f002429b417b95060ce450b404b8096160c59a40c183fe03046828cfd19f604ec59940c1837e2ccc6698cd702f632ec0608cbc836306c459a43d985c20b9c0a043d7966e05d40b643d193422fec4d343cd84ea017409243cb801214da1e3cb3f08cd0eb61d68c64870f0e1c7d643c5870e3eaa0dfc1bf19e10dfe1bf8c9086c70d8c65043c183b62cda1dfcb3d1066271449b43bd967217541ddcb390f0a1d3a18fce97063e3a621dbcdcf0f1237421dacee712c23ba21d8ce0d02c6382a1d7cddd1b9e2e446e843a19d2e238474c41059666041c5bb810486bb12140c0427d84c20d740a341cd839a2cda0f4c163166e123c031816c837705dc59b418188ce2e7422f417f891611aa0b4c5751129058e13e8b3682c3092c11e815f83fa07ec0a0415b829215a2034cb390ea62f6c3a7404d809a01a40a0412f8d7e1e0c3bb4129920e240c0a1411382522dc40974111874a0e845a540df934a30044d0400b82be0ebc0ad816102de34b40b181e90376002c0b4817f0302343467d8d0f1976334c0888cbb19f6323406f8b32822332546548113197633ec0888c9c822732dc6528cb51996337c0898cf2837706ec6628cd319b507a666981e919be33d40058d0e875f352c6aa415f9ad2359c1d78d5702be35621d7c16f1a52082410a82019a96354a0b7c201075e06fc67a816f03d233821d7cd0b037e33bc6738d0919fa2e0c67d41bf82de336c669417b82ca33020b7c1650376331a0b2c1bf075e0ec40b7817b075a05921d8c37f19250ebe1b18ca2875b31840328c62875738640038e1a8723394c0028e54871f39844358e62871b3c742098f1a87133dfc5428f7c870f3ea419c8fa6870b3f240ac8fca83d73f440048fd283d306ec66581eb06c605fc65341bb83d20e141bf81ba870b0d8c652437f991a2ce4647828716650df659c8ad106db1ae43a5436b966e12141b2828102e6074c0e64365966e075c02c827e86c732740518c9e83933a447528ea71d2e3a647458ba31d05071659e8331053a0dea027cb37038a013c0e44361856a0b8414b435d905a22721adc339154613321acc7850f0609821a8c8e306a10d5e59c86b916722b443f7875086ab1d4459c43538d721d421a8c8e9028d0d3e50d8bf114390d1e196879905210d0e49a8b3c867f1d2459c432d8f361e7c1304327865a0c9c0a2433d89922d02035c39300d60e6219ccadf167101960328b368187030c0638140865710c42178140865311bc2398b4a864b23cc47c814686472cf441989b3120a2b3c190c93716790c6e7af8a611ec10c664d48bd513550c5e59f8467173e1182189c26d047d0c3e4e689d516990c36586891b0c762682185c7130e322d32145c91b05150c264318142860f246443189a2860b2e1c0e542ff8f26)) (q (ReplayFast.packedGroup 6 0x3021c7c1830b520e3a1c3c5a903060e1a165c5a903060b2a105c5a90306082a101c5a90306080a0b2c5a903060592243c00b090d0e36233838c8587119c161447b88ce11ea1bfc46706fd12e62d584b8896f16ac25b422389be088a112c4df1e1a08922e8c5ab1e7117362d58f3a8b970ae41c945c9828e142441d8a508b8b2cd412581b0821b2a44162410b821a2d7c08541f3908207ca210c43317da10822e1c48502ee05b21f6caef159e0fb22e0c0bf02550b7659f848b05890a1e1438b3885af0b5c16e81408b7f2d0439b8af107cd161659e8ebf057e16122dec9ed0a1228722ddc267048116e618d8f6687d33d7c1f48f608b6f060c2d48d6d059516d64e989ac8b6721944d989a2863f0c7c7458e6f1ced16c63ba8be10ee516be3938b388b4f1e142f5877689031f6c59c400b8b5212042d78d6b0b5a169c00545af836e002a2d6c5811aad16ae79989f31e6916a668f84691a41060e0c18b3289bf137c59945a782de03022b8c6330be207fa02bc0bd04da15c2019c057006600c21f4ca7714ea051a1d1c3e907e22d2a189c0bd06250ace15983a308c104ee67e813b19f516961ef83d4816b02d404a81428b4718cc31b814280bf017c2d0c03b006114664dd83df135104760a38519105e047444e40558066015401841a196721e0c0d0459f96721e0c35b8354807f00fc018459d9082050a2cdc24b047d155e1308557028d155675b8ecd1dbe15522ccc261028e20bc44e43ed93da0fb22b4c5691139165e133823a83cf35fc0f38d808b2b373c3c88dd08b2335b41c4458996721f9c3c0845e8b0b3b1c76d8ef088972ce42248bd708950bce130835905e50596669816486a7022427a422784960d4c59c4183844e012c0c145839afe1c3c6c040278216009c08345819afe076c6c043b99dce0ee4774457f966a1acc38783f88afb369c6d7457984da08fa2bbcdcf0f2a3742072c77901ca1dca190c2ef01c20c820f9c825088107c60f881f3028115ce2c688ce8ae3092c11f456b9c6a20d471b44df9e1e137c7884555896609e425a8f07096e088c2aa45638f02158a2b4cbc11135159e35b8a5f142914ae3c1852a86a71ae459a425184962cd41288353167103ae07583548acb20e44ad45638f0e2d322b0cedf1de9157e136823a8abb018427f455b84c2051c2acc83911a9155e4178898815f0fdc05783f88aab12ec79d854f0aa73d1c2a8cf571ecd153e1c6837f053611e410082a904290c4e12583128a9b1e140a3454b8e2e0fea2a4cb3f090a0b122a3c5d5128115163c285ef0ef1150e50b80eb143d150641980b1912a02c444e453f967a20cc56e83208a7714ec59f453d8492097c11f453b89160b1229ccb3d0baa056229bc3e501ba0d5229ac5090a31083e107821302d914ce0508392877f2cf456e83be819321ec43a8a1e818b031406481408a632a4420a452f9522122c465452d83f207dc26c452b8d7e1dea26ac2610f1e1352294c405017e0f52293c6db0db2050a292c57502b5148e0bb841e8a430544140451f967a173c56e81588a3b2b744198a18858f1b641634159967a20cc0ac42a58d7e0a9228dc14704c220ec46a4519943e287441785178d6e051a08aca1d022a285a28ac9af136e0a9a289c35904c2068635b844881172cf404581a08a2327bc4f881428a1f209c220450d8bd61e14285c77d17ba1de2281c82506c1078e4f7850283bb07740f182808a13297452f81468a0f209c1b0408b81162cca182cb37060a09fa282c2db0192139a281c82906c1140614e829689ff00ec064803089fb0114021845289f72d04276845309f307e40fb814089ef074c0eb8280885b05d420f442b885a10ac0a041b9837213d60e981d7028913c606b840507a913be133824b0489139e01e803089c318c40ff44df87e6271459e44d985d20bac0a044d793ea27dc0a144d585221e2c13044cf93ea133641f844084f33bd477b82bf1db63af47634159967a26cc190410f936e05643f6827882132ccc0878b6b0211085e79b8f13042d132e7768efe89933b0c76e44c79d863b5a262ce9d1d65130e7398e86840f39cc74641bd837a081a236cdd51bd50ec66ea8df0875b36ac6df43ab9b563712165c2cb1b3507b60f68d76872335746bb438f83da35c21c4cd5d1ae10e1e1c3846d1bd90e1e1c383b11bad0e1e1c383ad1b810e1e1c383ab1b590e1e16583911b390b2e105838f1b0d082e0f6820b1ae5059e0a580130452059a0f6c20303da357a03cc07900ea0b2a1c2cb170b2906ae58a85e282cb059467581ab0712340a101c16504060e1467642c385860e1a23dc2c308f50e361c6847a89833d747b644bd9eba3daa25dcf5b1ed512e679e8f4c896f3cf47a544b59e160892259cee51df512c67718efa895f3b9477c44ad9dc63be2254cebb1da112967498ea889433a54754449f9d263aaa24ece951d5512660c38e7e830b37dc0c244979bf2061224acdcd1bc1124e6e58de0891b37346f144879b4636da005c00b1b2512060058d9082cb12040b28cc2890332fc66c41eb9f8207aa10acfbf03d508267e08fc484033efc7e240c1818235ea0dbc0c11af1002e060800b1af905be0db8d60818312041008215041203040b78d2a890306dc6b2447d836e358a0f5cfc303d50a6e7da829a870f3e941c3447b9f460e1a1e2cfa10789) (ReplayFast.packedGroup 6 0xe1a0b2c67f02c90bde34782f6890f1a3c243400b8d1e002c6d18db88537077414d42a983ba0aa2351c6511d6d1a863478da08d3f1a3c6cf469d8ca23ae234dc83b0a362f0c468469993b616342ad469793b60d1e2c788ca84ef0d1c13b82908d2b2d042278b8d07b515363c1854c8d27376c6d383ac8caf0eb41d8c3b103dd18de4eb8660866f2d045688636859b0cdc482837880530f8c60686568047008c01482cc881b10340df4691906619ea265cb41120a19020efc4cb1d0507767d78af91f6103d60ee81df022103ae07a80ea8d1f36542d78d968d1b2cfc23a84168d1718647ab468990ce21a40a1468794ba287a236c46d03791a1626382168d07024c468426984d2092c05e8244841719fc673813b04151a0654284148407080c33fccbb01b232f215ec4ed057917f62d48e8e8aa718d42a941a7834e06ac2fe467d8e521cac0a1467b967a26cc177454f8bee256a232c475082910ae215846487670ecc4ba854e8cf3012c024889a8c1b2ccc09a860c8cef212446843279d2e0c9c74c46758f16107224bc333092d19ce1588f428ca70e4c5d28394892f0a041598399012e05120f7c65303dd06f632981bc840b194c10244038ca6125a0c2c65303090e5e1978393072e100c088454f8a9e0512260c7830f0a051a1bdc2ad052d0d4e7a782111eae13042e9831b1ecd0a7e1bd8377053e0d4a21bc4d3086d1836599804102110cde19b890916790876488860c8433087410c816c85072d04482828287cf2d04586891107cd15f64eb8639136626921d7cddd075e0edc2be467196720d6422f466f80c6044a336c0e1125e24b42eb466b967e11d420b45bb8b762de42cb46699afe1c5c6c046679d2e23b474c4665926224bc50a46639496302c52646619366217c18c444386363d8a1fcc44317820fe232fcb390b9e1cc41f2465d9366196232dc2870891001600281468c0b2c34302465993a60b02192ce97064a3a6232bcb4103ca0f9a32acae70f0e1dda329cdfd04b237ea060c0c11ada35d2328ceaf1d5a0cdc4848b3c8c9f1ae4419864d942a302c50b422b96660504062822a82cf186c0b3464b94322fbc50e41d983b207545a5416b880a05aa324cd5907222cd46c48d8b0b0235ac1c445ff95ea0022150cef11de60ed476984c68483259415041e5866e241459e41df83be0794140423d847a2df4120449595aa10ea246c495091a373c6e88dc7172236ea2e6cad1142d15ae59c8ad10a6d14ce286826b04c2135435f877b147228cc14745218a6a142419c8bdb15ba286c0c68835028e14841bd4513891217fa25cc4ed0a6512de2898b38844b089425c420d844a12da0f7c1ef041906de0db8d8c818303046c744b98b9a12e2108c5cd1e91061e108856b030e3a022e8c2111cf916a61088e7a84473c2411142598b52096459945a9966a1fbc59c4081810217421f6c43107d9017e05d805e83e721740f945a187da2d02167c2cf167d133e48b84ce8a07240c281450793de141a273c2df09cd059e00681668a4701742d0442785b2109c2d4432791ce0c9c476854e885310a4291442188422cf22f3c7230b8e179c0ff44078e521ab436c840683c7240c0f141a7850e069a1c8c47d0721191e0b187fd047d1916198839e87ab1c8c1ea464382c609a42d8464195a60f8a31fcaf107c518de39683dc8c6b3c1c111463180c200c22e8c5090d6e2862204c6b1080d0cfe59c833f07c90f562e781e881a710241ea40cf819e034c0a0412d82562d9409644b5896a12da2d0c0bb0b410b2e10582cb05ee16046b542b18ba23c0c158462f8e6a1ccc0a1462b8c5a064c4d9862a89973a5c5d18e98842f132c10b462d92120ccc59e462b86662cf2184c865061111665a083db175211622acc9d30ab1042e0858b32867f2f8419f46299b760edc6e18dd884072ccc66982028aa70dfc2e685528c4f2ce43c1844a8c4b243c489814283d3244c2fa81fe837706ec0f44623801a0b7c01e8594875f377c1d78dbb1b8508ee1208b79047516560a080c3006115de2ca8577028d1886067861c8c3f2cd412581b28c3b027420d461b817202ec0a046198b9a3d1a30bc2bb08c10fd63ef8a7f07e918565cb8376824f18f431d8142824b04945bb81268c2726ec4d983768c231f6c1f2460f8e6e18365788ac88c170e645cc83968c132cf41bd8b6b06e9181e3fe8772850f0a1c5994603966a11d430146058e6e2bbc564400392f6142400183b30289180e02481b08c03090c0894441908a11022ffc47f022117ee09781468bf32b4456445f3966e072c5b281cc8bdb218c28745e9937626cc1b945dd8bba2ce22f1c27502d917864f68aed159106d623481b48bbf1f6c3f081b28bbb1cb41be45db8c7a0a2a2ecc3a11d41175e44e80b10232051a2dccb4103ea08e2200c32f019610042d245ab826e04e45a545a986620ae42804335813e0cd21f9c3df07e6217c18c42038276080a1b8cb3d06e22e941b9455593ae18e44d0454f82a2051a233c4671eb213042dc854e89bf119c26f85ab1d4e3ae4750855482df16a46b68b37166a35642c0816f1aea36222e9c4670a9d12d626f84b4842f16ac26f821686c7119c1b142b189be0ac223ec5a908f906f62b581bc841b15ac10642118ad6084224cc56b093106de2d481b683db16a40b74183830616a40f640c18b52))) (q (q (ReplayFast.packedGroup 6 0x1af641988948b3702f42cd44c39d060e84261447991c611e2357c2db0d5d1a7659f82470cd51a4e6d786288cef36ec35e45d382be1bfa29cc2e907a6057c1224421841a3b6c25d85d2864321ac20b42fd90ba218438642f795ba175421040c58642175c1774057967e2cd459b8b3305fa09a422d89f3091612144d9883315222cd434e808f00ae2ce456e80810189015e548848b090a1a747698dbb1e7e3dc418d83a11e9e3a0c59a85811ab207b4060800b1dfa2ce46d283b700ae36cc24987190cc2371c7ce89d719a637746738203041604ec1c8869f05ee1a4c1d682050762061c2e884a51d1e3a9425484df1d1635b40de8e7885fb2ccc59a826916722ccc59f8b3705fa2cd44d9883315ba0d1405f84050cee14e417482eb02bd14e642f85a50a72171233bcb350dfd0efe4eb87fd0a1a141a062c345085e10c4062885f080a148c29486af0b4a0cac1df8539013a0a1c0a382610836226c25580a90cee1b3217ac63905e9141e13085070a35171620b8713150a159c13045078b1a09aa17ecb3f15222cdc245848516721c841db8d5903da03040058dbb09262ccc18d850710be0e847a78e83166a16044d98efd1b4a36cc6e38ddd00ae1c643308f9d13ae27344ea8ce7027605941c886d71b5e18a41028187094a334c16583ad076217447478ea509521cac17e84550e4e268c582871f15ba20cc59a81fb03fa1ebc123859f077a098433c889d0b8a29e4394472b966a1bfa394c4690ac60d52393c12708121f0a17eced31ee21a347378e7705f9015e02b8b348dcf3bc4111469d90be274c4238af70d3a235435f88df04c2093437346ff817a1bfa390cadd10be26cc41989d3108e151c390472385b61a32390c69d11aa1afc1304713882e1a3438940d3817e034a21bc5d11d1d01fe0fc807e84af095c21b467388620cac30ec22f0c390bf67458f3f09bd0bee17e82fb0209151e4af85468bff2c2c4ec85fe8c1f2c34567885f1066133c30789f70ce51c765e6877c8e3714442f681428e0b08343824719959e1bd2389ca8511391b8e25a86e28e230adc35086e48e1b050c28886b1142d1c2619c8acf08b11a960af824b0489187e38f854d08bd0aa61d582a88343167c0d08259042b0a1c082420184020852047c6a5011d0586218842f166a11d402480c302c2187c0e084028e0f12d413c86e28e0b088c36346e1819e1b82381c447087a114a380cbb307b51bfe12586e086d3134c1b446fd82ca0e2237dce8f0df33a9435046d1868a1be22e9c5d31de21b447b346f989d2114a35ecb391b4a0edc35e46f78de23b7a37ac9ed0c091bce4e986608d3b2bdc423866286d32ccc1b4836f09a216ac085467b9dc23bd2339c1270ddd081e10383a10da910d64d9867b179210d2311cf5f14c23d82215ce771d4a3a2c35086d51dbe19ca14fcb3d07de0a7a009c1fb002610aa0b3c013002a059a201c011001e188a0c3c403030d06160c281868933100c24c429b830a1262100c29b040112a634e84a88de31a7476646a18d3a3b2a0dbc1b70d41030606086a0840b37d4102469f9b161a7a266c8fd099909a60fa8268805300a45a042bd857a2d02040c08d010115c64838570881327c420445c38b862cda163c73313e21b0416346518ca21612339cef51d8e18d476d86191de219ca1dfc3df077d1bbe4d985b48b8316ac2e046ed8d82181e2fb86068dd737641d846e98d821c843bb46e78bde256a372c4ad1dbe12d477a86e38c6a1b1e7a78f3f06361542324c6350d8d07ae1bf81ea82df05bc34f43c58c921a7a154c3b71bb1082621f830e83d70b0c1b1829b078a082415481ea8ce719cc23346e184da09122e4c50d0a56051a2c3cbcb025d07be1d081ee8a2f08ec11f80c702bd024628b834e811f0244041808f0b9100ae015810683ab07542c3419d80ca0672204c72108111b467ab82230c311a8e6ac8b35166e35b42c086d08bb3176435146df9d161b52366c4050d991aee74183a10d751b766f982048b9713a40a0822f0b951b5e6c4869e86970d2c36645718b9e15c236acea10d451b4e024861e832726cc09381928da30e2417b46cf8096012444a45718e4615c20c4c72303111b3604e83928d971afc52f841d8d6e1e0c20e46c985ee36c2363c225056207721dcc2f707590ece7738ee907720eca362c3c505510ece4bd83b28d7b0eb423641ef9da6371c1d78df3040a16a46e18dd909423a3c6f78ea503de1a7473b84a90d773a2c26f46939b6236ec3148dc30d250f366f781ee870f02841e641bd870e06f22a8c4bb0c3215442e946519d923b6c15086511de1161e12981b288131b04204432d80ba02ec2734277865a09da1c2c3850b0d131605081248987130c262442192be10821b6cb3915ba0db2359cdcf0f123742357c34507c214a206bc0d70abd08e61a282388d5b20cc1a146ab82c608ea354c5ab02251a965ee86a4899b20a426646a793ba0022352c083011e1a6a343c8310d0d1a6e2848a55059220ec35f81468d1f1a6c0a3467f91a22f0c46a4651857e3af223cc7850f06158c472814688873d3c7a98442878311e41544353878210fa0eec1dd06a50b2e347867f0595119e0ee846689bf19440ee84de8b6f1a3c33f85b68ba707742e944c58ca21312254c65109510ade32882b6830719fc0c1438f8cfe0e3a1c3c67f0d1e) (ReplayFast.packedGroup 6 0x2cf419a8b3280a707c42cb4045836a192a012c2eb05d207c4586802516721cb42f04039852209aa012c323029a0b6c4358b390e5a2b44029874d0fb61ae4541835501da2cdc19182e316721cb4586805304ce2b4435c886b07a60f3c1e48039167a0f945418175078627b4022845b086200940e98337142e0a040b540ed832a260c145857501d906564f687db15a21ae458687430bf105ae41a82cc80a72ce4568872d10d60f3c1e482e306462c341e18b3500a627b4022843115de0faa022cb3702ba05ac4c7804482d727b45688604808b2b4459b817508d201144f6864b14ba05ac4f68ad10e5a212451484b904c905ae0b58a91039a065c20c416b88d22b4439688d5051e237c03284c101d6073c06d8259032a0852029c275166d00e6586890513660bd40508275025a05ac59c890502ea2c3439684cb044200e41f6815d00a60514307806a86470f3c1e984d9013e106c1438b33066a0c8a265caf909da132a21ac43516791d561488753861e09aa0b5c0a102d50dee76f86d506f51c164f68ad10a690d6e57c835a87bb0f745a0437b9e7e3b4c13c85850e090a6614c837a86e720d41b947518e5a2b441f5474f80ca09fa012c1cd004a05b2369c3a706ed188604286208c7f2cd423a86d28b7f2d0458689110c7e30342df474d96721cb459c86b90fb615aa3a5c08500fd177614385dc8bff1ff454785fe8e931ae45688a1c8e872fa43b283548e83158c38f850a8e7f0afc77a436d86da2ce239eca85082d1a5619c8ad10d291cee209840513491ce61ec82f08883209c22047258b5e07d4132413996821c945778264825704e41ff812a8e67104c4e9839887cb0a1c24083e48bf31cb42fc4027804e0a020b3c16716711cbe30d814100ba044a395cb37090a0acc1b28729966e13d40a281730be5173635c85cc86c3098c0a1828b06c11c9e27b829e8df70f6437d41d383a605c40e647138a82051a1becad109ae2b220b3c72d0fb60df204ec09d02cd178656889110bc1197e0e586c3060a110e3fe85b083d73d3c7a28f5308863da40f540eb8a6e03ac0a3461596722b7432f84d687af2cdc245806307ad05f638988ef02f9026e217809a806f030c3934035806e00d41cc4375967a18541ba467788fa2cdc6b68d750ced0ebe6d78dc9075d1c9e125823e812f007400c809705020e62198c331057211820eac1d5166911ee7b3837f08f5034e1ef80d28e432cfc2428425078d1c6659f847f08de10520b0ce830ba205821c7cce702760e3a28fc78d09a9130e73784c288f711ec1e082008a1f18b448284e9089d112659e89070a3d079e420850e83c335fc6c08b3703ce07821f3cb4115da0f9a06ec2810c11036e59c8ad10891001e06d80dd000d1c4e2b188f102f91bce54186bc8ddf217c37746b591f61bca05dc1630d6900c605d80308e0f241438c427b87c2095406941bf84f606fa353caf30d4d074627a81d08df7017c0a046f796722b74327436d8b9e0db2376c527015d0f5e13a83d68d772b7432744078d82101a141cb410e5a2c34141464f9506193a31fcb410e6e18fa0f0c1e1028919065a0872d0c8105a64328168850b09d414243d58c760f5235ac6c302d919de262866b8b5a1b5a1f1c06304ea0f8a333c77517ce1dda324c6b514be286a2e2ca831802241c094830902d11036272840c8b232b74386457d93660c244d4417f88ea05fa262c3910b221a7a1f1c40f09890aa66d28daf05522ce21eec3e3181e0f722bbce83094a127c74b8e990cce3a3c47385a90aee11466ec8204859729545ee8a50855b162c46840d781ae2cfa0e4caf70dd906e62d486fa82c33a3c76981c8829f1fdc3bd40d796722cd40b08b3708ea20cc5428add08aa114406b871f0c92015c4848903120e300442f8b330e1a227436785c502920d640a785d5077a0b2c2248259052e0ab423481b882c319ac7ce80d7166e192402b8b3302c22cd42be845b085e148c2e9457d966a105c17482eb0ba505865998f710cee122c42f88fb1dfa2ce456e8dbb1ab2369438f8b350b022a4410183910dae36bc31481610ffa15f428689d70f5e167c2834677882e10bc59a85230ba50efe42f871f077d0b2e59a85d282c32cd4673813b02c20b6416f85d282c3122c1d08e8316720edc6ac81ed018236946d98dc71bba002c2498205030e12942428b350b0239bc2d48cd31d1e0b2c75283ad09520ec473b81611ada06f2335c649120a015a324cb391682035c39b8aef09bf2d0458684ca84172ccc669820a840f3cfc7698edf09661c1a0f7cea50951072673783a11cee3a9425486ba82c33b4c7378649040e1bdc25840d78e26241447d8f3f1f3a2d047698b37167e121459a85811ab207b46b68d750dae36ec0608db51b8e0ebc005848d1bce1b740c3848b1d063dc459c8da51b5e18a41e685d11d1e127410186a30cee39e40e48e8b0952058459f848b1d06379c6dd8dc7075e1b7459c8da51b5e18a41e685d11d1e3e745a08ed3090a0c6c7a78f7108b6035c3918efd0742137a06bcda51b5e2ce41db831b1ee22cfc6f381ef1dfa0ba406b41618e4219ac0b08b328e433cfc737820709861bc43288edf096609e438240d785d6057c06b46499cde081c26186f10ca23b7c13c86488da71b4c59a471380ae16845a08725167107be7418dbb1cde07ba366ca8508ea)) (q (ReplayFast.packedGroup 6 0x1c8638f87fd0a191c762a180c48c5b28b433f45e396820d1422741d9966e07642f945778c5a07945a0448f966e018c24785e28a9f2bdc2a7451b89f6287a26fca830aad0ff62bb83fc88cf0984135858b0126146c27d855685bb2b4416e414f905e10e44ba83a91679005e00b814f05210b0679f8f4308cd0a8e4eb82c0803f030423e8202803b018c151401b803e007400d84850e510a0e5a08283181e137a28ec6b10a391c4659a807700e62a0c2ba82cc8c832d0447f86408d4f2a3c4018b0b0d4d11ee30c847a8e1f015c59e470d818600ee0a083d9007618c2351cda5075d188659b827f04d9149620989d70249095e48d825689ab0ce45688458892302f4599440d89221032250c3330282057c310449d893a12840ef8e8e892f13a424b43c59b4a0eba154c54d0a15005610183c50d460aa2007c00f05560e2400a815e87132cfc245852485ff080c1c4413f85b20b7c0af401791ba236c09f82ff09a9003e007801702bd1c0617482eb02bd1bce3698b3c8bc72cdc0bc85e28ddf0724312451f905e29742fc43cd9bce147c1e646e39aea1b5a260c1290cc10816102851e85532ce46d282a9098207d236fcb3d0222182214bc2d9052d000e001852887d71ffc2b140f395a227b41f540e381c603cc1644191824e0642177cb3d11f60bba36dcdc71bb91b4e5a084e906661172368ce8307421b7a29dc4490e1900a60f2833300510c26195853a860f26ec4d3830712360c222f2ce6f0b52179235ec0bd166510b62168b368d672be42e4437b9d7e3b4c73783a11cee3a9474586a106f5179679f8e8307423a3c25285e4887b27cc548843d14a91aae28482ca855f0abc5a0469380be2cf2348cb4109d2017a1f5caf909da0faa216c177039a065c20f417582ea10b40cb81cc847308e45a043ed8b1a0fb233bc0bd1665195e05688d48c9f051c2a685ef0efd03963fe85f701c918a659c872d06a9187e0ed870f1669183e41781468c0b0194548816c8bf3287c5ed8a1a87cf0cac4f983e68bcb3a9438845dd967a0a041ba44c5952210621fbc87d10f60fda149c85f05250ec62db8da5075a080c26282a916721acc1d845c7950628522d0cb390fb60db2231c07300ea1a244e988ca81132cf404486d283671c9c0d9411b8d720b3208bc5c306d6045c08d84628b2f20d428489ed1431155643582db0aa911ee7ab84bd08f515de5ef83fa8247232c09188d2836b2cdc02e81b48613168c18489a48ae72cd433c889d150a06c20c9c12903250abe27482ae807f0b7c01f40d18ef603443b9456d8aea1bca19bcb4113da0cda2aec07306120b92221c4430d5616c22a2cb3f07b214ea179c50d0a560bcc3474539877e1ff42954525967e0f64162452395ee211c526403d818e00f4318451f83ea2ce46d286928a072cfc21882db082d13ee5428a91083113d62a2826089e32a1418b44cb873e2cda260cdbb076e195a159c4e906660aca25cc059022512062e9846585d6148a22dc3391556113a22bc86b05d91156542872087e32a0c2e643cf87e22d021e5c41107950e7e06c839f079e07d42778b32883711fc2448b4a879f1f0c59c8409079e211c31d863d0c4a1c6a1f6c8df04d50f3e1e78b3d0c7618f459c85110a060fb409343f1884a0ba4175815f01d90f3e1e78f9d1da636ec1cf8333057e0fc477e86390c7618f46738b3304da059437f8b391b4a11f40fd81fd076e121c0608677092636cc1d78daf0c52370c10281870836091c1ec8e6f1d060e842bb85a91d1e3a9425484ad08b6004402e872f026614441f681430a063afc3508edf1dea18d41128f7108661b1c22a84e90566115c121445b873e2ccc59c87c30ba60004204812688af05cc0e844339ee20a14363441b873e2ccc59c87c30a46174c0008409024d0fc61cf833307e20f7c59943f189e20ba417585d31665009e0138376879f0f3c57787c716720fb42ed85f887db1f0c20443d384da0ccc20281d70b490f3e4fe89fb024d0e7e59c863b168218f41318ad102710dbe5a081e5065e168459e4349944e3d3a1a0c8df0ae50cd64d986bc864715b42c5815a829b1bdc0a68b3485ef3cfc77084b30e7e1b8a120c5ef0482256a17ac2bf1de10b9636d852485bb2d04380833c85a30aec207839e859b2cd429383f685572cfc17382dc850b2cfc2428425083109ee0b586f71669099e19d80d284cb0b6c0b542578b8e17940ff408d83ee07e41ec407d967a01f4046824d11fe10ca110ca2914460a3a10ac26104d506de0db8d7f018207b46ac8d57171636020cccb33009606620f3c2d104f5075e175853883a7187c59c41cf8902177209fc13f0a3d06d61428b36832b27bc0f3417f93de11020b8c8fb0ddd05ae2328b3e829b0b4c0bf414587e2095a076c6d11681027e17b8b3c81371c8c59f406b8d222cf202fcb410556114a029c3410e95011638e877a80830d2404d403585ca1572012c2e700bd004e00780128033007c00e81e080072cfc59b83d305d20bac02982eb05d22cdc1e483cf07a600945a084fb09da14b44f9845708b60cac19e809f08360ce414380350032006c59c8b33066a2cf40ac89b30c9e20cc47d8b3506860e640eb80410006011201acb4109da0cf459c809f083613b4076828706722cdc4d9864f10660dbc59a834302b2252401a806b028a13d40b885f281db) (q (ReplayFast.packedGroup 6 0x2cf459f820905a620cc0b489b310d6120c00d80a313da2d044f889f300e615b459a822903fe2cf4104886b167e0b4c0b480731066006c4f888fb047a27cc278423d866a02542be894b086a2ce2114c4e9081e0aec1c9841909e215dc366889d012a22b42be42278a22112459c420993e62cfc24182c483ff2cfc24189f3058a006c4f68b41014607fc2fa851102922cfc170815f13da27cc34841ff89d2103c15d8652837701cc344834682d32cfc4f68169079d03562ea80d513660fd20dac2610d060984156855682d327cc2a48b368237113c59c83390d72184207bcb3f058a0c5c17382e1035a057c2488244816b0ce4326406b887625ac4b3814680430d64347401b93da2d044f984e90042144405a80210a22006c38189ed1682290451d85af03ea07ec3bb8b390b6203dc3c287870f06190c035835910be27cc4f684490da60ce40a5811b167e28fc51b8c0b13e61ae4541864d105e051c2bd8897136e0b141ec88d10cae02ac104411b966a166c59940b580be112459c406b93e60602010c9ed168213a400d8703147e290451d89f1146e27bc60589f3029221a401089d300d616bc0fe81f503f6057c3bb8b39045e0ae423087830f0a0d640a781470b1623442a28b3680d72d04274845300be11642bb8b3d0672106411e8a8500d605643328227166500864348073168213a40108b410b5e07f40fa81fb0eee2ce43c2878304c223542a28b368043114c02f80ed08b215dc59e83390832060454283350afa02d40ac401d85fe0ee200dc85f166e290451d801b02c609d42d88b388037007459e89ef00362cd401089f30e060602010c83313662a0c0b485110c5e168200dc9ed13e6302c51d8a410e06006c00e802081cf05dc226834b02810106130889b0ade024c0a388d1029e185a010cb3d166e2cfc5a082af0e120a140c08577150a10b40358159045e199433681b501ce199a00ec01b13da27cc348401b93de27c43818b3f13da2d0451f8a41147628dc60585af166e01043b987770042144434481bb167204bc00d8149167e109c0af401b850a2a1408d83590f0a058c00d836503fe235c00e858b0b31046e59a8575023500764d7801c83ff104c4e9849683f311e42a641c7812617a200ec16306b226dc46a83eb003a29e41a941bb967a00844f88689147616bc52080410eee2cdc38189ed168227cc59c8189850a0604542835902f320cc4d9889c81c320cc2e2402180422ce202cc059166d025e01180f500b3073413f817300b20a02011cb37066211840a0844d0995008651d85af148201043b981630eee27bc4f881270e062cfc0c480210b8601940dd8a3f146e0a3c5fe835911a100864f68b41167a0ccc274814b02c61ff459b8b3f147e28dc01089ed16820ccc274814b02c62cfc51f8a3718160ae442f835900460f6446888d50826274c04b839d0e56053c59a80e10a99008e4f982c48043050402e804f02da11341768b3700ba21ac1ec802102260d6401188d50502274c23040e195061ae42bd80ab07f901064f68b41166e09d40bc8b3f036a07dc0fc8703147e28dc42f81c713da2d0459f81b509f22ce40fb81f90b5e27bc4f881270e0628fc51d8a3713e611241148695168206d411484eb089e134c0da8229166e09d40bc84eb01420384020835f05a1071e288816d091e01944658463082602842e540e1857208a459b80e107521d0c2e5841308220a3c07a81c681c3217c39984610c8a235432b8913080a07fc4ad865901c221ec43a85670ab5071e03281c68e87274c489895a8e73274c48989a08e072cfc2428b36888f27b422389f300be2d043818b3d12122a0c02b470b8c320ac4160467594be1c2c33a43d1882610141e841d1890a074239bcdc308a100ae017802a82cb059434f8d6d0df9060e39481828d433a9c35046f19d4e1bc2254cea70951174675286f0893b174424e47358ba23a422d4c5a9093906de0db8db2801706dc00540c1818236ca319c0c11b6916de060800a875716dc1d543ad8b6e0eb21c8c5b71b61080e101839088fb080c23e416582ca0e420bac175166d13365418736860f0f7c18344018e722cfa1fac4cd16790cbe1718400803b007459b42578c66095a001c32f00050f2e3a88b4084e709cc1e5436f95b20fd216ac34506dd09961328b3e807b0b5401e455d80ea157200dc01b166d13862f8873509c1065642e81948e6f1ae4284883315ba2882391c86302ff243c0bf45b590be16d208dcb350fb6046a0c2c9ed0271007e00f8de70e4636d40c286dd1b4a0eba394c16508f91c9e6dd83b70db51c8e0058db509191ab6673813b03050ff61fe8b348b0f161c17945d99d063a2c2ec43f987f22cd22edc291169a2a3446a431990de221c18c45738fee1d02131c263167d132e02e816c86fb15a42b94263899618ec31e8263161a2ce439b8aef080e176c1be44cb966a132a1a4cf4f069228bc46a45e99132225c41a85e88a471ffc00b42a189920a82001c3df00050d36482834c83232c340c844cd95ba1ab206ecb3d0666037217aced30b0907ce75f8b3d09920bd207ec9ef099a03f40f943c78e461ad4234872710d60b8c47d8b3913a62a142628847078e20cc56e88d50cae236443d8547028e142459b84850d7e148a393cb3915ba20cc326472388d22ce456e88330c9a1cf232bc6571195) (ReplayFast.packedGroup 6 0x21659f8084818b20cc56e84f10ace26cc419834d029a217c27880c48437144426640859666021435d8b350dfd080e0f187210b1e15c428481430a2214720efc093108e20cc4d9885f113e226c20e8a8304ca2cd2059c9b305dd02160598b350fb62a0c35c80ab0e22021459e833309da025c32688270cfa080c4f981de840713b4541805f0e9a1c120efc097088d067e59a87db0afe187c32486d907f6189418c40b396661bfa04ec6bd09dd0216669847d0b6e0edc6dd8493033e3bf475f8b3d010a2ccc032809d16661bfa04ecb351aae1f6c54186b9058e026405587111ee218cc39380b31da60afc199820313e610bc21880d51e7e339c04e861b0216060c195818709ce127473782b7034e12b476f84b503bd02ce38f80eb082a049c19980b280f32b4437a858f0e420a2c284807884071c7c26a835d066606941ed41df9dea18d4363839b1f3906a638f85ef0f0a02ea059caf7034a0f6c4f984110a3e0a840cb814703d202cc09741a5867219342cf85370c1d067e59986ff0e3e2cf41ef833b166a1f6c54186b9015614a404e82eb0656135429b85090d721f6c38f84d50b8e20bc2a68354833714541b782a6832f189421641918436087c0b641778d4e18e437787fd0bee2bdc2da8539136e26bc08aca8d0e810356390871f0ffa109a042cb3f022a02144d9883310be03b406a866111560d4c44e4115967e021442f8b3d0666080c38f82af022a2ccc37f4115966a1f6c54186b90e9a043c05587110b3e18a4223814709ae1e1c3c0882f061a2854538830e81d7217c0ef811501d505a620382a0822b27dc0c841098c761ce2076ca85050903ae38f8ad1161a0872042c109166a1ae43ed871115062cfc075808510662b7421280ed0892135c50b410b99a62ccc09d8dbb076104260758833167e12141328285150a1094162886b010a2b740768905089202b426b89b30e39039e00d8534815b024c4d986cc80f702b403d408581d62cfc2128109010a039a084cb350fb62a0c35c871101da185414640eb967a042c19d82030e3e039c0b480ea81cf019459f828516660e142428425058a0ba408484e9080a039c0e5410b967a0cec101871f02d20214075cb350fb62a0c35c80ab0c9604540754085967e1094042839500bd042659983df032e067c0cd84290455021659f8425050a11cc2378b3307be136c27180bf0b56042c042822902ee107c0d281a90211047656e88330a8626cc47d85410a8e0472069c2e301a5111e325811501d50e1617584fe8333150444a819d070a0662009c4fd0025110619584d909fd10f64f8851c887720bc5104435811e147c5428530885b179c0a144278a6a147c359809688472bdc295440b8a222bdc20582a0883b2a4424588d4882b243c0ca441190c6243c220440b8d820b221ffc1f50cee13ba1fac0530df50fae35f877e878f0e442d686c882bb0f1c0ae43cb887a105213dc27b167d0e6e1458ad10de90e563968b0d0bc10dce43d897f11a90d9e2fe813f1cdd0d96419859086c317e419c837286bf138c20581be857710dc15d41a79cee069a055c0ab01520fea13dc48b04f5069e39a81a686bb0a2c37a41c5870607121a9cb3f084a0d721a5c577135a26a4586834516810d1e4f9868c866b228445589a486632d042748425089d0c8e35b864a863f2d044f683ca85bb1d5c3ad854d1076198a168c8350b2e0c8c1b042bb8df20c7c35042b99dbe12bc77a84b50c6a11ea113c4c9044e3bdc111820d08f50ab626e84d108b90a8e59f848b05890a860a18625108a17b2122c39517520e6a11ec33915ba2b44379422989b20bb203dc0a9113101de03d807705160652113c2a103e500d637b80351669082605e857884070ce416e41ff89e609ca0efc827099d060e09d818300a211441028dc30dfe355c1c841d99da619420dac1ef026a12a20d3c6f90d4204d60ef8e8a81ab24142bb82ae819b1ae456c8a810c9902ee3bc80bb0ccd02de09a84b88133080c34f8d6d05fd025e19c8ad106790256140837680e72cdc031826d009d014636b85ad02c9010631f80510c05006e00d89f3166e152200dc9f318162904039886b166e2cfc242804113a6006c2f785f50a2228fc51b88cb00ca2ce4136827f0302119c30f841c80832cdc0208b3d167e27b45a089f309d20ccc348844f09a6015e19984e9090a09b413981fb03fa025a020cb3f13da2d040208b9d050a2cda020c86b00e605a400d80a313da2d0451f8a3713e626cc04a804109d20ccc04c856d166a015c05b873306ce143a05bcb3f1196024c59b86cd0509015e59a8b41066613a436984d309a20d9c02b839908c210441ff844d03b1010643580408133028c4f689f113e6144409480b713521ccc1b3844e812b23ec4e9865d119602dc04c8510808327b45a084e913e602542bb8b3913e2116c094801b106626cc51f8a3718162cdc06a828500822a142b34095906605a44d98073003628fc51b81ff0a2208240668227034e006c4f68b4103fe144410480cd136615b459a8b3304d227b45a085110b5e089c0b48073147e28ec51b8095150a0a1459b4095967226cc2b68b35036a0cd4295859f012a058c2d987a50b35069e11481b5066a025415184230ace069a114c9f3150a111c20c422795ba2ce2104c9b30a7e2ce20ffc449167101ce0ff822703fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2cf415f84ad167e3dc423a832d06a6010c7ce8f3f096a1b1c31a8ef51dbe1be41b3815f085e1a32054c0a9167e0a1424281a300ca1882054ced31d7e2cf415f83331ee202a47ce85e4815b1ae43ed85af136620cc338856881530b1c42f8a830d721f6c56884a7039e18a41cd8359038d029642f8a830d721f6c2d78ad1094e073c3a686290b3e04141ac89bb0bd201ee0548598805f217c4d98833058e00bc2b480e111561982017cb3f065a00ba021c2c7097e27b43a68aef073613142c5869a805f2cfc0f182c70d721f6c2d785a10286162c0e982350d1a0b640af40239666021459f8065166a00bc011838516662cf419d83df0a520ba40af40239d0602146738cd3166611f435680510c661c9c1028015086e008c1d0802f1d7e1be459e85b7091a061c24e81ef166a16046ac83b71b7604ec7b88efd01d63e746b681bd1cf23a2c36a8ec71dc21cfc2598635044a010c0ee82b103e6044c261402f9d0602146738cd3166611f435680510c661c9c1028015086e16dc2468187093a008c1d081ef166a16046ac83b71b7604ec0328add136623ec35a83b51066151c03d83951ada06f473c8e8b0daa1bc4257802f0d5e2cfa017c4c31d923b8400a8cd3166604ec6dd8ce71ab22cd42c081bd1cf23a2c36a8ec91f3a0c6c7a78b3f070a02fc7b88405068a3cfc1138ebd0b4a0ba40af4023810a2ccc59a8b3f00ca008c05f8385080a0d14052808507423a0c00a8b3f1666008c3578e6f1cee3a2c36a8ed319ce334c23e86ad00a218cc3938205086e1bc476f82790b6e12340c3849d03de12cc59a85811ab20edc6dd813b1ee21c1c7ce802f1ada06f426181d90446089436340a5967a1694174815e80473a0c0428ce719a62ccc23e86ad00a218cc3938205002a10dc2db848d030e12741d081ef1da62cd42c08d59076e36ec09d8f711dfa045c77e8e83010a339c6698b3308fa1ab402886330e4e081400a84370b6e12340c3849d00460e840f7885f1da62cd42c08d59076e36ec09d8f7115ba26cc3838f9d014a02b41168b3f166a11d45998049036211a419f8287020a0bec18080d702d502b67378e771d161b543788edf096609e431a82251ada07740de80ac822f2cf475f82bf0df212b476f8ef50c6a089418d8117167a2cfc59a828508e6015a08bcf4f0976044c7378e771d161b542c2822905622c341088f5703d635b410b81bd0986131a089cb3d06662cfc59a804908ea07440ea81131f3a10ca089cb3d167e12fc253841703020be42898608815b0ac426181d8814b20cc56e80ed04ca1ac432640239d0602146738cd3166611f435680510c661c9c1028015086e16dc2468187093a2cfc59a85811ab20edc6dd813b1ee2019412c83a103de008c0528385005639bc0568e77167a3afc74586f90daa3b1c770873f09660e547ce8d6d037a130c0f98223044a1b1c59f82ed05d2057a056c9d310be2cfc2d78add106626cc47d83d50a8e05fc0568409024e05c43d2842304c2077c0a140ad8f561ea44d6402b967e2ccc024847507c2140c04d802b088101ee4d9883310be16bc1a982ed01da0f0c03d86cf034209f2052c0231d0602146738cd3166611f435680510c661c9c1028015086e16dc2468187093a0e840f78b350b0235641db8dbb02763dc477e80eb0d6a3e7459e8ebf0df235b40de8e791d161b547638ee10e7e12cc31a82250d8e010e7b88353098607cc79f870a804702145998b3f166a019401180bf070a10141a28113010a09641d08e83002a2cfc59980230d5e39bc73b8e8b0daa3b4c6738cd308fa1ab402886330e4e081421b86f11dbe09e42db848d030e12740f784b3080a02fc59a885f0b0235641db8dbb027620cc4d981e30e0e3e740218b3f16662cd441983a11d0600543578e6f1cee3a2c36a85811ab204ec6738cd3014a35b40cc81bd150a130c0ec8223044a10ca021c409008602b46b681bd0986076411182250865044e59e85a505d2057a021c12713662b741a2885f0b5e04a40a184490296173c2f385a509b2010c25b837c805f078c59f8b3310662b741a280bf10be0a1424280ed06be0cc423780ad06d214ea011ced31d0602146738cd3166611f435680510c661c9c1028015086e16dc2468187093a0e840f78b3f166a16046ac83b71b7604ec7b88efd0636008c599808504b21f5c3d681930f5d008e59e8ebf057e1be42568edf1dea18d411280231e9e12ec0178d6d037a39e474586d505ea0ac41088f5702262cf4199804908ea090c2ef4113961a07ac2618684805f3e743634023967a0ccc59f8b3500ca12142748233022600bc08b836b0045064e59a885f081226cc13281e3024e20cc59f8065032608cc06f8335012602b445d89cd118627542928679113606c40cd802d00860b2c123834684cb20cc59f8353050a03b4056889d115613020c9c85f03c6037c0c989cd13aa066c21e4243967a08a427b84a7053d08ae4db836e82e7028c0b942299f3a0bd41588211058106f66d281bc843b18cc1e2820483a311dc0a2417386660a0430541338c6a04667ce855082270acc0898133048605cc0e8408f811e15343fe871f0e42142c35585f10b3902e659f82d304f5021e19584310172021c30e41158ffa17fc38f8b3f108e2bdc2fb86ef0b92153c4b18119043a21ac2aa8559160a045210ec3cb082d) (ReplayFast.packedGroup 6 0xedc23e8d57013218cc04283c50b6e36ec249821d030e35b417f86b90fb63a0c7b885af16663b4c19982bf01160b1c02887210a121ae43ed85af16662a0c03d8b3f00b204fa045ce6f150616a42fe82b7095a024c77e83df06f6069401680890115024e59e82bf1d7e163403c80228117160c002c00503c101ee59e83ef06660c0c0d283710c120a1c034854d06b220ec0a740598a62105c4f9808e80a315c40f1814280870edc23e802b1aae02643198085078a16dc6dd8493043a061c0078b350d721f6c5e1858d1d062cfc3fe8f710b5e1214176886b06ce127c1d081ef00860bb44358b3f090a10942d78add03120d52021c0430e422bdc211855b148a181a021c47d043a3a0c1b383a11d7e1be459e886b084a1ae43ed8bc30b1a1ff42d780651da613a419982bf1dbe12b477a8043167a0ccc31c85af1666129c58681cf031e1b64119822d046e0c1c027802680873e742278f3f06720d5429b820d0a9a0d641f4882f0b8e010c31a8efd0e01010e1a48550805b0edc6dd86c91b861bac6d283b8805711f40078d6d1aea2f0c2c7858d0b6e36ec1db84930ffa02142d78b3300ca160436b8633043a0f140c380430056010c59e800f0b1a2cfc3fe80850b5e10941428a850e42006c29a851f0b920ccc1ad402b80f217fc39080590e42142459e8b3f166611d40e8811500a20b6c1c2809b00561c642988347065612ac12986ab005a01ea028cb3d057e0ccc7698b3f08ea3e743908ebf076e11f46ba85810dae18cc1e285b71b76124c10e81871d063dc45998efd01161f6c35c82c700a2129415b84ad1e7e12d436386351dea3b7c37c83670a620d1c047408b9dfa2cf415f8ed316663afc1db847d1aea160436b8633078a16dc6dd8493043a061c7418015093a10dc15b84ad07421be476f8ef50c6a0894089405990be01642fb86ef15ee05dc21186990a1617242b28b05151a022a02ccebf1cde16a415b8e830bfa3e7459e8b3f1ee216bc7698333057e12b40498a850bca0dec77e8015070a1c043ed86b902be0694217810d00b2113a049ced31d7e2cf415f8f9d167e3dc42f28efd070a1c040af842f082d022e4b1856280f721241cb405995f214e2028cb3d07de16bc193832501121e0c19c83548087003c2c68202801f021400781f480473dc47ce85e4801f0214032802300860144599808500462cfc012800e80a32cd43ed86b915061c44055819d0b2606ac0288b350dee0162028cd57166a1bdc669847d19ce2ccc35680510c661c9c2db848d040a061c73785a91d7e0adc08581a70fb61ae438882c7073601ec5418af7167e122c2d781a9011627cc150818d0bea17ea045cb3f09160aac16282e102bd01ee7ce8b3d16663dc459f8ed306660afc76f80d3095e3bd477e8635044a1b1a007cb3f001e10bc0af4043967e008c599808505a60cb4017cb3f03fa0c22011c0850b5e2ccc01187db0d7200bc4e98043167a2a0c42f82c7108e2bdc0bf8127014e339c6698b3308fa1ab4028813b005e01ec6b6838f078e0e540218ebf1d0602143198727040a022c73785fd07421be42db848d030e16a40f78b3d00ca024c73b8e8b0daa3b1c0528efd167e0e141ef833b0a520ba40af40a78e2202ac312814306660fcc2fa874303d204bc1d48287020602d41bb40a59f3a3dc417b40938b0236ec6e183b70dd636941dc407b80860214045802315061ae43ed8093167e010c042808b167a008c14281af035a109442f8a830d721f6c2d784e906660294198811b06720a1c2cf83550a6e04141ac89bb00f6225a049c711015606742c981ab00b1022e021802f00461ae43ed808501162bdc42382c7167a16bc1998a8310be1c440bf80ab034a049c0a185f503d21d0c14383a906e9022e5998b3f065a00bc0428b3f0b5e07f40fd83e70d39010e01780230fb602142d78add11f6010c5998b3f005e1abc35a40439506217c4d988330162151c2cf827c805f008c35c87db1d06334c23e8ce716661ab402886330e4e16dc2468085040a061c7b88ed3005e355c0218b3d057e022c0218b3d057e3afc6dd8b330276339c669847d0d5a01440178d570722370c76980231d0618cc39385b7091a02141028187076e3dc459f86af1dfa0d4c6d28093075a3e7437583a1093a10dc0f786f9095a3b7c77a8635044a1b1a045ce6f15060e8438885a90bfa02ac0f7819d095a164c08581ab00b20b1c1cd8f9d06f501c6163839a80b32a0c59e83330d721f6c59f85af014e13a459f8485084a217c5418b3d06661f6c2d78b3315a2129c58681cf02ce1d342cf808b0b32137c31d891b1376184c025826d07a201640828419037e01c407a40a7834a0cc2049c2c7167a0fbc35c8ad1094e073c3a686f504c601dc1cd83711236149c05382d08087008c35c87db010a16bc0498b33005e008c59f80850b5e1abc0f180428127217c4d988330ce215a2021c2c7024e2b7435c87db077a16242d0845f0d12050c3c380930b160b340e9850914f62a04418883b061e037c585856303f225bc21c402f80462ccc0428b3f00ca00bc05f83850d5e10141a2885f015a2cf42d282e902bd00be0118cd308fa339c59986ad00a218cc39385b7091a021410281871dfa00bc0548ed319a611f46738b330d5a014431987270b6e12340428205030e3a0c77e83a1094a008c0178ebf056e)) (q (ReplayFast.packedGroup 6 0x3bf40148041010a13540fd81fd0711021635d8ebf076e369423e80c10db6121c2498d57013236bc6e18451030e39bc2d482b715061ae43ed83550c9a20bc2a68d6d0cd20bfc1dc8f710dd602a2033c8cd17fa2342015cb4116662cfc015868d05b20b7c2e9402b96820ccc2dc8dbb076e3694669847d01821b6c2438493057e3e7459980471dfa00a47698e6f0d76126475f802b09aa08cc0338b3f0052122c07b4067815a339c7b881830bc900ae01486bb1d7e36942438b41066616e41db8dbb092611f406086db1cde126459f80471666092c38f82ad057e3e7477e86b91da60f946b68d75005636bc6e184511ee21794245849101ee0c5c137825f08de06bc1d1810680af071428040498e2a1d4a023c029008e1ae43ed8049167e2ccc01486bb167a011c0e783df00f2032c1cf824b020e06bc19082e500e101263888070808f2cfc5a08b330d5e2cfc02383cf0a91011e0148b3316820d142dc8f9d167e1aec59e832f1b4a011c599824b167e2ccc01486bb167a032c1e98b40808f355c66980419d0639bc0f680c10e4e0edc6dd80991b5e370c22885fd00521aec59e82bf1da63afc1d084870926126425282b7095a02b47b88ce706f604ec1d686ea805b2a1420c4029805a2c340148b3500b201040fa809d1665010642f804100f22bbc0948b0d00b207f40fd838880831bfc599402d968200a401685b90666042c59e402d80521ff438f872102062cfc5a08079166a217c1cf8b330dfe07ec0fe89d70bfe00b43d783890a6604a4135822104c204142cf834b06b500b659f80bd0dfe07ec0fe85ff13ae092c3fe871f0e42040c03c885f073e011c01689bb13662cf430683890a660fb4135887b0a4100b64eb80bd04da040c59f89a507a6075c59e810d071203d2014cb35005a00a43968b0d01e627b45688b3f10be0e7c59980bd07c613bc1348725066e0a0c0f28b3d0082104c39d807904d60884064404184da028405e812b09de046c096838707320e4c09b81f1074a0ca40338416805300b4586872d166a2cfc02c870715de2cf4014804108ea2ccc12586ff094e0122020c02d0e0e2cf415f8ebf167e2c3402c8d5903da339c0b286330e4e16dc2468b3506363cfc7698e6f09322ccc05e824b0dfe03141e981fb03fa005410e8efd0712127403d8e77056e3b7c3688f71095a3bd42c284b50c6a0ac430c8f43097a3d647b3837f0586080436283631ec63d4c02b8f4e805b2cd45a0802d04d22cca016cb4104da2cd459f8b33017a092c37f81fb03fa00b423a80410c7e0cb4123815f045e04d4235404785aa18aa016cb331b7635640f68ce702ca18cc39383b71682334c0c18b350dfe1604105802d1cde16dc2468187093a39dc39a81b5014a3cfc59f80bd03f607f41c486d1014e08341258ed3008e26cc59e858507a6088c77e80b4808f2ccc6dd8d5903da339c0b286330e4e0edc5a08cd303062cd437f8581041600b47378e770e6a2cfc42f826d017a07ec0fe83890da2024c2db848d030e12740da80a5020602dc7ce831b1ee2011c59e8ebd01223dc47698edf1e7e3d3c103808b1dfa0ecc26c873d0a81011e5998dbb1ab207b467381650c661c9c1db8b4119a6060c59a8581041600b47378e770e6a1b440498e83167e02f41d085b7091a061c24e81b50206092c7ce885f1e7e3b4c15f83d31dfa02140238ebf012303b42a0809102f104d60e082990c0100fe02e803e82531c7c4eb87fd07da172446c826a823f15bc44c411b891207fa00ecd6d0039045e41d88d90315010e1b686ed008504564dd83df0525044e7378e83074206e2085c345121218da056ca830d721c7c3fe872113ae17fc42f810300f209ac29988df11ba098429a80ad15aa1d52068ce770da10246419871f003602442fc8a2b1462296c29180d0820b21d443d85f882072c1411540c588e60512046c48b16820b14046805f018903d62ff885f13ae1ff438f883315ba0efc1a08081040614ca070c83315ba1a0402885670e25037e3ff829081af3dc40b040bf887e158a048cadd0d0e142404840b59ee208a2058c55d032a050a056c6bf0ce902a60d38046800b160c3348004814f3b4c13c80931dbd029676984b1095a3b7c15f8ebd034d024e2e881350de1023e24e807b056e0ae2045ced31d8e09e421040859ab207b42db84930932129415b84ad096a2cd467381830dfe17f400a842a80f73a0c21b807a80932cf459a8049036501ee1d086f880f3003c5a08b0d00b32d04577831e801f021400781f4808f3cfc76982bf0dc9010e56e87db0d72168429b821a805719ac04c400f801e163404280430b5e003c023802b0ffa2bdc2e487210a1217dc28581c91192163c04786ef13e61444270882f09e21d143a38a1480a30b1434089f30a3d011e007858d001e010c390802b0ffa02142848b3f091616bc03288c9116623042c782cb13e6144415582c5029617c417083150622050428580470a9a05b40a7811f0489010e007808500560a14542835305e221ac3fe85af116623042c68315062205e459e80430bee006c285851f0a99010e2d784e906660e7432983a90146062c154402b801e1ff404285af0b1a163c5e185ff005617dc3778af7108e142c4ad85c90f021e1c4b1885f02ee2c142ed402b801e163c021802b166a0b1c0288ebf167a163403c8f9d0e42) (ReplayFast.packedGroup 6 0x2d0459f80070916018c1eb80250322083c01f842f0656186c1fa8b3d15ba23ec0ac82870c39001e0048af70e3e003413a805700562cfc5868b411616040c4e986b510be211c1358b3d0a5e237c46c8053002a001c195805d060a05b40ed86c30d96193a003c00913a6015c59f885f108e14bc35a8b3d161a001c365861f0be6084c10f805e800f2cfc00489d300ae217c423852f119613ec0818b0d161609ac35a8b3d002a09dc46c88db11be2bdc38f872316822f54020864f0d861b0451a8a250be6065c2fc81db10ee0ccc0ad86950f560eec03580070bb500fe59f8b0d011a1a4a00ac27711b6237c0048af70e3e1e943fb8291054e2b5403586b7008e1b2a006cd6d007e05bc5868b4100562f545858f9d00ae002c59f8025001a10bc2e9400d80562cfc6b68bd516162c345a08f9d007e05bc02b800b004a0a8c17085d28017002457b871f1ab207b43198727001612340158b3f1ee216040818efd1d060e844e986b510be211c13588cb02462cf475f852f003a339c37e86c9001a061c25282b7002a040c13b800915ee1c7c00d8a27148a04143bb80170cb2251c24a401580e201cc7378113002a39dc3688ec705ed005600a86fe80e7220c43c818113e617e2038ca5b144a005a02bcb0d1682003a01fc02b161a2d0401f83fe808f09dc07c829115aa0d5201fc0090e462f540158b3f161a2d0403c855d0cfa2bdc16381970286052c2fa812f008200942458063065610640d1803e8083274c42f8214807f072c13f86c302c616c2018c06305ce00c2015c02b0012217c0848b350fb61ae4388851102d100ee46f80ab11a500ae0208b35167e00ac37b8b3d09162c345a08b0b17aa1f6c35c87111506040c004871f0ffa17dc0318af7058e1c8c32f8197028600ec0f4803f066613b410781a5067901060158063167e122c5858bd5166a1f6c35c87111506040c004871f058e1c8c0cb8143029607a42fa80470f6600fc1eb8275060a08641ec83890076049402889f308260102023c02b166a1f6c03c8a830d7202bc1fc871100120b1c3128af70e3e2c2c5ea810313a6217c20a88470cb202c40cb83e3135e0fdc2fa8743025e235c0a3813d12ce15cc5a64041833e051a01fc00915ee1c7c0318b3f09162cd454186b90fb604bc05d85b102fa1e1c3a386c30be600ec2848147107a20bc028818b144221ac16985d7024228d418580be80772cd42bd854a8057217c00489d317aa2cd43ed86b90e221c7c57b82c7082a211c3128197028601e432c85f511a60d641fb82610f660faa013c3611439007657b871f0ffa17dc39080e506a21d02009c1f702b900366dd83b70e6d0026004800d167e10945a08ad113e604e2006c00d00262ccc0e78009167e02f456889f3027201c425f81490ce5004e009800d161a0162009cb351666003400484bf0dfd00360068009167e2d0400986b90fb61c7c217843116660cb4250815f167a2b74043400d80122d0400986b90fb627cc54186bb167a009c0158b4100262ccc01387fd003a002459f842f0862030c01f8009167e10bc21880c3007600342e9403f815a07d4277401d967e122c00486bb167a27cc541851f085e10c406186b90e3e09b4250840f00c6007417381310062028c050804b0a160ff42a6871704fd00ae056885f13ae07d41f68b4106661c7c06a81a50579009e5a0801300122cfc35d8b3d06660afc75f8b331cde0edc21784311f3a3b4c673826d027612843948da5001a16dc060872f091a009c67387290b6e2d0459f800900262ccc6d280c1091a10c435d8b3d085e128415f8ebf1cde0edc7698269090200946dd87271dfa12640118cd30305009e6ab81650d4636bc24c801d1ee2334c1d584510bca3bf41ef82eb0a5100762188b3d085e128402e83330186122c173803101de03c407486e1094601cc0134013967e2cd40048b41085e10c40098b33018600fc2e94013803a2cd45a08b33005600245a08041003a2cd4599804700f2217c4eb826b1d062b7459e83331ab207b47ce89f304c21b2c071816f15f218cc35180971ee2004a023c009167e10bc21880c3007600342e940419666007459a8009168201e44f98041166a2ccc0048b3f168210bc21880c3007600342e9404193ae217c1f6826b005200ae1348720805314241918260803b2cfc59a8009168210bc218826d019e007401f86a5166500766ac81ed0b6e339c0b28633091a2d0459a8009167e10bc6d283af06363cfc7ce8f4f1cde126459985d30dfe11940128015040a3bf424e80d680272cf415f8ed31d7e35640f685b70c66123473784990742129415b84ad002a081421b837a8013002403c802900e2098c2ae400980121aec0144009967a00a438f8b4100f2002400d84e9047a1ae43ed83330d220d5400981fd0a921004435864b06b2289c51788d0801300a400486bb167900267ce8b4116662cfc15f83330b721c7c6dd802b00820fbc004833915ba135422e81fb03fa091c196805702bd00261db8da508fa030436d84870926355c04c8daf1b8611440c3831b00f23d3c0238efd00521ae43ed8b3f06aa1e043c38f7103022a4424580850dd60074041883b05ba019c4728101019a07e41878af51616002200ec54d0cd20072042cf3f1da6023c35d8ebe808300ac6ab8cd316820ccc2dc8dbb0e3e36947ce8b33008e))) (q (q (ReplayFast.packedGroup 6 0x91c54186b90b5e007c02e89f3085e0cac00580c3080601543618065038614842d3826b044201ca005c00b00062cfc0fe81fb0d76013c59e83ef0666001c4eb885f07da091c54186b90b5e0d4c00f80cb047e09640d285e313e60cac21a84470a0a009456c8ad500ca1fec403803880173bf40018b3f03fa07ec35d804f167a0ccc15f800713ae217c1f68ebf048e2a0c35c85af06a63d3c00f8f71008210d42a680111bce369406087270dba36ec1db802d030e00cc15b83ed1d060c6c79f85af02a200640a3850d0ff6201c6b686e3079a002c01d8ed3108e007446d8879002a285a008c0570022031c02a851704b2069402c806880bb2cfc2278417021a0ce40d283030c9a096443c851700ba19fa02fc5af15f212ac08682f280bb212414b4059850e177202bc1fd03f6091c0af832b053a0a5c227810d109205ec43c867e809f2cf419981fd167e07ec12384ab09ca126c0c0841708fe11c418186df0c1209241c182970a2d01162fb8af70089008622586270041012e286804b0006050c2f882a504c217a407d8208806b2cf419981630c8e013c07d80ff0129001659e8333057e3afc05185f71da6182c25683a7096a001425d86e300520f3410081a700690096286854d0a1201a4143802480a72bdc7694049850e011e59e811107460de2020c1ed0626355a015cebf1bce07d46d281b70e4e1b7408986b9076e16bc12c824b088a355c3c281ed05fe36940fa8dbb0056379c737829b07423a0c25282b7095e188c00286e3079a0ee4004846d1d8e130c33d84c90081011635f812f0b5e110a021cb3f03f607f42a2842f0e1900c606c85a30c8e1b042d8401f83ea16ea00dc3390cb5001e003800306261aec59a4007800609b405e825d0abe07f400384bf0a8a001c00180bd0abe09b42d7823f04b20c4c59a86b906ae15ac3c0878713da2b4459a86b9021e2a0c42f8359003615ec055804907f5006e284843b0a99001e59f8003017a2cf4136825d0abe07f411f800707b2018c245824f04da02f4337840d081e03bc018859506560ad42358017063a01b4354400780060c4c59e8b3f04da02f411f82590abe16bc14a825d03fa001c7a78f7119ce355c0b283cd1d7e1ca431986a3040a01ec00f849d056e0afc257833306360edc6dd8da50276379c79f8043075a334a003cb3515060ccc35c842500360cc411e81a50a6e287400380ab144e28bc0334043967a0afc75f846d1cf21764763867b041a12ec0148201004e0dfc7b3868b0c6a1b9c77e84c907be14a416b84c2808308343738118807f20d406e403b895a158425a8132806b15842a9802680673a0c1d084a4805b16dc249402b890e124a014cf9d0719009e7ce83c0804b0d3c013401786660ab2009c0750375003e1738032801b1cc412b400b857601ea001c003167d002673780d0800f237c0144003800600ac00480070016000c56e80351066003423280790656014c4f98081001e052c4e980130916009442f86810239004e4238add051e2a44340816b05fa0472007c86b05c6274c13588df049a02ca006c009001e0034423810d10be274c15188ca801b00ec01a800b000e000c419846515ba002443582e30a5a003c07e88470026005c26c8255029601fc143800d0d76000a006c00d005a13ec1b9852f0e1e250c1a1400d93a6159c1b2800d00fa08e201dc0350136001a01ac003001203f459a86b90fb61c4433e8a83008500ae0048b4111fe1cb456e8b0d07b9000e005800700062cf200bc46504ea014c19d832b01a6217c4e98847119614bc00b401d84d6181446a4017821a1314296817509b10036430828904c2047a005c00b000e005c24582e30012003400e806315ee06a401289b310be0382012c035029a10c40f34017801200340058017003b2d045788640802f002c0068009001e20cc00b8add11f626cc2a38af707aa05c4020863d0d96144407140179066211c56e801b084a115c00e89d31195002e0038009167a002c17182670b7d002e004800d00b2274c00788470e3e0094147885f151e09ac46f88db06b2005c3fb80150056066c005863d0c76102a005c00d00b2003c13588db0012211c1478a8f0e3e005c3fb801506b2237c0038af70206066c00580df00d6125435b86cb025e038c4a389f3135a13ec43a8a1480572bdc00d8a4508aa1ddc2f78534804b00240068059001e2cd442f884713a60a3c54786b90fb61c7c13588db06b2005c3fb801506a90076513851a802f2bdc21184f4802b2b5456c85da801b001c004899f132216fc585898913322c144ce800d05c6122c1338b3d013e02e4070400d801216fc0078af70e3e001c423800d04d60a3c09188db00e2002c00a89f305921afc02085ef0ae6090200ac007001216fc00788470a5e0b141748480801b211c57b87230b7e1c7c59a87db0d722a0c163871100761c6c0cb85f50d5e04bc2cc400b801209ac4238123003a14bc212835f059e0a141e4846f08e6211c57b871f04d60a3c0be8a45002e01143bb815702c6028c2e040078056001c0048395168209a2003c007001216fc0158b3f004a174c37f82e1005d001e01585811ada0024003847d1aea1b5c0758f9d10be04244e9871f0b7e01e4391884704d60a3c1ac8a8f00160b1c093855d0285002e005812708121b043d88044800f0034004802b161a) (ReplayFast.packedGroup 5 0x275c1f68a83003e0b14086801708fe00040b1825f00be0bcc227835b09a6004432640018032000c086831b1e7e002c75f8de7003e01046d280c10e4e1b7408985af167a0ccc42f800713ae0fb41768f4f074236ec1db802d1cde0a6c74184a5056e0afc7b8802100062cf400b8019021a0c6c79f800b1d7e379c00f80411b4a030439386dd02260054001801f0f0a001c2f5800b167a006442f82ed1e9e0e840208dbb076e00b46f38e6f05363a0c2528ebf056e0afc7b882490a7a145c06580d900023bf401d8ed3108e2bdc34b86e9032d005600a824f041100560038003167e007c2d7850d100e1fec00c82c508fe1ae459e833310be275c1f68a83083600440a980cd0c9a0a9c1ad8015143628f42d340218a0e1e0c02285871da60d6c01d82511dfa032c11f401d87020dda00cc0190037000c136823a801b2bbc2f5800d0f0a1ba40a1401990d6001c00189d707da16bc00f8a83003201dc25389ed003620d42e6401b95de1ae459e83330c120ea408b854d0b920d5c06d8bcb00620a1c01283708033002c54180031bce2cfc00f80411b4a030439386dd03f607f426c8efd10d6001c4eb83ed167a0afc75f8dbb076e00b4737829b003227cc02684250a3e008c0a4854d1da617dc57b80450e461ba40108146803309b400583a10006010459f801f1b760edc0168de71cde0a6c74184a51d7e0adc6d280c10e4e1b7408981fb03fa136477e886b1e7e0c6c00389d70b5e3dc400d8b3d06660afc12784d30a2e113c198805b0031006e00d8b3f09ca1224139401b80563cfc0058a830d720c6c75f80031bce2cfc00f80411b4a030439386dd0226001c1f683a11b760edc0168e6f05363a0c25282b7167a0ccc15f8f7102aa11fc20c806f003a17ac286880704fe073403286c304d6169c32a88db06b6006a00ec01d07da01143a78288803b3b4c00e803a805700ac0018249041100ae59e801707463cfc54186b910d60fb42d78333057e0444008864d067208f436f808906ee3d3c02d82871ada00ac28b40258a32302408a40218b46065a00ecf4f047a039a00dc2710a6d00667a7860900760e2c7694011906a20bc2a686df0036011a005c003001609b411d400b967e07ec0fe8247001600f4017400b800e000c59f89d703fa07ec12385af003e1aec42f8b3d07da0ccc1f7800b15061ae42d789ed15de12fc56883f10e9216f42d3810d10f218b2005c00b02c609bc12f82310a1a017c00889f3089e060420b810d002e0ce4269847f0606012401040118d762cf419981fd03f6091c54186b900ae0154290400b80062cfc0fe81fb0d76013c59e83ef0666001c4eb885f07da)) (q (ReplayFast.packedGroup 3 0x6c001801910be001c4eb83ed1506007c2d7800115de01dc25f810d0b0e141c2d3800d002628b451e87488003006459f800106363cfc00583a10006010459f801f1b760edc0168de71cde0a6c74184a51d7e0adc59e82bf1b4a030439386dd022612bc0fe81fb0b5e006442f800713ae0fb41768f4f15063dc44f9842f09460cac21a80c300aa153400481630a1a14240a385f902a200fa004c1fb018616bc59e8333057e3afc28b803704b2355c034828701320f340048ec70cf6083425d80290402009c1bf8f670d1618d43738efd1db616941ef801d1da5000616284890d72000c2d78b3d06662cfc00c885f000e) (q (ReplayFast.packedGroup 2 0x7ec1ec80510a8a12ac01780c7001e01842518631006a002475f80411b760edc0168de71cde0a6c6d280c10e4e1b742d482b70a1a0c6c0a48f3f097e10047a78a830086355c1978efd06660afc7b8825b104e012c04c86c1079a35b40d380050076014c3b940098a1a17240a38af702a205cc15240018d76) (ReplayFast.packedGroup 1 0xb3916662cdc0008b4115a20612000c00300020c4c59a40018d76000c000826d0475000642f800700062cfc00f8001167a16bc005848b03fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800a000008040001000000004000010008000000810040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800a000008040001000000004000010008000000810040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800a000008040001000000004000010008000000810040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 52, 59, 87, 100, 122, 156, 174, 183, 205, 207, 219, 229, 231, 234] 0x4a00800a000008040001000000004000010008000000810040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j15.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
