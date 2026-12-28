import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15687c)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e334658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1822f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469853)) (.fork (leaf 0x14624c41803) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x5702e)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1ca1a432845) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b45282d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023045c8a1)) (.fork (leaf 0xe21b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be3646b897)) (.fork (leaf 0x10f18d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2d459893) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x63e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x114195) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3346288d)) (.fork (leaf 0xf21d439835) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x19626c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12222408809)) (.fork (leaf 0x1622bc54831) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762cc5589b)) (.fork (leaf 0xee1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da394718a5)) (.fork (leaf 0x1762744d88b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e434859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x19e324638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x11718f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2e45a895) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(finish h)⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xce19431823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16a2744c895) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da334658c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21e434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239454869)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1922a444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee19c2b837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1da2f4568a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x122894))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15e27c4788b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca19431825) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ea1d432835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023c470881)) (.fork (leaf 0x1de2fc588af) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e638c69873)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x16228448889) (leaf 0x133836))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15787e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2744a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe21a433829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a472869)) (.fork (leaf 0x1422744681d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b635469853)) (.fork (leaf 0x15224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1b432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1101df)) (.fork (leaf 0x1722644a889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da2c45688d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844f821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee3646b897)) (.fork (leaf 0x15e2444788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722dc54839)) (.fork (leaf 0xe619c31823) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ea1d439865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc48831) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd219c23827) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b627c4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c48851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023f478881)) (.fork (leaf 0x1622bc558a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e31c61847)) (.fork (leaf 0x1de1bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23646a899)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xda19426845)) (.fork (leaf 0x17a2d44a835) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b9)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1c61ac32863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1161bd)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e635c69893)) (.fork (leaf 0x19623445883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639471863)) (.fork (leaf 0x17627c4e89b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2f45682d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1c62cc51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19e2bc4780f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722d44c839)) (.fork (leaf 0x1ca1b434865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de344678c7)) (.fork (leaf 0xf21dc33857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045e8b9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1181ef)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622b448831) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744d81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x20220438841) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x85)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0x1021c437869) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1161a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1101d9)) (.fork (leaf 0x13625449883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1887092ac)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1021842e859) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2644a893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61d439853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d21a433865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x18628c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x6704e)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ca1d436865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1cc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c631461883)) (.fork (leaf 0xfa1b435865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x11318d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xda19416825)) (.fork (leaf 0x1762d4598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45b839)) (.fork (leaf 0x1c61ac33863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d439835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822fc5789f)) (.fork (leaf 0xde1b43584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x15222414809)) (.fork (leaf 0x1822c457831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1a433827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc70881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224447889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722d44a835) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b5)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619431843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1101e9)) (.fork (leaf 0x17a2744681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b635c69893)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c4578ad) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x110a1f)) (.fork (leaf 0x1da2b45282d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63897)) (.fork (leaf 0x19e2bc4788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc39857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x112a23)) (.fork (leaf 0x1622b45588d) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13a2540e815)) (.fork (leaf 0x1822c456831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea39452865)) (.fork (leaf 0x10d19b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466851)) (.fork (leaf 0x2022043e841) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20238460881)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x105145) (leaf 0x1e634c59873)) (.fork (leaf 0x1111a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b23544c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18bf102ae)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a453889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23a472869)) (.fork (leaf 0x17a2744a88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e635469893)) (.fork (leaf 0x15226444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023846f8d9)) (.fork (leaf 0x1722844c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14e29451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c4b857)) (.fork (leaf 0x19e27c4888f) (leaf 0x131832))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xde19c17827)) (.fork (leaf 0x1e62d459893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1ac3182b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1131ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a895)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xde19c23827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1021fc3783f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023e478881)) (.fork (leaf 0x1622bc5382f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1181c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2bd)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619431823) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10e195) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da374688cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e636c698c3)) (.fork (leaf 0x19623c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4578a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1a433863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239471865)) (.fork (leaf 0x1762744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e43a859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1171b9)) (.fork (leaf 0x1ca1d434865) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x117197) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc2b837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023045e8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44680d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xee15c1b817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a26c4681d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x14622c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x87)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d236464889)) (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1181d9)) (.fork (leaf 0x1a625c49883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1568fc)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842f85d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc53827) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219c32829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422744a88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0x18624c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x5b036)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be33c6584f)) (.fork (leaf 0xee1cc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2c45688d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be3646b857)) (.fork (leaf 0x11218d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45b899)) (.fork (leaf 0xd619c31823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ba36c6685d)) (.fork (leaf 0x115195) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1d439865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3946686d)) (.fork (leaf 0x13e26c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b2354698c5)) (.fork (leaf 0x1962ac45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1322240c809)) (.fork (leaf 0x1822c457891) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xde1a433847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da39471865)) (.fork (leaf 0x1b62744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234467891)) (.fork (leaf 0x1021e42c839) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc78881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x12223c46889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2e45a835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b3)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac32863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2744c895) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da374668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722a452889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x11e23445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc568a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10ea1b)) (.fork (leaf 0x15a2944682d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c629451883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c4b857)) (.fork (leaf 0x19e27c4788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822e45a899)) (.fork (leaf 0xea1b434865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21dc39867) (leaf 0x128820))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x10f1ab) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2744888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea39462865)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0x2022043f841) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023c460881)) (.fork (leaf 0x1de2c45782f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b232463889)) (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x103145) (leaf 0x1e638c59873)) (.fork (leaf 0x10f1a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646a859)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619c32863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622a453889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21c434867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6354698c3)) (.fork (leaf 0x19224444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x79072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x116a2b)) (.fork (leaf 0x1b22644a889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1da1b435865) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee3646b857)) (.fork (leaf 0x15e27c4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xe61ac31843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ea1d439835) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac2582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c457831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee1bc33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a859)) (.fork (leaf 0x14224446889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xde19c27847)) (.fork (leaf 0x16a2944a835) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bb)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619431843) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a23346288d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1171bd)) (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4d81f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e635c69853)) (.fork (leaf 0x13623c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc56831) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43a869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca354648c5)) (.fork (leaf 0x10616d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xea1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x111197) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21dc33837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2023045e8b1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744680d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e22c456831) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0x12622c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d234464889)) (.fork (leaf 0x1021c436869) (leaf 0x12581a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1141d9)) (.fork (leaf 0x16625c49883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2dc59837) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1021842c821) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e3346584b)) (.fork (leaf 0x1e61dc39863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1101a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe21a433849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744a81d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469893)) (.fork (leaf 0x13224444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xda19422825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1422644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x129822))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2c45682d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1c631c61883)) (.fork (leaf 0xda1ac3284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1822844f821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c63857)) (.fork (leaf 0x11518d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x15a29416825)) (.fork (leaf 0x1762d459893) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe619c31843) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0xea1cc32835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1b43582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4d81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2444688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x19222424809)) (.fork (leaf 0x1e22c457891) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f62ec5589b)) (.fork (leaf 0xee1a433827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ca38c62865)) (.fork (leaf 0x17627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234467851)) (.fork (leaf 0x104a07) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x20230440841)) (.fork (leaf 0x17a2d452895) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b7)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xd619431823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3346588d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe21a432829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1131e9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56891) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2b44682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1942682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c629c51883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee35c63857)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x106605262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432825) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1181f7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x118a2f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x114a27)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2444680d) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e22c456891) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11219b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233448851)) (.fork (leaf 0x2022043c841) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1131a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc53837) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61cc29833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2ec5683d)) (.fork (leaf 0xf21a433829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239464869)) (.fork (leaf 0x13a2544681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e635469853)) (.fork (leaf 0x19226444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22844c889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x15629451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c63857)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ca19431845) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1d432835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde1ac2582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0x19a2344580d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da3a472865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466891)) (.fork (leaf 0x1021fc2f83f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023e460881)) (.fork (leaf 0x17e2c45788f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ca2b452825) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235464859)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2bf)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10f195) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d439865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2844f81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c69893)) (.fork (leaf 0x15626c45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219c31847) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62744d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e43a839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc3584f) (leaf 0x123896))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11018f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2cc4a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2f45d89b)) (.fork (leaf 0xd219422825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622b45288d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1422741081d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17a2744d81d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x18622c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x5602c)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c434831) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be3746d85b)) (.fork (leaf 0x16626c49883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e2a190c1f50ac90c6e48088d112590c6620584b6862f2e140ed830d11ca254204dc45108b2026c24081d0839f2e040a884e7039d0c565bf85b50f2e1d92189cb83165e2022188c7ad0f660bc20e9c1d317010c3e5a28b0d154e2d62186c95b12aa076a185c5b512b624c217dc40d0a390bde2a2851085e3277c17842f586ee0de40dd42f3833a26dc178c9e303b50bbe30c861701aa0bb607e80ff03a10ba62a4851085c7144416fc37506e606ea16ec94f170906765c389b3033a26da16dc35906b6074216cd011204108b61168e6885af08b473342d5845a3992168c22d1cc50b3e1168e6083f707ec6bf42cd83f635f2165c1fb1af50b260fd8d78858f07ec6bb415582aa35c215ac1551add0a9e0aa8d6c854b05546b542a382aa35a20ffc1ff1aa50a760ff8d50853707fc6a7429983fe353214bc1ff1a950a4e0058d42846b08d467b4291846a33d2147c23519e50a2e11a8cf0823b047466b422f845e331a144c22f198908c61188cb8843f08c465b41fd995207f410f8c9a850f07f464b426d96fa177212fc09707f603ba129c31f097509464c2898f07e60f3a127cb810f1e306c3c6424d86de06ea125cb8509ca0926183834a84731e4c3738762846f1b0c3628b968467077c30689870c0508b672e80011cbd08ae0ed896f12e62e5a110ca0107c60f520e7c1cf170100be077802f01e907fe6a381e11a9105566b28d6702a7054c38181551705054e0a98b8083f735cc0f28d7483f334d46998bbf1a19002e67d800b044608d469781f919ce33dc683800b046a047469781f91a62346468d8d0d1a0633d411b8ce483f3348466e8bbb19bd002e11c8249046a33e41118ceb0466336c1178ccd045a07ec0ff8221045607e4005901f203a3172005c00b18d507e60fc8c78845708ac6414221844232420ffc1ff194107ee0fd8cb0845b08b465f424999f6342a11cc2350446047468e8d1f1a1a33ec6838cf719d208de66b8ccf176a33420fec1fd190a077464341fd83fa322211acced03c633ba111c11d0466336208ec235046e088c10f81fd195632b46528c9919363254644811d190d08de1188cba846b08bc6644233846608c41168cbc846708bc66542319966000c65a422f9982077c661422d83f6088c65741fb83fe07ec64f41ff844207fc647422184560884640422b845608b480e901b18b508b60058c68845707e463b422383f6087c64e41fb83fe07ec64641ff844207fc63f42218442088c80d901918b1088e0058c66844307e463a421f83f607f464541fb83fe07ec63e41ff83fe087c80c901718ad087e0058c6483ff07e463941fd83f631ec0fe81ff202a404c62941ff801631820fec1f918dd07ee0fd81fd202e405462a41fd8016318a0fdcc7103f32dec636400b96ee317a004c0091822002a0fbc009181e002a0fac009181a002a0f9c0091816002a0f8c00917fe002a003c00917ce002a002c005174e001a0f2c005174a001a0f1c0051746001a001c0051742001a000c001173e000a0f0c001173a000a0efc0011736000a0eec0011732000a0edcb7d16f22e4a0e8cb7b16ee2e420e3cb7916fa2e3a0ddcb7716f62e320dcc00b16ea00220dbc00b16e600220dac00b16de00220d8c00b16da00220d7c00b16d200220d6c00b16ce00220d5c00b16c600220d4cb5d0015069e5a0800a834b2ce400541a3957a002a0d0c8fd000d067e47c8006833b23d4003419b91e6001a0ccc8c90005065e4638002832b231400141939182002a0c8c8bd0015063e38c800682ff1c5c003417d8e26001a0bdc711000d05e6387800682ef1c3400341758e16001a0b9c709000d05c636b800282df1b54001416d8da6000a0b5c6cd000505a6328800682cf193c00341658c9a001a0b1c64b000d0586324800682bf191c003415d8c8a001a0adc643000d056631f800682af180400141458bfe000a09fc5f9000504ee2fb8002827317cc00341358be2001a099c5ef000d04be2f68006825b179c00341278bca001a091c5e3000d04862d08002823f1654001411d8b26000a08dc0070b22001208cc0070b1e001208bc0070b1a0012085c0070b160012076c0070b120012074c0070b0e0012073c0030b0a0002072c0030b060002071c0030b02000206ec0030afe000206dc0030afa0002065c0030af60002063c0090af2002a062c0090aee002a061c0090aea002a060c0090ae6002a05fc4ff001102ee18d8004816f0c6400240b3862e0012058c315000902b6189800481570c4400240a9861e0012053c30d00090296185800481470b6400040a185aa000204fc2cf001102760b380048137058c002408982ba0012043c15b00090206091800080f3047c0004075823a0002038c11b000101be056800480db02ac002406b81520012034c0a70009019e052800480cb028c002406381420012030c09f0009017e04e800480af026c002404580de0012021c06d000901060358004807f01a4002403b80ce001201cc065000900d60318004805f0184002402d80be0012015c02f000100a60168000804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x15a60fb85688c8726e45c34641936a2e1a170c00105c118fe4db8b868beb000c2fa463d83e2294a31dc953170918e64a88b848c6f25345c2462383c20492204c1f1081118860f2871c8c3f077c03b403183ba00c20eac1d5170101ce00180728c3b078436d425984b22e0a12dc25b1705095e12b8b8285a7001c169425d84ba2e0a30dc76116fd18663ad8b7e8c231d8c5bf460f8eba2dfa304c1f716b10d561aa8b8486970d2c5c2460595f62e2a300caff171500260048b608bff2bdc5c545fd96022e2a2decafd171515c657c8b8a8a27144c5c5448d83be180a243c0090ae10a6e243848d17290a3e2de8b7e84630a6c1188d3d1a6a041469942318bfa0a3c67d82311a2633f414585750afa0a2410f8587050e324c5d68c948bfb0a3c6868d1119f608c22fdc2010bf30acc14145f790e230d443a45f3865a0cd40dd45f18aa2054411145ef87c628641e945ed96a20f3a2f5c2bd00a603ba2f4cdb70f3636e22f3c4170375179600485708b4b077448285d50b49178e4f489f1172d161e2c38ca689af135c7f245df89ae3f8a147c28f1a5515f62be8cd28aeb15d467045dd9706025c15e82548bb72e1c46e8a2b136517663c38b80848b09045e482448b972e1c1f185c991ba26ea1aececf06ba3b422e3ce07103e38222e2cf1f13ca3c822e1ce07104a38222e0c93515422dfa2dfcb810bae2abc27f45bb805e07422dbcb81115a172c3c745af9c860b1472045a99c2a385c7038e091bf62f8c6f945a79d9e257476845a393d62e5a2d0c099012a167e4048b828b3b19b4437459b910621c22ccc30708f1165e0a884768b2b11dc5f684748b271854515856b861a15ac0ed41d783ae2e022c8c14f029a2e0c4538b808b1f2c345838b968b1b12e45f884b08b1727844ee8b9685ef0bdc5c5458985d6120422a454781aa2eac068441d970618d418943698b5a24b2162c2c511622e021a8c41d17150a4e1a88b84844713cc2a341ff83ba16920fdc9871306071a0aac0f3177203e208ececf06d23b42005c5890b1607ec0aa822f1ac607fc0058cfb023a340c14981f91a29002e14981f904463464696800b1a89162e2bd8d8c8b13367c6c7429d8af6362a117c29d0b120a3c696822f0446346a2c4cd41051e34a46908d3f1a6a2f04699428f845e345c67d823183fa33fa117c1fd023a34120fec28f0b12162c11782310b0e07f22c5c57d19a916262ba8ce28b0f328c02d8ca48b0b393c0038e508b073a240028e8a8b033a5c2c08e9706663a622c0cb85120e3a622bfcf5508023d4a294cfb509963eda26bc4d71fc214a47ef44d789ae2e2a148d00103ee400a11ad0090012402a111c11d1a1208d42ba822319cd0476148857f0afa04722bfc57519c915f6667808319a115ee5bf8d810e52360a2bcce7d061239ea12ac255170515de703827b1c1115d666e809919bd15ce180832d05c115be46d89ba8adb16c43b2456b91ae24d22b3ca27144a2e5a2b2c81b10320c322b1c95f0ac512667cc84991f35158e4b181da8ac32e043c481750272076a2afcb870abe31344dc455f93622e1a0bacb8109fe05d43c4455d970222cc38084fe8ab72e0c285808f03a1156678f8f2113e62e1a2abcb8b15ee313457f424d86d6093211fc06f00d208fa129c4e504a5145e28b8b8a8aab0e7c05483a48a8f0c1c237453d8ebe2dfa299cb8507f614ae02a834a8a4b0fd41e944cd840608140dd44c1898213345ca4523829e095202ec20500ed016e02e805b170110b6240848303a110ae216842b0375147e4b6897703b514565c388dd14322614587850f93662e1a285c25504b6021c283c26703a1141614682a110e1140e4f789f503b5140611f8bb3048513fe3c28b8089fb0bfc24084fb88f22f3423944f9945e28ec5cb405d80ba17645c244f785fe0ed41d043bd8a920ef220cc419096513d63db87b3172d13ae3da87bb172d136e39287db10e1136648481c689a3222c26844d79fbe3f8458b8b8689ab209c4108b968953139425444d391521f4c43a44d18e4219644568372899f20ac5cb434f869e2e12264cdbd1ba5130e703826b1c1112de51e8a1289530c1c1ab449f8c52203a24bc72110f1124620f84e50961122e4dd8b8688db107c27384b083b314b412141d3893e2e520b7cb8103b22f340e9416b82de05aa235c72508d31b8c36d44678962300c25a441b89ca106a231cfc903e63f2a230c1db11ae26ea22fcb27165a0d3222ecbb701e5116e57d8c3d160111467798f06889f3d7c0f88f60884f3fac213444d86da0f3a220c813170510fe3328b5110e910be4c9899b079d0dfe1bf8ff4884f0dfc7f9441d8a362f74288441b881612c2203c6550c0510165bf87930dba1d92201c7950f322e5a1fcc1f307f10ff67cc84851f350fe625f847d09ba14021f3cab309610f964a98c1b12a10ef6103851c871b24b4623892a86ff3fbc0fa8ff086ef1f743ed81c686e721cc61e887886cb256454e892e86b32fe41e8415782ae071a0b5c16b0eb907660ec8b8082fb05940be81da86a71e146188786869b255c4ac8b968693235c495434396fe1d74618875a86832c945958b9686332aa418c8c0709650cfe5c2894b188e252218ccaa906310bce1798b86867b11d45f6847686771cdc3a2824e866322b44394327970a0c9c5f5834e864f0d4c5c243238fa6) (ReplayFast.packedGroup 6 0x206c32947cd8b5a071a3e5cb830dfe206432b4133925a04cc49a4461970e0bcc178861508c11eb617881db11ae190a3c7cb8711ba2c8c287478d8b722a84496478b830a12c23c4c18509de12c23c3c88b0ef11e165c1855102a217723c1c96712ca2e5a3bfc883092d07fe0e3876b03fd1df610e821b0e351dee44187798e4221ea3bbc4e909ca19123bac18b031a093238ac30d104e1c523b8c86f186621d23b7c21304221c6a2d5c5ab03fd1dae396872b038d1da639784b28ec7233c47086488ec30fcc1ec475f97022abc3cc866285630ac4141475d88da2e023adc7270e4a071a3acc16702d2001a3abc5ad03fd103e208840f037501761b7805c8eab2e1c46e870c8ea7234c324474d830a2dfc441872910f11d2e26385e68e9306ec26681248c4b189430145e789662f5425d4415882a179a3a3c8a110fe0dca3a0c30505c11cee5c585490a221ce610e821b0375052e0a586228e6f0fcc1ec405d812a01f402e4733806e061c01847318cce123238eca2b170d1c6e19b833903751c6650c8b868e2f295452b81c68e2b0d34410830c8e272954388c8e70c911c3e7978f131dea3bfa386cb871432143a385c721110621da384c72d0ce221ba129c4c70816094a187c47f0a7211e20fbca1f03ee225418747078aa2053c23747059ef63e3a16acf6f1e960b52381cefb1e291bf677d8f0e8d5f3b5477546ad85163afa355cea91d7d16167548ec48b0316142c046a99c1a3882352ce0d1c4d1a762bd8df68d2b37846fb46939bc237f2294c5291ba51a3e6ca8dae852f0a5c6d4468d9b2a36a22d7c5830d5e3ce22c1c5790d5a3c9a2bcc5790d563c422bcc5790d523bf22bcc2cf0d4a3bb2167c2a70b5e3b5a153c28b0b063b02145c57905160a9c1678e728af315e4755428b8d160a2c34e8e388d17178434a8e228bc3166c3498e0e8b3715ec3478df88af715ec3468de28af714a43458dd48a530b1c2bd8dbe858f0a5c1638daa852f0a8c14b8d9689af06140c4859b16fd11ae0f08a570fb611aa16cc89503ee289c5538b2116b10b3645b85e083fb07f4166428783fa349414385291a750a8e0fe82a305b2349a231c46309ad1ac635884d68d73118c35c46fb8d621ae237ccf971f4d1bde7ca8fa68deb3e5c7d246f39f2a3e92378cf751f0d1bbe7ba8f848dd73d0c2ba46e59e3a3cca36fcf1b1e651b7678e8f308db73c6c79846d99de63c2236bcecb1dc11b567668ee08da73b2c77146d19d9a3b8a367c2d11d6908b6716822c8d9b38bc11646cb9c0a3862364ce031c311b1e7028e1a8d8b376c6f6400b8016372a166cd25054507f616681fd1a010b3667e8d12846b3fe411a42b59fee08d214ecff91ff90a267fb8ffc845f08bc6d9400b845e002c6da423185123662117c6c5053a0b3415a8231045e3582362c2891b391b0e1448d9a846b3fec11a437f9fda0dfa26bcfdd09ad1ae67ed84d68bbf3f642ef46b79fae177a231cfb308c51ac67d884628b0f3ebc2c3457f9f5a161a2becfab0af915d67a8857485af3d3c16b444f9e9a113c2bf8f58889f113c7b246af9e461ab678686ab9df21aa677486a59da616be75e85838af23a9a168ce7905a10b2e73b82ca859339d416445819ce20a9a2bcc2cf0b02160c73785791cfd160e2c18e8c8b03160474d422d9c7e08b2152ce3d05490a6671d82988b0b38dc14542cf8d3a0b3c2c28e350b5e39122c2c5851ca51a7670f86959c161a4e6fa868f9bbe1a366e8868b9b7615ee6d382c7852e364a151cd39050d0a5e294857b058e0a8c6ac8d37052d15ee2bd8d848a53348c16cccfd1a1d087e64a821e8523324c10f423585b208d41489006846b08d480742d985b214a414890048a5308d4806446388c63f1c2948fbc88c7118c7e845878b0e3f142948fba8b0f118c7e7457d8afa3f0c2948fb88afb118c7e645758aea15fc7ae4575889e3da216bc2d70afe3d6a16bc44f1ecd0b5616a857f1ead0b562278f6285a30b4416a85791d0d0b562c18e9485a3160475142cb85960b442bc8e8485a3160c74942cb8b023a82164c2c9059615e474142cb8b063a42164c5811d3d0a9e15382c90af23a02164c5831d1d0a9e2c08e9c845b08b415385af1c990a9e2c28e5a854b0b5c15285af1c950a962c28e5885330b5414c85af1c910a662c28e5685170b4414585af1c8d0a2e2c28e5485130a2416582311aba0a9a144c57b1b110a1e14382c9054a0a646ad42878af6361a10fc28b0aea15f4144821f050e161a344cfbf09d23f02343ca570dca1f2c30e450b8a162e0a171cb8b0a920b8a092c1e10306052c09245a39e3e3c842ac85a28d0b2e1c58785ca8c07077c30386028adf2e1c4f3856e80ef077c03e80768b3b22b42ce46838a8616622b9c0010ae515b65bf87970ad919fe0ef809100ed19de5a8859c88d30784234405d83be017233ac1f113d2294a0c0c1e103020534092440783be101a11cc23916fd19ce5c58b1114aa2be21d3c3a517da0e9a119c66f0f8e08ca1d1c3a917720e8a0b5c16b16fd117622e80f687cb0f945c240af83c602ba331c7891701197e3c78b808a3314645c545118a222e2a28dc51b1715195e4088b828cab20345c14653901e2e0a328c80b1705001e00388c28c9f1e2c5c0464d8f1a2e02325c76516fd192600088ca8c8f07cc56141f583ea2d0a322c9491709))) (q (q (ReplayFast.packedGroup 6 0xbb441c450784ca141a055c46f015611da4dfcb830c661f641894995932a18cc246482f9c0e38242e1882f172d26f60c6800d065200dc39149bb96a2071c1bb866f10dd0a6e080810305360bb244cc4c5113116a670b85a91be237ea4dcc4210e811c8e01881ba8acb159441681da8b4b1c8c2d244999706154429141d39f323e6c24c81d2936f0ee419049b58126187a4d9c9411f0126c630981da935b139c23749a389ce11da4cdc6710cde071a4bbc67112ed26663e98991965e2c0a474c90d0c92239c47483a292ef03740658976931f22a42cf4983812e0e924c0c04f08b925de441875b10e125d600183b503a11d4e01e88ee88cb188c232845684bb2e1c46a8b0f0915096652a875283af2e0c12e8bb704b107565c081d5175e075a3a9c9090ea525ce3e488830bed25c616288a712e22e0a01fc03f005a075247fc2c5057a23fc3b84971812e0952169c10105a51c26453870892db2cbc4b6496f914e1c2a4b6c93b170525ae079805f01dd0666452802f0aaa07420abc1210332055a4b3cb850b4e3b62099c9350266067c0ed48a581fa023407a48959702229444a496587f6258e04b839e92bf054c23949538202040c5ca41298252050e0a18622817702ec0e84951915a1dea4a7c8bb0545253633587270ba61d5a4a5c45d077e23ba198c66d066125260f281da919301d423748b58e2e1d4a41acb87116a19023fec65910f11a26344883511923b7c7788ed90ff91fde34487f68d631a2435846eb906a1baa16ac8c9106a0b522bec6890af9113e41a844e8d87231c361458190661602145c8c71066087c1458ec4859320cc16445e1918e087c2f08e26859720cc16546cf90661b3a118c8c7046108be463822e854f231c419821f054d1ab610f88c710661ab234ec8c7043e1a722cdc8c7043e166a2bcc21f1066231c2bc42cf843e231c41982cf1dd50a5e10f88c7052d1a2e463821f0d15251e10f88c70bc23882294c8c7043e14a2163c8c7043e0b1a151c8c7043e0a8a0fcc8c7043e07e22bdc8c7043e15ec6fe46c580161b1237dc6890df5118e34484628d731a2435c45878d12161a2bfc6890afd1bc646486f08ddf232437742d7906a0b5a2bac8351e8a15d24a1c8c91ee125064648f72927b197433081c691bf237c5c3454d8a9a138c1fb82c1090d24ee0a78622927306ec1268931860a0e7a492c72916fd24865c381c7123a23442874917831606340dd45b1898638522b6cb7f0ada16c43cb8916923f0fbc1e7463f8c8230fc31f491d931626340e3491b876e02c40e8491996fe192c48bcc2b0a79245627781870961244e70382791c110ede1d783b7172924465c587d3165e17fa47fc7d317051af669a86bd1a6523f65c1855102a2095a47dc7d309a622a4619886e91f32e04456865e91ef224c30748f5843e231c16384c90a5217a46d244b58966301c25a48f3946a284a478c0830a1d23be0678bb301a523b643988770cd60dda475c35d11b33b0c7528eac8f6b36dc3da8b7e918b0dfc35b8427118907f645487d103f9233e4808905038d232e19288c387be0d661ac83d28017231c6c788c3001523267b584251ed9231e6aa813d1aad20ce4198b86918b3ffc11a48c3846208ba3d6c7ad170d19a6334862f09190c9e186851f064d23062f48d90917f0c1c45ec4e508dd22ee69a81051a65047e09f811f038d22e618383ef0751209e4138b86916f2cbc2a983a88fbf2e0c31487de916b307424540498066012401844bd89ce12f2203c62f080d17665bf8aa10dda0d0a181c30305c10d4e1a98b8082ef05dc2ec46c1885a0cf235fc6c10d7e2e5a458c32f11470fbc1e748a197021e4c37f865e813b11bc23b82ff013a074244dcb810f261bfc1274825861a20923feceef1e0a3c5c3fe4821904224d241bc95b106d0d861b081d084732dfc3c986e70472305c3254899897e2e5244bc79303b522563ca86629123233432441ed9b6e07b46dc488f828e120c19e45659c0e20a4704449f8bd23694346428797060c342b2849e83fb18bc2cf41f983fa07e41434443888611da444c28f0b720332148c5cd0c71087e148828f043d22067568ec28f6336dc3d88db890d33c7c1dd8f2090cb11cc5f5847690b73df47c648599b6e1ea46dc48579bba379242ac5270a3920b6703882d1c11140e78f85031e41212e0ae81590c7d21260b481610c7d211e32981770b3d058e24581630a1d210e182846e90832344324483d8a7211fc2394217842a085c0dd483b841608340dd4839811602ba31bcb850c6e311416e48378b6a2aa43f147f79f120ff43798f911f421fda41acf470e3a3d22419ce6b11be39b23f7c47f0fdd20c646e8a8290572cbc31a841d02ee194a3fec6e50e1e1bac79f86ef05ae1ff2413c8d7126a067c245482583b615ac46b8821982e24ca1f3cb810f26197c2ec872907cd207e30e81c690270c1427d44f189e2121a408c1db05e2203e47289da901b1ca45bf480b9e2e3cb2404cf2d1e7d1e261978788900b139425d4803970a0c340ed88e50c7504be307812f0c212006550830a8ac324ec49e85608fff30a429e47fd8de63dcc3fb8f811f223e823fcc3f5079d1fde37d857f06fe1adc144842705691fbe23e8b948fd3206c0ed47e78e3e1c8c0e347e59bca37ea3f1c92f187e24c23f0c60d09191e2e273878a8fbf) (ReplayFast.packedGroup 6 0x109a5a4ca971ddd2d0e2d88dd8968316c46eb4b3f952e3bc259ec5310a4e15c23c7ca290f1d2cee023803096732e2c28d8bdf0a251fa640c87e8820f0ab40838a60828305043114b3787e61132167c5b1152e33ec15386af16320b3a462cb170d72231259ac4c31be116462c889709667384c6ee8694965700b41ab4b298aa22ab2592c27117292c862f9841a8d4b1a9414c4b1f97162c445284b1d91ba2bda58dcb8b130a296a58cceb913a23aea58bcfe70aa63fa22d4ce010b512c4e216896b07d60fdc3f747d5861a147c5c284e5065e0c1c1f7835484eb09e413a81d08b6337341048dce8a2f2e0c6f98dff0b6108263ea8209170514461ef83d088b32e2c28b851088ab11645e48454961b15243e24b0993663e42487c90d121e071a583c6a90b012c061fa83d295ff33ec69088bb058d2bf6209874a86f70dec1e74afb826204924a7cb8509de0cbc1a542a399f60a8c4a74ac19bce37ec56047c792863b1a04ac1bb012a0e7a3e2c41306da215228bcc050a2d1af63e287c7038d0a8e15181f90d7a348257ccb8707a60f3c515837109152bde5c38a1909150ac60c282b095eb020c32049658306061c17a496387ba0f4a2c4c2eb0b122f2422c4949876a27bc4a448c78aa2258a419c3070aa225922c1c2991c223892227c04501ed087e4a0844f118e20cc10f85831e790a664a0829885a32504168458192821602152c94105491b364a086cc845b250411642a792820a9a356c9410d590b3e4a082ce938f0c1c1f2465b970e2c5428744998cb6271a10ac499042a2e0a4a4c94903a12bce17c82e095e3014c0184243812e090a343c7010d0d26464c9899095d3054423d40638752018c1cf4ae797162c544be860495af0cbc277846686eb084c1ba809300ed115e09b848308ad2b562e28f0a90af38542d485c710ad2b3e02c815495932e2c3e98b4d165a16f2561c30d0ad616d43f144958a4e150c1b6820f0a39124e249849503a1193e5c085cf0c9d1ee66db87b91b7105d65c085d7115a05d24b4cecf12d23b42560c4c31c2127de09789f70c210d863de88a712de309c3bf411d9d9e3b4408e8360957f197c326805b09d20d2a55ec64b1577305c3084ab990fe22345cb4ab78b9e1e5c33142f385e62e1a4d8c00503b525465a887c912a122f603f80d6810f2e0c159825b010e0952044c8bd09ca022423c42f393620bca546c7d3151920e603f88389567054c45e471f81b6038c38f86e30e022a52556c1511359098e134826317292aae5c182650292075a149cb8506aa2ec41494aa99d9e147c7684aa58dce20643c9862089e72e1427980590695282607e8a0895470dc42ff4a9f812e0fcc1cf49419c660a84718422f928208bc54c8dac845f08bc6e24a999b6e36e46d28bd91b452a5e77383711dc919867cc84851f3516ae33085aa952b1c5c40f4a938406108c49d47198e3224d2547c3d907c20f745ca4a8d914e1cbc4374805883e2012545c6670cd6071a034cb8500b20fd41a540658c16123202bc06500d2015c0574a89830a0a0a540c3f3005d088e11184f3060e3004238464991a207ec32442b184020ac253fc65910f529f64ff8a7b9e523cac2e28f0b0df929e65bf87930dd2184253bc023037529c670382751c111b2e454886e8d8f1b2c3638e071c1237fc6f98be31be11bc650c8985142517f65c58571187617f20c0c13103011bbe1b5891e8b7709341f985550b751bae37586f08aeb15d437842c98aea1bba14cc299059125061178dc68de3250437845af92823e0a16ac44f1e4a3cf2168c2d51066087c46385ae85970b2c41982d11d6d29be1658eb292870b2c758444f889e250a16bcf4105ad1d96147876494db2e1c28187a70f46168a033c433086e019a535c0ff01a522d607288b491ff0a340c282b091930adc47f4081810212bc46447fd915a1ff2522cab3081612ea415c82b17051d7639087290eb91c4e4cb87128e671f1c306873086530ca4399474b864a1d2a2cbc5450b2d0cb61968a4484b3267412c45a58b5a169231fc63f170d07f60fe8b8294cb1f1437087250c391ed63da8db88d1f1b0c3474a61811603d252fc89716fd26563e0899494b72c542de4a59965e16f2529c421084606ea528c7c90ae1293e21582e0949b2c3c5c54a4b8e2e1812524c665114e1f4c3c34a47898e12ca522c4210605290e79f82d69473175c27f4037806e034a51bc97d1715193e3cb864e9463015407b4a2d826a049c32f49958c1a265250fc3f507b11e3646e878c943b03d45d780f694371bac3774a15851e035202bc05700c20902504c07f0a8d0b361668ab894033ca44ffc9431e76113a4f9c88b13e527f63e7886e93f736dc2758db883df36dc0f78db880d70e5c785406980d201bc120406580ca01ac12048978f2e225a4fcc8a910f51f3e3e887cf038d27de0c781da9073007c00e80170a0e20e24f9c873187221c24ebcf171013202416b43679d9e0d9c76849d58b4e2e124e8cecf17ee3b421b3c95d06ce2e124e7c3fb00b203da4e4c721114e21da4c4c989170d136648584d8938f28f450e8a12920f21bc61188768667194c617865484870acc07a41158666241c5c241118fde044408a842c80cf10b411e8067048527165c18df10b8e270e6fd8e1091ef2dfc2dc88f69383139c23a8bed1345253e686894e9073)) (q (ReplayFast.packedGroup 6 0x20d260ac3f307a9304e7618b9e910f1c5c2fe4569968e221c43b429d8a5e15a211ac29d0469304604680f6981f2d4425b4b398a622c5459c48039706229c3de88028a930db42a44c0d96462db25e8c6a517a20a622d5c5d50b5515261f98548874f25241d34b6d8c2a2db2099c1630266122a605c9e30c0e18fa0bbc1770cad30264da871a896f19b425b4c079e520b5a602ca6f1d8d271679582d690072e0c37f8819138918de5c2830d1006173c31b481f8ed6207a4c1cc2108811fa637f86568a9315244c142b58f7a1fa43f6428985120ad24c8cb51161e2642093c12703b527162208c210f951e7e4e28b9a8f3b1e743cf8b96910b07e41518d211a1a1ff644287fc980707e43464bff9d8e2ff676e8b4097c32f8477f457386ea15ca5fdc70314f92fde04980f697eb23c411e4bbb9bba37943498bba97273c647964b8f809a10b259fc5670c792c962c288c31692169c75d86aa95ef37742cd8b07166a251a4deca1915ee307c321450b803e022c28540658cba01923d0ce071c1215dc59246f99b6e1e846dc43018b5e3e441fe8fa10df20c02226c3ef0899192648480e70c911c7e07387d70e3d0606208820b03011b36008800f13790b2e36682ca845b08b416546cf8d9a1b3a1bfc22d0d9d0a761bf829c85130dfc14446d9967e1b625a1cb3f1e092d0659f8f02845f08bc5a142a59c560a92599cdc316812afe1278abe873f0e7c5c349ef93de2e1a3d4c7a9170d25ee5c98b868e2325ec3884b0d840e2c3224ac40d092925463368950916b037445a48ff840223fa3c7c78f170d1d9609e8764929b24144a6430386062cca560cb8f170d1aa65608b328b031aa42c04bf3943223ca5f8c95301e9260607f898097df084c4c7c07d047919fe03e867e8fc32e0c31a898e8a27149c28940858c661f8203dc08500f5251e4a38580894312847cc4bed86da2f1a404ce110d49178678c880886070c0c56042998bc20a625f5c4c90d251aa634e84c30d512d2676d8b4890eb1964454887497cf0bb450e4941936625025f2c2ad0fdd2f8e2a184fc97c33ab45e0430397a2384204ac551060e0fbc181832b01292f7e52189ff0aea16c24f7c8d713de2bda16ec0971712016c16e439f8c2a27d431f42dd970a0e7c0cc830903ca0c3416e427d84fa21ba365ca8b0d951cce317873297b3173c2fa4bd791ae25544994bd3962a2e2a344c5a70d112f462e38df297872f0c2c04bcd83ca2d8a1ebc3f307ad2f2e1f9898297930af40774bc787e60f525e2c5af1f2109b602d826c97872e943544967969227444b34bc19d86230a5dfc2ab10760a0a5dec52d08fe114a5ddcb33098638425dcc52d12a52eae1f98baa877308b4367868887633c7c79083b107722e522d9cb8b0a8616ca089c11302212ede71482a489273e642498f9a90eb1ef4442887492930eec4a449318a8606ec16f8930976b37045a0485990b2159204ac24d01291486290851c86070c1c12683030129230e76c8b488c4f0c7446146038c4e180a5d8c68d09912ebe108821303752eb61b688a29757024c1cf456b945215aa250c4a11f352ea62648de6974f22b451c4ba589921a522efcf1f1e4221a44a444278bbe109a5d1ceaf1d8525264fa894897433c4c5cfced916923bfa3d4cb0f0f512e765ae80050ac91a267858dff10ae38a415289431bf6384436a8ec71c4a3b7414c8b3f1d5a1b6476186889667379c6f889c51bf62cca5cdce2505310ea62648de71bf501ee03d861e81770ea403180ba918b025c04343018afe2312170c30105c11a2e34585808947024c07744a18942128c0e8456b861a15aa5cccb81114e226a5c9c8dd161e058a12bc2c5114e25c45c18bdb012e095a55bcab717012e462e78662971f3c047898ef514f52e360468a1c8653014c19445738ae606ea5c4c09701dd2df614685fa96f714c447846318c621cca5bcc6ad059e1abc5bbc35d1d492dd63d68c1f08c115a61f0856896e70f845ca4b718d561aba5b7c9e709151efe3df87c1038d2db64f1863e92c70fa44b14a5197162c545284b6b8fa627225b4c1310c452d9e47088908f073b3c3c18ed096cb0db41ef87608c3b1c0430e42e986da0ba246acb7f0f261b9c32540658fa201921edc3eb07b60f4a032c63300c91c4646a87108b0f161c462478f8c2e1e3a5b1c86903a20ed678f83b51e412d8627c8a1296bf058c18649759e3e3c8443489750a05101e30584068f53237428747a18f421ea40ed4b5d9c0e09d470445b386da0d42093c127026a198a2b5c7e30b6615aa5adc1e303b505de0bf817696b309341e7491f86e2261448f4b5794662e5a5aac19d1092076a5a9ca2912412cee0198b3a969f1ab43574b179702175c2ae4a9786120b822b9c2df0ae51ade35b84268fef0fcc1e945b1962e16bc3fb421f952e16c467d821e85a32a5c67d85b105a11a2654b8b170d1123d62d88cfb11e9250658b87f68d5f2a5c357428b8b6233ec4a0828a8bc333ec2d885e08db32a5c36c4451952e1142153ccfb0b620a9a356ccfb0b621ab234eccfb0b621a722cdccfb0b62166a2bcca970b6233ec4a08578852f33ec14b468b99f616c4345494799f616c44a3452999f616c429442c799f60b1a0fcccfb03f113262d884c88af716c467d857a8d8b16c4362400b8b62002c6ed8dee86ff2c5c1bf4427962e) (ReplayFast.packedGroup 6 0x10b461c4cbd9e5627fa65dc387143932e60dd805302a932de0a882bd04c132d658887171605304607e8c109967024c30f4cb186c22e0a657c9030de101b64818ac280bf01b402f83a48f37379428b8e0110ad07a63cd81e9170132b602d85d70495018e1f7830700c531e62968c78813b02740ea4cab85461b0c6d68bb51bce15ec181829888430c142108b289953121419e4ca786e20f7c59a4abb9f4215fc55d4ca597162d444c2857084732dfc39082388ecf16e4550876690572e0c454882a99470174549871a9943017438d4c9f945604ca64ec3f3049a0f3a388c8cf0e21326e1f9871b0126287264ccdf1192f01743774bd18b362f425c6c0fd1719251e6f989469793290431589da812302445e44c95884a104c3024af183761c6c5784c939a4222ec14b41818816060438d878a9923199c3b846ef882a1bba411c8230e29323e20584e7097131ee7528c2c95771ae435b82888c972dfc20187210c962ae455d464b96fe1c84201864a931326244c285430a3507b66db8db916fe17a45c081ed18f507d62c781f4821b10b43f7804d055e04340794b35930a0fcc1ea44c99a1a348445d8af686033e24180415f82be0584003429985461b0c6d68bb50d1a13245dd8ddd0b360a6459a86a4967f245c5be4acf8b6a2462028c32f00a117c6550832a89df10b417e8478889b1d6c62f435f826e120c229434f87f6092a02ccb8b161e3242028c44d069e2e2c02885f111920fd414e88a5159e03fc02c84ef08160c1c216888f061e11e41ab82ed0a960d7c4a9478992062fca02bc26500ad17c620585f10f110a7e4568786853b131414f829c8f13102c028834f171611345c1878911f50146205805089a309ec1904051991e014427782e1060e0c3c25d83f500b212fc2628b3f094613445fb4c8f991e2b5a648c7170ae1323e0c181870cda0fbc12683ce991b04c428045738dce0ad21a7c4ef08ce104c0288187030615ca053c34f014e0d2a53fc8a90fa629fa170c36b05c1322e22886da8a6f2e0c103853704d2096a644c2c3090d321e4548c868c1322343044c878fa21dc2308c8830dda1842642c6150569261e4c3813289a30b0c4a9449f8462127c5da82a309a236b2226c44d081524563ad89f6889b113419784ef122a12c40c1824c934b1e5c30d494f934a26a4410444d889a2e2c1978b51129d318e58a84608c972ae4325444d889a2d4463144f593c213d2289cbaf0a251136197844c8f1b28a43c64c83899612ea13cc279015d320617e81d095f719646864051865e0142268cda509a23432028c40b00a1015e283805703a101462f88050939f080c57d488780fe02ba377c1bb099a2bea028c4ef17de0142056ca290b720e32034cb8b161e221a028c6ef00b213bc1fd8307015a01a45c58c8111be223c64183fb00b20bb44e78acf011a23240288a0318e1320e277888f00b213bc1fd80ad05da228c5fb89cf014602341c9850503a222fc59d814d04991bbe0348b8317161f4c45487890cee228c377836f167d29fe4458a7e990301a45c584ef16a224542588183049a228a63fc2bd170529665c587d314b131f60a889a298f707a40e84609944e182227ac9dd05e216d427a4a5b97161f2452d490b93fe2e847944609968e2c2c304436992160da2120cb9504c60a541204c7984ee08ea16dc88b0cb20dca028c1d105b601441ab4c2b830a30ac3a641cf857a073a4cac66f132907d60fa8b9698eb19b463a4c77899612ea63ac7bd11521d32639c7bd115221e2282c1870a0931c61a5835712062574410427784ee09cc0e84c6f8f5e162a636c49f1b1d31ae44e88768813040c2044c699f5215fa61cc147134513d627a853c8ca3194432a8c391705319e109807698cb01fc06a47f9865e1fe2631c41f0b6501a620f80690b65015e03f80569897150c45f49879896261c0fd84d906d13186150888b019909560a882548d7b220c35e8870938737944e18b9a893f1a3c5da849f166526460c18211029a2da2056c0a5015a0d5a223c7d30e2e2642132c265088d2fbe39484b0967f13bc48a85050961253e1fa83ce8a0b060c0dd4447826e1402034c52708262c345c187d3167e28645a8832f11be13bc25884bb122a2bf40c187290996111c1fa805900d2060c4818a0f129e135c28280a117de06ea034c93500d202841ba81ba975b0fbc1ec406980b20fd4034895d06ad2cfe1978bac8f6f104c25d41398f6e13d409a81390b162cfa62fc7c911062582612c98506e2228a530c0fd14c125a615e809707e606624b0c871184a21da369ceb9170a1b5c3698ecf1da225a476389611286159462ece110549316e0fc82a31a4221d46864bff92862ffa62cc7331a41315e2228f78925b0a8c4964c55913a195a609cf131d5e304a629c6350ca50fa61ee83e907a9313e1cb80fa989320ec5444c4597162d4458d4c439a1a2bfa61fcedd0db130de77a86fc986b2c1c2e38af698632bdc34e85c7160d24b63478bb48d133ae45c28df117063a94344432b91ba24b2170c32b05c130b65c28eb90b4e2dc2615cc2710ed30a61ef83d098430c945b24c1f87ba0fac1ea4c1d823a078c5544c1b816a03da2aecb810bae15743654c1987ba1fba604c07d1811305e2818f2885e7305c179435d970a3aec1ae8bc08f4f0bc43d3858a80f701ec0dd4c1791ae)))) (q (q (ReplayFast.packedGroup 6 0x1b462008a3d01dd096e50c897a80c32e0c047806104b5113e227835685fb0bf42408bce87471b4436a8b191d8d0be617c8af301620e8a346c2a30d19208e31a871594821aca267c95912ae208c26787149a4f0bb414d82ff09f5310607e808d01f5170662085c09a4b1c6c1e74d239b5a2ed268fcbb7041e3872462c8c517051de64538778819b2e1c2458a2b0199347614d8a1c8a2b020c28a4d1b89d2139c5c087210cc534663908b7e98330f8460c4c0f9206303a68bc3f30485345641c81d09a270ab45f84c1f87aa307c5b94d11916a3de20a1c4e909ca050c5c24d0f915a125a2c4c5890a0d2f065c3897909152a966ff8e148f570d5405d43a58dfe2a92037cb851d72169c5e0406180c201bc1d247a59b6e36e43d287ab172d342e21284b296b71ee45ad4d099bba130c34546018fa61802683c2e9171534162f48b7e98df31bc5bf4d0389ca0cbc2584a39827a183a3b3cb83115218d442346e98dd21d9a352c69d09861a920a1ca39170104ae095814292db154c4b685188fc32e0c3e987e099ab2dfc3928cd498df16e43074311862231ba172c2e515e524ee3a084351025050609581408bb304c449d448f96fe220c2ec4489948627fc180c57506010a6e14d8489091e254a093c175024d05ee0bd817f0fd934060e388cf0b55203640684b0988331044974cff8fce187267ec6ed181933ee0a4847699f3102c25c4abb9f221bd455d4c339866186249cc5511271073e5c0818700a6073a23ec4dd08fa2f3a67bc115121e0d6259ac163091627b40ed468389ca107c341425f915a0b14453825f17050bee2a182fa93fb229c4fe415b8cae056c2cf4593829a0cf20bcc98513160dc44c686ed16221f24441875b166a22c45c28bc7194e09441f1811506720cdc55088dd061617c44108a830b5a255448e8a9503c205e40dd8593040a0ad45c14b35931a26141b88a570e2e232c59a85ad0be228ac5e34cf58b5a17c23dbc4c70f6d33ce5bf85b90bb1327e06584d9193d33c608580e916fe225c2da853c99df18b44f189da96b71ec45ad81ec93f31f4c4fc42f784121f2417b4ced899613a425c4b1f8e2e2c7a675cb8b13160162674cb8b12fa016259dc3391675339e20584e7111e13f461c82ed198701340aa4511864a1442220c1530881330621285e699572e2c4c2805889e72e141fd830709e5271e50c832a906b0c244e346c188161b02320cb8514820f92066c641106a020c0664841919e2102286c2090a1a17fa64fc7270ead30365bf875b0c1d302e453849697e701445bf4be9884612c25e8c40f16d12efe4b2846c96db28f465743219716107c2d9426984d20c8224dc3f1090d0c8624d832084970c1c38341118222092a47ac8f516fd0d7e22b8be906bd1a66261882d1705184e32c861314521ad42dc888b0d312a463748a9115051746041875483ff071c2e881fe966b233c26c88b117092c7602d85d7056603ba578c22f0462363a4c3c3df193d1ece4c38b8689eb13d45bf41398f6604e255acbd105310bce5c38a2905e50a161428bbe8a5314a46554aa78a0a2bc254fc5291985144e2898b8a9323240c08a83ce822728d40894823835a208a0e7c1cf17011e261b88b34869f0d3c5c2429f8cb20a7a396c9790f1110a621489908b571cb42d5408592fe02124e7c665141126f66058b86933f2db45c34983981a2e1a4a0cb1d170d1cee2748ab486670ccc5c1445b88b62e2a334c99f0cd119fe5c189830cad182655386088c93105c4e74205840a19fa032c97f00c918c64bf86308bf3006c00b81ec8bbb008400e81ec874315441d04597883e165a2c8cf791281158614780cc895f0af4671442b8aa213f20cbc42b032e2e0419b833900261bba215c05d0e35065e0cb8339066e085c215828d0bf110ae19b819700ba245a204c9bd170d065e19c8337079a102419c8337099a0cbc5c28551079a2d4408a8197064a2e1c37889851432025c6608bf3153e0c245bf87210b4a017438d81e1029e16444dd87710c9223443e98ad11042058c2ee89ef0ac110265c5873b00ba10aa0cbc66d012e1994503832f170a0ce419b83cb078a04542a68ce7084a33a40cb83e512ba133402e829d0e36053c5b484af067a11fc23e810f17e2117447782ad005a1fbc21683af081133a64cd81e100ba1c6a2c7c58f0b79339e6738551065e2e141e68ce90612239c54f4ce98ce219245c34ce79336078402e871a99cb0bfc0a482ec86ab0d5401c834a99c7025c5404ce1898e12ea66fc8df11e13376282846c99b729ec16b4cd9822a02a22c3cf9d1fa6161a5e7c479179e11d266bc95b0be9044e20083d482230cbc5c2410f8222044c087842c99ab2dfc37088f699a705340dd4c49851a3122488c9111715334608286b298db31b45bf456d96fe222c390856c999f2dfc3908a78999b2d443e489770d79264e5c58b511326244652c8c511221332e38b8b8a99931f245888604949f2c3c6524549949e06ea125cb8507de092a054c4cb0965021e1f9836d17060acc54f8549012e00bc054808703a12ec66d18b8116fe363c2f48bb0998f137427189528cd31f643344385870a3c7a277c4ef03a13316183808881370744175809a8e171f2438540cf807a03fc0674bbb82920662181c3031775330e6558b9a9983100451a83a4997f244c0f64c3983a2) (q (ReplayFast.packedGroup 6 0x1144768377103e035456680830c7d13fe5bf855104462e0445684e5065e34641b9840b117e054c1838d7b011e10b41f78355171e24fc4a28abf0e8a1d0c5c382530fc50ebe0208b2a85c3012c5bf83570e8a1d0c1ad87e28213065c2a88223170222b468c86770fba1f6c272866d16a20c1c2058d7b011e10b41f78355147a243c3788b86820f102c272831f19c1023e047855109ca0c1c205830f04960cbc1f782e10a9a041c1f783af02120eac518824c820f041c1a5c89909750b861f7832f0aa2088c5c08cad081622fc0a984e51a3222b427f88f9170e078c1838d7b0496340c12984bb0d4a10d45bf82e1112e235c2f788fd0696009c02e81ba8e0f1dd468142e39716107c38382e28d0f1cac3434b338e3611b22c4c267085a162254cc0ff198524d6205845491fb251449f89348f0b2e0c04b878517b623f213ec209058a09f2151c2a3176a2ccc54c868c92df1ef44b74d87960e07b45d24d8597d6160c5cd8d83898633f26c0cd8f03f135fe6c786949afb0af404b80fa9af713945e74831954220c224fc1f9093e34826bcc06d104a1a9432745d186da1c6c3b785d1136935ce3b88b7e8f4f222c24b452393c21e743d3421b8436148a42bcb7f1542215a6b6c30707f614aa308c61116fd35ae5db8d349ad3178c44b4cf3975a145a295cb850be614ac0dd4893912633ca6b3c68d174934ce1ff8d329a531d6c4f948578b5a215a67fc8dd143224d231bcb85146a18da67ecdf1174933ae5c188a70b3d28862dc8a21125d134e33684d283b32e5413181d897cb0b045f24cc98aa615143e847118e22071a5a9cb53170d07e60fc8bb516662a646014c9f9aee36b45998d2b1b22300a496cb7f1b1e17a44964b498d1e363a354c6c50d512d0e47a8bad0d8e145c6be4b419dbe2d02537cedf16851b6676f86d88d5f3b745a146ad8d5a2d22153c2a70d5d0e8e53783a298db29bc764494392860e8a62dc9431d910a9670982a49737384c5cd4c2b9bfe385a578caf11bd12f465788dea80172bc4005422f845e37a25d6c22f1bd523d6117800a8d2723d4349469591ea1a52347c8f51bcd0a8e151868e8d870a8c36141f983f21a3a352c4cb09d212ea294c775175906de29486a4835f062461541ab835e06ac0db834d120620823dfc7bf19fd2cd659a8b869083039c4204ab580262f420ffca8b03fd29262948ab4943f2d44524487b8e42227c43f887a87ab0ffc1ea464f8c9e2e0218ec31d143d04ae20b818b02550ba61748b8a8287139c0a14a4f949e2e2a2ecc2030bb109a629682689763039467540db81b6327a3e8ccc917151f061b789b4836b26340da47318c5e1f44398450d884a14322d5c9050b5502163e08084925324a4493860e896f240c50c81fb096d2bee69088bb0af523ce48188f2910b2bec690430386062e04205874a90af2dfc4418cfc8b1b38745788b831be2359c62d822d18da215a181c3030f922dfc39088850d8608bc70e858d16a2232a2c6c96f1ada31b42c646a98d8e34a22c6c22d1af22eda181c8cb1af60c0c212818509ce1632181cb7f1b462bc42f488bb1b1e08c46958d6912a22d4469081f9176235cc6f382cb054a1aa41818df31ad615ea6becbb7045934a6694822c9af7232c5c38b51194e3084528485790ae2eda6bccdeb0a2d35de0fc86c29aeb0dac3b04d739bd6379c2d44d71970637cc2618aa4844705441114d6f970637c42e38aa49adb37cc5c1800b09861b226b5ca491a1935a60058deb0d8d215e6f58dff10ad359e6f88b8300161b2436385c71bba37a2619cc3316fd0bf620582fc9acb01445bf4d63837a0cf26b0c4e909ce13fa6afc099066535762a18ce69ab71b5425d493b930a2cdc3b78527184d14d62a185e708da24ec28245218a6a14824a3c59b128d35660f0891c93af3de436e8a1b13ae164255ecabd16fd355e38e80d09aab13a46768c77066e14120d6c89f0359354e1ef832507a5251e61a89468b430db445844878b4201da1eac2c30a82121a0b0c3e314060f520acc15902c2194a6a8c30d1041353e5158a1917d935363818a7a9a971ec43dc88249a9314c4209851c9a8f0744176804708b935165c5897d165e116a6a1c66d16a22db2613c36d05f5259e43b8c2710f118de5c289030c6d0d761ae89671185146e5c5836d0a3535062a985430c0933e62738cf880f7093403d40398072011422e4d3f811a017c50e4cff838e1b8467f46ab91862d2458c86aa943f0f7c50f47fb960e1f662fc87b9173912460c68490883b00cc0dd4407970622cc380841c8373082416287fb0ab506d63ec8406835b06e40db81b5035a1e5455c8006986730cc30d4c559706133c62a834c93e719944f94d3d82a6312e20f8c4a985f05242418472956f294c45f464f956e30bc3274d3b96fe03740658aa10b5a303269cc3f301e920a61f98b8c84d720a41358b8293d73c7c4f58f208a4b0cbc2924d37971625f452d4d359d762e141d186d716ee250a55dc9b31575148e5c185450a4534ce160848684932e141f782489a63175c45988228e2b175c38a4c53965e314a624c2b7189134be1ef831d160134b61f9836b079d22f607e88bc9a572e046d185e91a4534a63cd8bb69793145c42b8dff174f2df46f849e393c62f225c7cba717012bce240848305da0fcc0aa88a5171d1b5626e84e31729) (ReplayFast.packedGroup 6 0x774441888b1bba34346f2879b0d521a345db8d85074600ac10483770fb621143e98b831be6130c5d28b071d5e31b41718b871dea02dc5c38b8b0fa62e0c5a8872d008a2e1205bcf0b12121bc420080451706130c6f98b8b16a23f4c2f48b851d72025c25b85a71d8603dc6908fa911862ff445d80ff169e15445558eff1e2e2d8c38186fd0dca02da015c18d030e2e0401381dd09e600ac5c38b8b16a216745278bb11956295c33789bb13fa0b145c183f3171100ae01582dd170902de7978f2905aa0b5c180402b970e0634015818709e60a9c05b802707e62e2c5a88b810b3a102c25342a7831a38745bf88831bba061c6c782311a5637945c085e91b46222c686868d1b0a2e2c5a884f30b3a132475784c71d4a16145d6879b176e31b43558a6f0d520e8c1718ef505ba11d2015c52f07e62e0c5c5818d16a2061c5c084f316fe2e644538df11ef20094150888b1106167425680b71c3a363c1188d2b175a37743cd8bb70d5237942f48da31a1a1a346c283a309923abc63682e3117634847e9802b0996240c26388371f523a945ce85031432169c2c286ab054e01b45378f010dba3c643608f2d02a60b240ad8591165e0d8c16b402b804a0a845bf818d11162e2c5a88187170213cc2568b83130a2a34216840b1732229c05b887f111a009c015845511be0c9c29885bd159203342a98b2708ee11e40a9824f0f32100c27c85e30ac6283c41a452f971606345a881871702102c01282a116fe222c44184f30b3a12b405b8e1d1b1e08c46958bad1bba1e6c5db86a91bca17a46d18d0d0d1a36141d184c91d5e31b4171802b0032047477a82dd17fa3ae476184bb08eb3ea47bc8fd3098e3a9463d86ab1e021c4c3818f191e5e1b9416482d70b210c9e216845511be115c04d81d1014a2864481847908ea20842a9815302b60c9a256c0fd18c9129e22e80ff01fa10b422a8bcf014a0bb40a4855108ed0b7616e8011001e00344c042dd85ba02dc015840b09750b760c684f317162d440c38b8105ba38745bf88831bba363c1188d2b1bca17a46d1888b1a1a1a346c28bad0f362edc2ce84c91d5e31b477a89d117fa1aa41d182e31e163c5c3728b871ef23f4c48184c7106e3ea475285850d563bfc3878f13059201142c88b8305ae2e6460b42dd831a38745bf88831bba061c6c782311a5637945c085e91b46222c686868d1b0a2eb43cd8bb717162d44279859d09923abc6368ef513a22ff45c389851ef202dc35483a305c622ec6908fd3004e00ac2e286dd05ba240c26388371f523a9450c85850d560fd477f8f191e5a0b242c882d70e2601141838b831be231c452c8b99059e26bc41687ac85bb102c05b802b097502de0c68e1d1b1e2dfc0c38b8117162d44279859d004a00ac0ee84ad094e02dc5c58b87130a13a45a8859d161e293c5d88cab0b7a295c3378553137627f427282c517062e143378b87161e26145a887550a2a240c396860718c20efc1e182dc816f13947bc8ef51f5208c46958bad110637743cd8bb70d5237945c085e91b46222c686868d1b0a0e8c2648eaf18da0b8c7e98eb91d862d042df83df111623bc0818101016e14bc17645bf9d4a31ec5928f010e261c0c78c8f2f0dca0b5c1648590868f17147858f12816f0bac22a80b7068d14be27184570a5e14b42df4ae998c62e1a566cb1f17152a1627386c094f716f42a98ce68657151c06a8d57051e0caa4c0cb8509ca35b2474cd6f1bba1e6a39ccead18b5160645d8d0d1a4238745bf85e91b1e13242c083611be51cbe5bf889703b616d461945ed8a4e309c3b78495161a309c5188981170a1ce45bf83f31706229c104854306da24043ae8b990e6e2cdc39785ed07c621dc43f888d170e234441087d508be058c0ac8ad30abe27d44744a318a4e00046138213127d26062938001184e26043b78c2689a72d4426949d587e62f9a4c0c21319ba2e0249fc429123f1c6c66e48fd91fa2dfa487c721173123f6441823891db132c64742fb8a4e0bea39cc32516c9021e1f183d280c32e0c10c808705660fcc0304125801e1ce409248d39d5e161239fc1ed17510bee5d782df05f51cbe4ce8b368e571f243bf47139a9a2e1a2dfc4c11ab5146e2738ae889ff234c38944f383121cbc5c04491950a076a227ca290f510ebe1928c2886c73c2c5604357865e139425d411d823a27521a5cb85065e13ca171cc3f012a1b62170c2a31a563642125c5e918062e92111cda3193d04265ad8ba481e33cb478b80b997fa2d0404acb191d85023e1fa8980805f025c0174045860e1394205824b1af6023c2168045065e02e407883ef06aa12ec20d84350eea063404a842f0a520f3c1f18c0e81e30cbc022830709ca2e2c10c849105c502e61fd804f012e113a025c7031e5e29ec5ef4045865e15440228b8b08160c1c6bd851b08662012022c307081635ec047842d09ca0c3c022840b060e042419784e507de088c6bd808f085a092c45184bb07a6258c12684c50172012c04b8be501f501161fd804f012e0cbc1ab804506c603c415682c10695088e08483ef065e13fc32c8b870cd6199c18384e5081635ec047842d075e15441118b811a3222fc0a98355171e24fc45685bf128a2ac455f800304962dfc3c9879504a6228c48f86a507a609343f18a2b0c12012c170873f104a20842f1835711a2))) (q (q (ReplayFast.packedGroup 6 0x2c54273840b07fa363c0fc8bad1ade2edc3e38bfd07aa3f4c6908d7703f22eb45c185c71be223d43648ea506fe01444418f0b111e275c34489751886185c2b943d588160d440968b5107e62e34273854306da0f5459b8bed07d20f84086842987c2223c2c98d27193504b6096840b0e9504b65bf80511d7238746908d77170625bc6d28d81175a35bc5db8ea50f8e16344a18b850b4e30fc45d8351162a171c6f887c91e160fcc5c6843f02f22a8446e840b015a3ea468685bf0f3e3ab4357806f012a10a47e9867314a2296c52b8553025a3cd42448ac118f613f45838d8f03da1a7221fc3f3171a2dfc0288eb91c3a34846bb8b8312de36946c08bad1ade2edc75287c70b1a250c5c285a7187e171c1fe84291fa61cfc214840b07e62e345bf8051170a0d4458a888309ce1f244c28b1b1432223c53d8553058a232427e8877087e06bc33782ed17de23b43ad83c506360a3c477473f9e6a3bd45fe8fa91b1e300c344cf791e163e244eb8689076a1cfa214c40b07e62e345bf83511106139c3e48543111e13f467389d5058a024c43b880d08521c6a096c6ed110625dc655899b02591cd66db8db90f6a2d6c39a87bb0ace2f5a4a5c40b19510d465c5836d1716107c2a1835080db286403642339a1a324a096c7710c1a04b4119410982122c1a48ccead00dd24466d28c308f730ffc64447918bae1e423c2c4c719f11c3e63f8784856b1ec43dc82b4812b3c2c38780951e2d1abe78586df1e2e3bd405c40958d5e0254537479d8ab227ac3ce490d812e0fcc2f5479d8f3a29b247bcf1f1e4208a42c089488ba7369434644439d722e1460285d2886310c4221440f881e210a2c9c4110b2523ae1b683710bf921f64c6873286bb3abc761835c8fa3024c5f8474d8b4e2d3a389c87d18d51a8e5c38b150c2e24743998b5284d738241358e06823b008400f811c8b0303a40768aa889af046408d8aa88453005c00c811c824708a45c5812316fe05e45c341238b0223ac09143af970e0bc438943a7906212142058c7c824708a4091858109ae2dfc0c3818317162e0c59789110fa209341f983af1a4a0f3c1108b8703be045467a87168247160447582290b02135c0c18187049a016c5c58b1109e62dfc4418123074e1f245c188a90d461d32475c42100ba14121d3c3f3178e34945fb8b870b96024c07f83a689af2e2c58887c916a2135c2b8867314ae266a2c0c5810aa2323c205843918f9174e2d38bfc8b0316045bf8051170d16061148b8b16fe2e142c085d311d605e45c348eb97062e2c5c28b8708d72c443e487330e2e35042058c8f0872270427d8153061211ac42081c68ba31c5c6a2458184522e2c5bf86ed1106016c5c381791a76139c2c084e707e6154c205888f191e119c27e843905da0cdc19c85d1138116063e884250e2e160425845d197ee334a2c0c337067212e40ef81bb029a270421c44918c8e2a1c24842ef9b1e0a8a15ac9b103d908a6475820711d608a43b78b36845308a45bf8051170d08a65c38b7f0dda220c5c28b8311d62c8c6108aa11206286446e85811042255415a8211042608a45ee8a191542185403681e51206271c1478b23083e26242e8836d154e0b9417747f1823a2dc2096c7f10fd9048e09681231231205e08a85ee800f21f444e8817000d23ae2a187c4905b054c19e47558c1a1c4c4ef82b48e2718344bf863e8ae703b408d85728dcb045448088cf0bce1d6c37084cb11ed1ab63558efe8c6f336466a46198f922e2a171cdf305c62e0a2dfc68f1b1d16de4618a6e8b3b2e1c4be8ae88a7f14fc1fb8c888b23301418040b99d5a02e2171cba905c516165d48bea8b0304b40918618817331b405c457d8e36119a078cead148631b40784427884e3ea42be450b9706005c2854563920213fa021ca3f001100d601a804308b900ee016803b08b909565c182bd04a914be21689348a57155c49d8b028a2f2e043cb85b686cf0d9c5b844a7970637cc2618bc288eb2cd4201436398060cc64568d20864f145c3cd83611bb90c065fe88eb16810bf626189c285af17a45d485e91c3a0b5c1b0879f1be60b8e6fd82dd8986160a16bcddd1b090a9e522863684bf25e4230425b91be26dc321402b96fe17a470e8d8f0b0232c42644025831a13cc0158b8b16a200945bf818717022dac1988b8310ee0b14013825987e62e22012c18717022e2c279802b03ba0ddc012825f0022003c0068259054e242452a899d04b50a9e18484e507f614aa12dc76304b603ba12fc1dd030e2e045c58025170a0ddc48684f3005629544ce876301de096e12d8b8681df2dfc5508a79112e2b3c0ed4025831a2dfc0c38b8117162d440158b6b09e60cc45c18027004a03bc332894b008a06345c58b51030e2e04279802b066203bc33280fd01fe12847e98b7f170a3ea46868d211c3a2dac5c187c9098637746f985e91d72363c45d8da30b4e2d3c60182311a562ea46c28ba5160e3abc14586ad1e022eb428b8bb718da29bc78c8b4307460b8c3728f791f123bd438187131e5e0b5c1648aba81df2e2c0c6818717022dfc5a8802b16d62e0c2798331004e0dcc16280ef00562e2c279818d06e6061c5c0802704bd03be5c280ef16a210046578b8681df025c07740b789ca0bf2015c18d17162d446c7823116fe061c6958bad170217a470e8da3004e) (ReplayFast.packedGroup 6 0x22a43de8b7f00a22e14441804b030a1ca421589610ad22d3409c406589ce102c0378064810b3ae45c285a70dad01be44783ae80cb102c03282ef1c39019677a808516fe2e1c0288eb91b1e08c469081f9175a35bc29f840b0e963a943678b850b4e1b5c2288b831176012c2e283fd09ce3e247d48f351ef22edc2d9809512fa2c5436e899f14361bcc1d38f89010a0ff479a8f7900962e1c2e28ef516fe014475c8d8f046234840fc8bad1ade14fc205874b1d4a1b3c5c285a70dae11445db80950dba286c3798fa90b6625f458a899f170622ec0df84cb095601946868b490f3e3ab40378eff1726290c5848fa10afe118c1448b370a3506fe0c1840b0bce1c6c1f98093171a287407f8a85037a06fc25143a791da01946868b490f3e3ab40378eff1726290c5848fa10afe118c144851b17da0f741d3406580a22e14025861700ca1b9424c856a889b3a94226421f8af23cac10f42d59e520b522d7c5af0de9165e4d986f48b2326cc7c9458d9e323cba2bdcf170dbd15ce78b8f2e8ab323d4364454f8d8a1b2229fc8f50d8d002e00586c68a473f4c37d451d9fa61ae228dcfd30d6d14267ea86fa89ff3f5435b448d81061232270cb5117151226074848889a7277429141898a9e06221a8c4e306a112f63de87128933220c2b9444f889e2e1a0d8c0cb10ad06ae0d881aa88d703944204453801e2ad2223c16b0af510f64878b808877153c699421b84362e0a219c16b0d25104620885d8886303745d840db8ce2036a143c591088505ae151868e827318c4520897d0f922dfc4418b8310562cbc4548635050e1f843ef8653103a20442e685b5027217d411b8a9d0fc605ac467442b881616ca214c7fd1a190de61f98d7c82970de42a2840d18fa2594219814a875f025c21589d4829710ec25e814b0e350e9e29f840d07e62fb45c68b370a860f840868428867f162c066431788a21b7217ac09919d5081e1f183df19e905ee7528918825f0c245944125970a290419f4085970e02145bf81251716081c2128b87024a2e2c5bf86ed110634ec042804b0f92081c38b860d09ce2a84591812f17162dfc37688831a760214103871703be0ce419b86ee825f2fbc55e812f02f60eba103c04b12fa1bb45918cc9074d04962098085024a2efc1038316824b139c2a281510efa0ce419b831705ea0494218431789ce165c2a2851d087902165c38d6500962e0c0428b87062e0f465c58b2f1a6d0c5e18b83d1022a2cda1e8cb87170a30845bf8aa111ba0c2c5c1804b07a22cbc19043d1970e2e0c5bf86ed00962c8c44187551a7602143de849912fa32d218bcb83170e2dfc37688831a76012c4ca84470931088608a890307a1002655880088247041431e4085810a2e1c0288b7e810b2e142738b830f7a012c235812317162cbc5888b8715ce109452b8221009604544678c83101a02145bf884d0dda04bc3aa422194ae29540258b1117062e1446e8b7f11061bb4550830b1a761d540e34123970a048c2008221022a2efc4c8422188d6048c2008b8711ba2c8c5bf88830dda34ec550841f170a2e0c025830b0eaa122424c8aed15d613fc418871114ca1d6c24289f702a6209c4d185090441048e2298b870246045459b4123809611ac269898316fe2a845c288dd02462c8c376888317060c2c18b87550236126457584ff122a20c2269caed0933107c2d9448982323212235c8cb08a72e0c0258993083e2d442d9444d9d5a01bc77f42cd8cda22a43b8426d93361af20d1c6390c7609b416681a30e75012e205804b0f160ce419b8c48887f0cdc69643d5897e138425c43b9930a12621a8c54b0bc90bee46f845285df061427382b707e62bcc5c6859319ce14e42a58cf90f16131425f87d10e350afe26384cb00d908e66908c43180619943bc8da48097102c02584210472061c64b42398096154463e84e719f2119c21b8ca283130afc24d412d8816154417f84810a35012e0258b86812b3a945c28eb90b4e2ffa025cb7f11062e0c1a8804b09a6232c1a88b83009621f45bf8051170a2c543e4894d012a1bb40bc871708d620c46a08189090a102c4e084fb02a60c244208a94812b04b41a8804b170602545bf841f0a862bac0288b85129a21f42738a31038e078453281531086247c00682fa825b3f4c1a8804b16fe0144273840b07fa223c5c2894d1706220c2698f351f5222a470e8ef5025a343416d87250d4504b65c285a71d723a945c185c71be2363c11888f50d920dfc36b84511e160a8c5d68d6f176e1f1c5fe89d710d225d434482390ba502561a88b8316fe220c02584d31e6a3ea443e80511d722e1458a85c71be238744b7887511f6317c2268da51a1a19ac394898b00161b0c465840b0d923a947c482ef0b4e24042358bad1ef20ff45188d8f1fa62b2452d868d0772154c5938ba909fa1cd2025cb7f06a2387469088bb025a2d445a68b471e6a232c77a843f02f21e3c6868d8107aa3f4c7858b830b8e37c46bb88f50d923a941bf80511d722e142d386d708a22eb46b78bb70f8e2ff478b86df1f52220c273840b111e363c347879f1d5a01bc04a8eff14863c4c02585750b6231ec4ff8f290ab227ac4ba89fb0472244221fc351025a2d4477a8e1d1706171c6f88d211aee23d436488cb1d4a0dfc5bf80511d722e142d386d708a20fcc5c68fa91e6a)) (q (ReplayFast.packedGroup 6 0x8d605c845114361bcc29182350e7f146c394873f1611135e5cf8109823a135c1148108901b2e7c1148b068ff704f4606451d94862e7c3fd41f58e5214740fa41bf827206fa3fec5750fbf2f1437b85230fbe08d23fdcf13140215d43f445af8e52146a0dfc5af037d1fa65e286f70a460a243efc51b0fb31ca41fe41bf8a461ca40df47cf8b061f643d141fb8f9e07ec0e347d78b06171c21947d194861eee58487288f73202c2b9858f1825002e578800a8f6b2f4400547b180de2f423d7cd8117a11e8e2c2879f85ba33f45cd4229823a08a45ae478f92fa33bc408473f9486202c2b9858f0e7d1e1e6f98b83098615623b4cb850b4e1b6a39dceb9170a2e8c39d47638d860c445d68d8f02d50b6638283fd05b11d5646986ac8b5316a456a86d88e9b1e944f886f882973ae40a544d385e21e8c269473f91a61ab4789473b8b4e16da39ac5a70e21152e2d38b9e858716142c0428b9492251c757828a80cb0b0c2a580648a3b3e8428e47299f4231a2382cf7d0e091b767578c6c8a133ea428445239f52148a358cfa90d6115ee61f857a8db31b642bd445188a215ea36dcc3f0db516a636c86dc82d705ac2d44713975216a2355c6ab14dd1c464618f008df70a8414688708b672d441e742fb8a6229cc17d41cd858a07342d946f596f210aa2b4c56917151ba657d8d21117605aa0d8c0dd03611abe16580848adb1aa4042437b92f20dea179cb8716fe15b444587210d5e0bca12bc14904ad12a61f784a88dcf2924440445b9716265c52a845a8dcb1e543cc8d68828f007400c814715091b7e26686de85730ae41a846df8a0e1b7a35dc6bb146618f203cc3350be601e455b46c797161b1c2ff4463838e233c23146df812e154465b46c997162c3c6a2457d8c9215f2363cc510b7917265c38b0f0b911b1618383548d7b0fbc5ac406391d6018a35cc16b1bf518b645387ca89bf2e0c316881b066512fe26f84bf09751ade4498b7e8d6b01446c846af8f261ba22ecc9130bb11a8e6c78b7f1d4a2de45b885dd0f623072349cddd1b1e37c434a8b8316fe1fec57b44ed85e62e1a0c4c4ed03110d9e1d8858f06cd1a3e205874a8d1304c410586228ce7314c5c1465187e634fa31dc4e70a961ee2318c11512060f3a2f2cb83038e1f3c380867e880f101c5c1452f898e14ba219cddd1b1e0a8c6f28b7f08660b1c2f2462b8b0e160a2f2c583122637746c285830bb31a6415a45d39e2608a45cf421f9dea087a2e8cb831be6130c29588088b7f013c1ad84a88b67016c32f447188e2300423745b1912e198a2c8ca1f1be5101e3eb840686032ff4180811d04522d742c1452b9b4614ac5c045878b0e2e1a2c7cddd10d20ed46c3858784d629c44ba41fb83f6180a2c0cc5d1b060a922bfc4cf0fd115ae14087c1122d15a658785d08ab72e042aac5a30f3a2abc331452b96fe363c2f48d668a3319945a887868a27233c49b414b82963bfa1f8cb830402154425588c50ab50d461f8835089e31c5c29544bd83162fa2130c18b0821017e15982010aa20fcc12184ab012e093402f85550a0e09840a485ba89570acc67142f385e20bca251c8dd154202b224cc659115a126216ccfa105b1126631586b50e2911b6201824e88c71c5c3b1442b9d721d345c2440f93b20f2e26783e4877305a4199435d8ed2193a170c6c305c10bde20781ba85b3165c2c342379dea02520fac51b051106be6868a291a95068e1f98b8c831f300c3468d21077234320bdcd21117610ca0a5c35d02f5048e7568a431d862e7c5c940f9876207cc2d140d3846e076a037cd8f054501961ff84f080972e1c0258b8500a22dfa025cb87009601940378d43171501be0328b8700962c345c18d43082631d4037846c80972e1c0258b8517e501be19b8339079a144a025c4e7081601bc5c3806500962e0c1e88065170e012c5c1899516fe0144441840b0296118c07c8499099601940258b8708c61cb43328b7f17062654028888301a62e1c5bf806512062bf424c88370096102c0a584630e5a19c416c8a19170601444418a3512f2061427981af095625940e284bd11560bbc2158b15165e26642f6899b0dc205c455e8489057e20643d7818f0ca207d404c895718ce20840d184a3127d034e23683c5079a048c2f6899b0eb607843708b330c1e01f414780d301b2319a091c40b0b6503e607c83af0eba1d6c19b8339079a17b428940f980ca0f2c24c8b8716fe118c16c804b00ca102c0a5872d14322e0c0288883146a25e40c284f3035e12f445582ef05ee2c5459789990bda266c3708171157a122415f88190f5e063c32881f50132255c09180f8879711b41e5896b1ab90f465c58b5107a1128e46f8a9689332dfc205814b08c6220c27384b909e60ebc4148d5c85df2dfc1778a9d0b15118e0328b510857102c2d942f7881616ca0a5c2090f921ef45c58b830a8a0bdc0a58518875f0b1415b887686830d042c743a78dc2266a1cccf130b022e7a188c1f91b1d0bbe5bf84f50dce0c4455e41bf8a360a2209ccf7d0b210196032813909ce06fc23383370672325a0dfc0650272102c0258187030606fc0328139030e0cdc64b41bf965209341cc83ce8273012c5c186350f7a2dfc5c38051170a2904273840b0e9604e467c8467022a20dc215897d162a20ac597899f102104e6205874b1706) (ReplayFast.packedGroup 6 0x331a10dc2c500962e0445380970436151445682df126208742944217808a107c2a2804b17020db45c38b3912f2267c5c28903146a2dfc47e82a7061a1df41f2845911ce085a309c2d50c251af60d284f88d632e2c3e48b5112ee2b3433789728d3b2c8c231459d9436167231bc6f30ad5109e35884268c271ca442d86b11f3a109e21382888b77286c2d7c80b0b3b1bcc521856b8a462c242d782888733220478583988a53025c0258b81058a2eec4b842d385560b4a28ecba30a331d545bb8b9e897b2e042818a6d1721120e3ce86ff0cc6173c28143a594c2351a1cfc0fd12150c762088ca080c3120c67d405f80be0cbc030804b1702139418e881907de0c1c19087c3073e0184025805f06421f0c183831d09ca2e04459804508161f2c5bf439f808a119c205830f097e2dfc29483a50f960f8424282c50b320d442a98d5f17e10c7602f832f09ca12f4030804b17020fbc1838b8706421f0c6128b15063a17bc022846708161464492818d0eea31dc3ff86bd073e076c4f78827117222dc506854316350e7e5c38b150f86206c1cf884b116e0cca28cc05f07ea0cbc272804b1702119c205892518ee1ffc2ce85ef170d13b65c285a71d4a3ae43678c5d0dae025422886be88c71bb4441848887a30a3c06643a781a61aca185c11512060d6215fcb8711ba2a843f1830b051e0bc40664239910207d65c285a719160254405851c81df128c686405f892a2dfc030804b170a10f45c087211b46363c11885e91a461ed45e88eb90b8e017c79a83a711963a942d38b871dea2f2436786d7047234842318c5d012a146402f88cb1d4a3ae41d3804b1b46363c1188b8116fe17a46918bd1179201842e382391a42118c62e87c7170a169c3da86cf0dae2e2c5c38b151e6a3e2421e872101de35144be8f79084a0ff40fa83d1110213b468682be8a333c2c22885190a060f4420545199f12012c5c08b7f0bd2363c03085c71b46202c5218575126e1fa435b8a011a1a3c4c15f8be084732e1402f88cb0b4e3ae4752804b1b46363c1188b8116fe17a469187b5074e2f445e486cf0dae2e2c5c38b151dea3cd4030843d0e42171c4a6823908160f4428185191e16322c49b8a431016025462e856b0d1a343430b8a290c2606d45a98637104915ae5d383a88a332e1c58a897d133e290440843d196fe2e041e8864e88c72e9c42b43d199da1ffa1d3c05f03161dd41f9843f1a4a01f42b5423996fe253458a88830d0e1bb4550817909121cbc399846280bf3e245bf806100962e1421e888317021c844538b8b0f86368c6c782310bd2348c3da8bd11d72171c4a88b510a3208e43bd8d0d0e2619c43378a0b0dd22b342058c5d1ef20b2c04283fd074e012c5c08061114e2e2c3e18b7f16a21dec3378a0b0ce22b341fe8da31b1e08c42f48d2317a2254444182390e261ed42e385191a1a1ba462e82cb010a3de47c48b85087a1c8475c818d0316097c75285a703ee1f1c5c38ef507a22c5404a8f0b159215ec461881d1e262e7c44088090d3a017c6f843a7842a3a942d381f70f8e0afc44085b7170e3bd41e88b150b522e7c7858ac91e26230c40e42bf8dd220245d3869c84bf0f7c1928864843328644818d78842b0c9452340619706011410a8b830432107c0308d06842f23f45c38b7f11061c845a88a3504be1bc41d3831480c32e0c10a854506da085c48f8060854f2e1415f82a6842b08545c18044842b2e0c438855117160acc1f98097042a247c4528b7d1706025c159818d050223142dd491f9706025c1598215123e017438d491f80962e045bf8b8307e625441e7877516f921c65c5821797062e142058871066e0ce410b82b3012e085438d824d00ed21c65c3897d162a267c0258b8111fa0c345bf887100962e045bf872111fa22b42eb895106b21c742ce87970ffe346c63b48719a2e0fcc04b81050bde2c742ce8797108103be441804b17021c845c388dd12fa2c544cf848f01de0a3414789df01990c7618e891f049914a6197852890cb1dd439b46bf9016290c49b40d38d7e034a2e9c5d30b050e661cc80ed0ae505264328d7b029232020facef517fa07d45c3458d9dea2e1c381858d14861bac53e87e883eb16a45cf887103ea17142f048118c6a2cbc40849379f12224a48fc0550d99092e5bf8d8f049524666868a48922b37cc5c1885705b9174e6f883a884bf097c5c345739e163bd45c3880b0ae6174c2ef469d9a4222ec34e491180b6175c08180f6921f3434295490b885a102c3608ce5179d24264e9831291eb257c12748c3970221a44ba850314da00642e7824f1a3621f60a986c087333bd405c88811dea2e1c40585730732140a3ffcb7f0b6a1e5c3ff887c9183300c3d1488f809e03fc079487d90fa2dfa14bc2e11b462e0414b888e91273de41fe81f4911f1ae446083a88b3313942cc487d8b6a269212fca1904bd0a4e2728307052521d650c890911a204ca438cf0b0b6e15ec0fa8a430ae63bd45d047cb97061f2c1d28553090a11e242bc2231b462e045bf8d8f0bd2300c1d441f5943607d240ec57310390d1e5c983470b1921062da85f4903b301c40e482b8826291a3dccef50f722e1a373c6e7173d207616481f59612165c0fa42d982720b6220ec41d154d1da675c8c050ed1163e2c7810912151cfe05c845114361bcc291873f0511))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc5dc845685d31b0c1178d2106221e6c5db856d1b4601cc6498c8b0f46286c22185ae846b102c4e08c3902a61e440d140d38b4e013c4538e1d00c62cb45938b2f18762dfc4b789c90ee21c84446887f1bba222c22f8d0d0d8608bc17482350bae24b43cd8bb70676234446b86cb0e02034c7bc8d0d1e6a38740288eb911963a943e381cc81a710f43af88f901a62ae4206889686773de479a88cb070908d61fe8f7912de37744e4888b1a1a1b0c1178f351c3a3c2c7c485531a420c44354879b1dea2edc03c83451d4a0cec4a188070fea37c470487e50b0608d457f8d8e8677102c44582a10e42229c218840b0e42229c3a2833b063e20a461c4431871a0a3c3a184ad063e30e4127440d946619d21c2ce1d12de37744e4888b1a1a1b0c117892d0f362edc45387710cce175c39085a71d4a208448088cf0e020e1402889450ab90e1675c87c7039a23e419d8743071907363618ddd045e14fc1bf86d707fa3c2c7c4814716c61b6c50d86f30a460a2428d87291612290c4058ef517f901e670e896f1bba222c68686c3045e348445d83110f362edc77a86a907e60ff47bc82a10e4217a47858f890aa6237c46b835b1d4a250c03c81e30346304445288971b46073464988070f460e1203ccddd0d8608bc18886a90f362edc75289431dea102c1fe8f791e163e2421685991d7202542198078870b37c411a435b941214ba1a2c40b11160a8426383df141214bc175834503a231845bd845685d3018c61d871f1542237421887a9027e047c289404f809e1c845bf41cb917634842198a9f0177012c6d1404f96a2229c5978b271876154c4378877120e0a845bf888d10fe013c00b801d00fe273c07e84ad01a2355c147890308be10341b288210b82132c27c88df106a24d41f983c30175013e4538c3b0cee34845a889071a1a22ec1888e1d1aee2eb45bf896f1bba1aa41938bb708660e8c43b888d165a2c9c43f878310de19bc3848063165e3c2c7c48553092a2e1c77a8cab1ef2102c1c282e90396114470e8d211aee0c445d68b7f064e2edc17483fd10160b2431b8b7f180e3c4c5cf804f0056368c0288a9903863ae43c288d8809f234c0a58ea5065e0d6c02784a8870b102c1fe8e1d1a4235dc1888bad16fe0c9c5db8f8903a210b461c81e50b32368c46187690901072e07f8f1f00e62a640e589ad070a32ea174c0b905d2110c75283fb0b7d12564538c3b0cee34845a889071a1a22ec1888e1d1aee2eb45bf896f1bba1aa41938bb708660e8c437866f0e12018c5978f0b0aa60ed400d8e1d1a4235dc1888bad16fe0c9c5db8f89170e3bd46558c8b1ef20ff4205842d09fa16646d18481888600ac405814b05923c4c3798c070ad5103603f89cf01fa355c481845f125d0c7e17f84fd090223d2174c44301720c7c7524007887a0c3439088a70bae2a2c3af88d116ce20840698897000e159a109ceb91d4a2bc470e849f0f362edc0fa88810f4607263468c030367343416d8d20811312942f74079873211442ce40738f3a0ba42d14071970e3bd42aa8443191616ea032c6271d49018e56e8acb15c623ac032811500c62e1448183f3079d01965bf8065170e23740398065170e237424a8ae315ba018c5c2841f15422b2c5728c3b0aa60b3450c83f3184233fc2f8813312ba0a3c0f2843d152213f45c689c105da339c61c81c900e101ce4658073092a2e1c3048063170a2b745968b271876154c4ab895908be2ae444e88770eba1dbc3e240739a9e2082038c1b300e501965c385530f8a1dbc59b849516fe2b742598553165e1f143b7875d161a37c410882131b1e08c46ee822f053a182403185ed15962b8c4758ef5081a0ff47bc8e1d170a169c75c8f0b1f122cb46a189f31a42343445d83f30ec22d940fc84330d2a05ac1ee8ea50ada347c602844311020e642bd8b9f05923c4c3798089002e01c45c0841d00ca01e2044c8bb1a4212cc20683fd1ef22e147858f89093231ec37e89c51612022427e8651187102265c0843d114e230c3094079821a204a038c4950c12018c5c28add15c630ec38488a7139226ec43f861d08be1d443a787e280c72dfc0318051170d018e27285a118762b7424a83fb060e2b2c5718ae517021c844e48709114e1dc43378d3d00c6045455f87930e8a1cf45c3881f0f6e21d2031c55315c62b742d0849518762e0462588a70e422724150870906c20dd45658ae500c601e42f981e100e22e1c4dd8a1911a22cf45fa40638aa62c9c5968add00c6168424a8c3b09ca2e044e4888d0e42229c6108d3d060e107c04483fb18ee2afc3a18403142e24bc277895706a912ce02f804b12de2e02031cadd15962b8c597855300c51266583841309862d743498be31b4502ae2a880ab10861b7a179ca7505e5123e24c8d0c89072dfc2da848e88532dfc6c782311a562e0439085e91b46387448a82e31a4210a4346445998f61cd210fcb850b4e3ae416a821f0dfa348425b8ef686c3085c02f804b17022e0c1b08b7e842f012c5c082170e422dfa21dc4e308750b7e5bf8abd080627b4372421780be085c16f42e9849e2abc24142df883e2dfc441896704121f2417442a7850e2c645fe424b8b6e2ddc355421d9b46092c5c0421b8ce2169210bc2c500962e044538217012e107c45683f31712086c0138029096212cc07a84c50a6e) (q (ReplayFast.packedGroup 6 0x3240038157064a16d439088a705b634342f4896f170e3bd42ef8088800f229c5bf87210192102c027803300f20b6c686832f1d720c942d38ea51c3a363c11885e9093e2eb429f837f0dae30ec0a18f35165a154c5c38ef5000e25bc4e4808910d20ed461c80d282af2dfc0198325170e3bd400340d38bbe1e7403985cf12b606442fa40c98816154c7048913173a2d743fa842d0b9e0bfc6b0847881770a8c3f283a91bba02ec34640718ab214fc2e38ddd045d01062c1811e80672dfc02788cb114e00cc02780d318761e9c686849710fe010420584e70962060c0c3824d07e60f3a020cb871dea0682019c04f053a102c2a9835900e2169c597804f11963a9470e835901923434361892d175a14fc1bf81cd005a01042548eb90dae00cc6c7828f18762dfc0a185e907c62e1c069840b07fa3de445d8f3500c63e240ab83f3079e09340f08d210e42175c3338a8b119e234418d893309961a9422f85e7112907365c380d304a20732038c07109ce12c40e18183030e070424d89c105ee30640878af300fa0a5432c80d480e3034c597804f11962dfc39085e91d4a3bd45c380711e6a229c70e80631e163e246d1843d03661ed44ba8bd106fe0b1c6ee85c7063e07d2163cea51c3a1ed41bf8bd107fa3de43cd8bb71286322c50d86f30a460a2428d87291612290c40580b90f46363c0e442399d4a3874453872103661ed41bf8bd10bd2013c79a8063165e3c2c0d0831f0b8607d63898bb7067506867528e1d0d86013c4968bad0a7e0dfc61d81430e4217a41fe8f791e6a229c0318b2f1e163e245968073063e1c4c5db89430676171c2618ddd1be21e8c39f41618bd20ff47bc804f1e6a38740318f89165e1e6c5db81f30b0a1f9418f8df10a0a104420e41578d862eb4163816b176e07cc2c284470176377208fcea50dae08e2069cb7f170e2374587804f114e30ec38f8aa101a603fc08f83f30bdd047e12888cb11e2128c1c6828f01aa0a844e48ccf15b2047a090c71f170e253448e800315422374587855312f61ea44788121027e2a2c38b88cf16ce11ac0ed8309081610f454884fa8243229c16d801b1876013c24b88cb05420e3414782ed01a9034e550871f11ba2c3c02788a718760fcc0698adb15b216cc465843f0bde047c1b7838d087a2a4414784e70b262a9a069c71f114e30ec3b8816101a604840fa4071914e30ec00c8b7f03421dc4038871f170e034c0b0815703e901c670e85dd16fe363c24f8231175a06844b78ddd0f362edc61d8721114e241c68689c910fe154c7bc83fd0816051c6628da30ada07243d18c3b02861c840278f35114e38740318b2f1e163e245968b871dea0ba42eb807083eb081c3c441a195b600640d08ad9158a2b6c5bf81e5009e229c61d871f023d06860e68b86823f2a844658359170e0f8c2ed868511ba25ec099838d120216d408f81db092e06843a78a8282c324740694143968e22344e440078b4e013c1978eb91d4a387456d81cd094634343618ac515b2045403c80071bba08bc29f837f0dae23744008b9d0bbe1c842f48f35114e24b4044c6c31bba08bc1978eb906723a9470e8063165e3c2c7c4879b176e07d444085830fca37c4403805d02861c6c5298d8f029e084c0558da2800f1c7c30488a7165a2c9c0258463000e1caa03cc04f064a169c752832f1d72045479a8e1d00c62cbc7858f891a4222ec6bb8b871dea01e456d81cd11ba128c4008d0d0bbe0e14188804b175a3774354879b0dae2edc0fa8881086501e60278325165e2e1c30483f3022a3cd44538063187602244e4877106e221fc0b0845f1042237403c4385809e0cbc75c81150bd22cbc46585a71d4a3bd45c388bb1a423cd44538e1d00c63c2c7c48b2d1876368c111843d0f6a1ebc281837f0dae08d46868c93070a368c3748d8e870b1c4c5db81f50fae220211acb870c121c842dc87a7120e28a41b2867b0cf22b6c562882516aa18fc0d685e2839b07342f48b7e839b102c7bc80d30b4e013c79a88a71c3a018c597855316fe1c8411a831f0096014427e874b1bba3ae461c8d8f1d4a08c424f8bad0f362edc3e381cd1a1a0b6c0d1434593ce27a437c431f8e42229c6d181c91b1d08d611a8d8e83670b840d98222846b102c0278f351c3a018c5978f0b0aa608c424f8bad0e2614fc5db82cb046a368c0a384fd0e962d8c5ae8ef5067508d6118849f175a1c4c70e8bb708160ff47bc85a7009e018c5978f0b1f12154c18f8051028e13f43a58eb903a23a943e38234863f08c424f8bad0e2614fc70e8bb705961c845a3804f1e6a229c0318b2f1e162cb421e88c3063e2e7477a88cb06770ff47bc8f891d4a250c6458a1b0de6148c144851b0e522c24521880b012a02e402285d2863f2edc20583fd1ef23cd47c485530b9e1e5c32f8153100e22fc6f886af0752232c0f942358462348c3da837f0dae3cd443486db14361bcc29182890a361ca45848a4310163bd45fe41f39d4a3ae47858ef5012a114450d86f30a460a2428d87291612290c405862b0731034e5bf8089965a034c5128b27144e013c45380631876154c4e4872110fe2ae4201845f155e2a743238089161e17f452e4089955e07cc38e840b053a121418f82350ebe193419d8aaf0c9a054c19e83f301110cee02d85d702a6257c19e83f3182a138c608838f03a2) (ReplayFast.packedGroup 6 0x14c42058d030b3212ec0c68775086a10dc0ab89171076263a064c0070816032412f8214819302745bf8b810e422cbc0318c3b170e01245278b2d114e10f46528b0b11863c2c77a800700be37746c78231045e34ac3cd853f0bd2368c50f8d0d0d1a16142c082cb010a322c1fe8f791d723e2475280950b4e22ec6a1881d1a421b9c789404996fe02745c085e91b46363c77a8b87000e017c6ee8063165e3c2c7c48b2d084a05844538d03042a3ae475285a70192286421e87211176350c50f86090092240c5638b810e3e299c5318a5d14d21ecc37f879311361fcc31040499a423434461804d149202544408ba1009103265978f35000e017c6ee8d8f046208bc5bf809d1a561e6c29f842502c2085475286cf0b4e340c75c828d1702229c2f48da31dea2e1c0318f0b1f122cb445d85fb1be21f9406484a31a1a1a342c0843d0e42182406988c31a42292408f40c9800e10940b082151a06017c04e8b81114e2b1c56f8ddd1b1e08c41178b7f1a561e6c29f8ef5170e018c5978f0b165a2c9c21e87210c12230c2768e0901921fd400180790aca289446b8b6e82c3058421f80070eea063448b883b00fa32ca0b0c00704be001c3ba818d158e2b7c04e8b7f170e2864481843d0266237c0ab8917107601f46594157866e26e2099cb5f1041048638388b081a72e042eb88b314aa1c7c5638adf15b22cb45938c3b087a1c845458609129a27e43af887b0e2e2ae42b3862f146615bc1d3409d800e027419c8337189102fe15c84e7030a017c47f828d053a102c0c08c8f00fa0dbc122861f07d202643f78899067a09ec220409d800e139c0c2846681272cb4593843d00f22894099408986720cdc41d871b049a01f44da407997021824390846c809f00fc0e8404d9bba35dc11782230f36368c5c08b7f1b1e17a460182c2809335dc117853f1ef20ff440e8c8b0d5e1e6c0fc8d8e80833ae408f4007800e2dfa01fc339030e0122016cb510599001e0038b810c760fcc2738c3b0aa600b401983cf0b660f6416683e107ba068c233840b19ce04346b1403389ce0dbc1b5850508cd00b65c3800700c62cbc2a9802d1a863cd45c0804b1bba002c70e83251d4a0dfc2d38337067204545c380511d723bd45788f0b1f1200cc79a8b81009637740058e1d064a3a941bf83390c760fcc5788f0b0bf203fc02683791be200fc2fc8b81170e014475c804b1bba002c70e8ea506fe1b5c2738af11f12108c0a6818308ee12e46c7849f0f361f945db83fd08723de40f9403f8e3609340498c1507d203ec15783e1170e014475c8ef509ce012c6ee8e1d1f12102c60c8d8f067a127c0de879b0fca0f545db87a107620102019c40b028e13f464b8c3916c62d746f88d8f03c62a945db811f0b061f9415181af093d00b60038b810b4e387419b8339165e18ec1f984e700c6154c0d180331702068c19c8b8700a23bd4785802d1702012c6ee8da515e234846c0879b176e002c1928ea506fe0cdc19c8eb907e6139c7c485f901fe013450e8bf70e36294c282814d007e11bc1c38d8f1e3e300c3d1811f1e6a0f1433288ee805b00b438d824d17560bfc0e88146806700cc07f804d153228745fb82af11921c6c529850516a2053423b81d508de02fc1c7847f183d00ce5c08339005a1c6c1268bab05fe07440a3402d9702139c211814d03060272003cb2f1e16013c019832f1d720c947528e1d00f2363c5bf85e918762cb44538115000e000c0168b7f0e421e9c2d5867b0cba308c33e8235120e1014044402d9a1a072c44085a70462127c5d6853f06fe1b5c77a8d21117605ac5db80950f8e1b645cf8c43005a0f041f08b8707e6006479a80631f12154c1c2811f0b1a012c273896919122a641578df106cd00b6027803316fe1c8419c88a71876305412681e1005a1e9c2d5867b0cba0224483402d809e00cc5978079182a3bd4003801b00320bb41f98d21064a3a9470e8d8f04622dfc2f4849f175a14fc1bf88bb0b4e0cbc75c8f3500c63c2c7c48d0d11de072c0b5802d176e03dc1c08f1f023d02265628b5280f32dfc39088a705b634340278033064a001c001832f1d72169c7528e1d1b1e08c42f4849f175a14fc1bf86d7066e2e1c77a80791ef2034c147808908160ff477a8b87009e00cc1978eb9064a169c7528e1d1b1e08c45bf85e9093e2eb429f837f0dae30ec0a183370672045479a8063165e3e24441887f1bba117c3cd87e3176e1d140f9812119321f92090cc3b02861c842f4804f1e6a229c0318b2f1e163e2459685531b46093c0398153117e084a044c089182a0dbc0b08ddd00962354281823881a7001c00d80191c3a2dfc2f48033065e3ae419285a71d4a363c118849f175a14fc1bf86d70e42229c16d807905da0cdc47780890542220c06a8ddd00fa0582044cb7f1876050c5968c0b0d36022422f84cf0359022661d8b7f13922b645978e1d0bd200cc1978eb9064a169c7528d8f0462127c5d6853f06fe1b5c03c8c0b0d4e199c1e083e3170e25340038337022a154c410883511a22eac3df8ddd02c101e65c38b7f0e42229c16d8c3b00660c940038019028604545968b271542048438e8a25080601e414780ff11dd01e65bf87e30a7a21fc22f4007809e00cc1928b7f00f20cbc75c85a71d4a38746c782310bd2127c5d6853f06fe1b5c3908f35114e))) (q (q (ReplayFast.packedGroup 6 0x17b44cd42b9883e0db45698527161a309c5c1876f0a6a2e0421e88a703ea056c0ac817112410ac60ad81f4848b2fcc5c340cf8cca0f7c4e780c7819e0d7c12240c5818e031468942af970a1394362402f858a22b401742578aa2095a154c2090fa62aaa13bc7d3000e33aa131c341171508de2988cde823f37742c7411b80fa1f0208ccb850b4e3ae47528f0b0f8e08dc2bd410b904a2dfa05fc251017e062c04440bf930a0ce419b883b051a0a0c162811b15de2b7c05f898506720cdc41d828d05060b141b888b1170a26344c5876b02160c745c18119123a175415b808908a6054c0ad865f14bd02fe5c082a9017d046e4c28339066e20ec1468283058a0dc44588b851276313408d831d1706001c3e9811f10da046448e85a516fd04660f087010231046e4c28339066e20ec1468283058a2e0415482b117061f4c05f4119890e1c6a085c11b02160dc44c288b1170a144408c811516fe20941f18bc684bf097c5c085e916fd07b61a281ed13da1e9212fc25f056e0a34141820d0301097e0c28d05170105760ae83b883df004c04441ed868a1d320f5c35912c62dca048c091078e0812046cdb91b6e07ac0f785dd0bf207b41768b8d07fe0232057c0b5154d023603f8b8d076e02341f680af04ee2e52122c4c7013508fe3e980070b7908ee14682b7050508e62f48b80846b2a8403641099bba0422110c6e5170e236c2b78474842b02e45fe82291011084e3f18817125507fe3e681fe82132e7c084851c841f088438e838c83eb20940858b811586076c26586a506b907561b6820f0826150c42a41cd8b0a01220dec4e90961010e5a68ab11662010a02bc0b700ad047e5c580070c01004e009800f14a6062c08f8d03170906b65c58b0f123a292a08fc11f170e2e2c105818b16fa2e0c3e98007161e07845bf894d123a181438b81fd02a6114a08fcb871716078408f82510f12247408a820716fd047e5c58b87035a2e040c58013001e294c02f8b7d1706001c0d78d03170a3cd469087d304160a3414182c511763e245878ac90d8e2d1c4358851119606f478581cd02a6195c127817f14da047a0e6c20b0316114a08fcddd1aee08bc111879b0a7e3a943678b850b4e3ae46d18b81170e237477a8b7f1b1e013455085e9015a246408f41bd97062e1c46e8b0f0316082c0f0828d037a054c37f862316fe2a8451c84f507a106f65c28b83000e26fc18986571212233c20741af97161f4c003898516a21b1a0d6c00f002a31220c8c2a1032106860fc8b811b4617a4460419193922dfa0b0c04916fd04a6197841b0816009c45f400782c2154c5978007170a0c1c09483ef09ca0cbc088853314a62adc23c87ab004e12c20c3c531162a08fa0b0c553165e001c5c2830702521394662832f0a66294a094c36f1755009e03a802704990486117879b154a32fc691404f8816051c27e804e81a70aec1a840c984d61a645ce830d0b6a1e5c5ec409f84d61a64412409d9e161cd47898347148615d43ef8093986e32f2031caaf15361242024cddd18ba17642c04007800e017c6ee8063165e3c2c7c48c3b170e3bd45bf8d8f046208bc29f809d1702368c69585e90f36032479a88cb1d4a169c3678049158a2c3c0698eb90dae229c0d68c8b1126290c4058095009a348414f8d0d0d1a0b0a024c04900c630ec0d7800700be37746c78231045e2dfc04e8d2b0f3614fc59780c91196102c090829d1e6a2e0477a8b87051a018c7858f8915b60584453818717f2024c26e84e3013e024c27184dd165e061c1b5836f000e017c04e8b8102c2229c56d80c90816048414e88cb1e6a37746c78231045e2dfc695879b0a7e3bd45c380631e162cb4593811506720c7438d883b1be204a45b4843d0fca25d40a9807903e228943d081910265027e4b18319096a17bc3d081bd0f423ae46ee8d8f046208bc5bf8d2b0f3614fc75286cf0b4e2e042f48da30946237422584451a1a0e34478868d051e08ec06a85850b02098c04f8df1076214ac0d041bd835a13b43f285fb1be106be2b880070192102c090809d17022dfc5c388a7035a001c02f8ddd1b1e08c41178b7f013a34ac3cd853f165e03244658ea50d9e169c75c86d71e163bd46458f35170217a46d18b8700c63e2445d81af009a025408f880b1492290c68684a3126d06be690894d04a2356404441ad97022cb421e87210c12230a0d0c809023d064646e84ec81272cbc0c3836b06de001c02f809d170205844538adb0192102c09088cb1e6a37746c78231045e2dfc695879b0a7e3bd45c380631e16119c25c811506720c7438d84cb106e20ec6f8812916d210f40c887e512ea054c276809311ae15920c3c00700be02745c08161114e2b6c59780c9081604844658f351bba363c118822f16fe34ac3cd853f1dea2e1c0318f0b0342001c59780c907d2017c04e8b81114e102c0908eb9053a37746c78231045e2dfc695879b0a7e232c75286cf0b4e3cd477a8b8700c63c2c7c48b2d09d2137427187a1030e0c746f8843d0e4218243f284bd18ba047c27688090946243a0d0c4670972045418e84cb106e37c421e87e50a0606442768e090aca1fd446b80928323237421c882d0125061e1f983ce82c30584003818b0111058600380c90eea0fcc1e740c980922e1c00380631876032465280d389ca0cbc02f828d0aa6) (ReplayFast.packedGroup 6 0x20840248a0b012e0fcc2988553170e058c24587d5139603b40f284f712923452045c8390776250203fc0970bd6325a03dcb7f0bd23a946c78b851d72169c4ad85790bbe0b540df407780b6015432284e908cd01d604b83f30756102c617847d0876031448d40258aa600940dd841500ae01d428380a5016611ca02cc03714062dfc3378a1115420da45c38cab083e0db41de403d8cca0f7c01e80ff11dd015e1018c8c806f2e1c1ef866d009230845c580071706199408586710cde15342058a0b14222dfc02c84c7053a01dc150828d052a027c508804918422e2c0038b830cde19c4505805900ee0a3415084c700ae0f7c332810b0816154c5bf82eb05ce01fc508804918422e2c0038b830cde19c4505805905ce0bac03b83df0cca042c20584c70b12015c2a982271556075c17681d1029e00dc03d407f86be026c176808b006e133412a807f0a15027e22a852f0fde022c1f58d1d14c201fe5c082c50e42259a03bc29d00ae0f7c0248c211716001c5c186650216102c2a989cf0a8e033c1ad8103020214b417586d500c2074202bc3df1842199408586710cde102c5058a11140601fc5d98b8700b2033c11b852e80932e1c0248a0b1422363c1188b7f00ae2e046d18d2b0bd22f443da80771ef2027c2de85ff163614c46ee827f0f360534508809f141616f429885ff00ee015c5c0804901b204220a6cb831be6130c3f28c5d05960e8c336866502123484686828d11763e243458e1d0dba0ff46908da311760a2c3458253170a1cec21585a90e6a0d1c16486f30a460a2428d872916123bd4166410b81fe1d4a084c425019d03661468190813f308402440778092282c5088c210d8d015e02483251416284402b8049064a282c5088bd50f6e131c66085fe80af20ac26384190bfd01265c380770092139c3328a0316fe01445c2805703060534476846706360f1414788ef01fe03f454240579d4a363c118804900963774117853f0572282c50885ff0d8e015c70e837f0cca19b46218d0d02f6348445d876302c2250c5bf8051170a169c21987391d7222042db85a91406283c03b81951042256c04f84e707fa3e247bc80d91d4a363c118804900963774117853f0572282c50885ff0d8e015c70e837f0cca19b46218d0d02f6348445d876302c2250c5bf8051170a169c21987391d7222042db85a91406283c03b800109ce0ff47c4829d1ef210942828033040a042463d8735068e0b2437985230512146c3948b091dea0b3206cc467079a1c6c1028df10d2a2c1c63d8735068e0b2437985230512146c3948b091dea0b32019c3cd006501de75282b9141628442ff86c70092015c3328d0d0cda22ec6908e1d0096363c62184331bba05ec3b181610e7208c4117853f06fe250c27383fd1f120a747bc8425141e280c5bf8077170e3bd402880b9170a3ae42d38881173e16a41a382c90de6148c144851b0e522c241668c2d021203641e6803282132e14690804b1bba363c5bf8df10d261a546d28b07038607140e08e071c12027c13880031626165206cc2050842141203ec2cd0ad501de5058a11057217fc5c5804900ae19bc33881c702da05c40f08b7f0eb6139c33284250b7a283c5018a0715ae23b42338b85079a0f1438d807d040a2e0c084828f0ac223bc6308a6b032203f44b383af157a10b44558b87020a08145828b0b18aa20844a7863d05f613ac112816f01b201da084c92f0c1e30cc4ad883f170e056c32b817f0215015e0c2823b041a0602024c2b900ae3ae45c285a71d4a2dfc6c782311a56368c3da8bd11422283c50586c7170204246ee879b0d9e1b5c13f88811dea2e2c5c3818f0bd2161402480950f8e16a47bc8b9f068e0b2433686651f120ff437985230512146c3948b0905ea284450586710bfe2e2c337866d0b7a2e1c5858b051702283c5018a0716fe217442783f30012057c5c08721160a06544d488d7038e05c41278079112e255c31e815b020a090a0afc8210356255c1a6864b080601e40b9830d02be1d642af42f5805631ec16642e99a4237745c285a71d723a9468684c918f61c0c60389c50b0e15e2166c70319b509fe5bf8b810bd2368c6c7866d0cca348468688bb1491042658d8b8681a722040844057859a2e045088a0b057217fc21285bd0a6219b41fa8d0304fe223c681828104fe0cbc27284bb00be0fd414e84bf051a015c03380d3060e0cf4187815305ea2fc2166c8bb0572284450586c70bfe2e2c1fe8d8f0cda34845bf8b810bd2368c70e86651a1a2a7c1188d2b17a20c9c5db802b0dba3a9446986ab1f120fd43da837f12863de42de8a0f1406281c5c38ef5162a182458285a90eaa37741a382c90de6148c144851b0e522c241668d8f0cda34845bf8b810bd2368c70e86651a1a2a7c1188d2b17a20c9c5db802b0dba3a9446986ab0eaa0d1c3908045170637c421e88a7139221fc00488c3069a301c4108703032a235c167899b0d32027c0b888970b6a28b45ec42cd865e2dfc75d82cd1d4a1c0c5b88045045237c435142cd980e3c7c79089f5129e1f541578bcc85730ae45c2832f083e340c402836d06ea1a0c625834f060e10d403a80550a910b0e58784f085732e1c338866f1416283c5088a0316fe0db41ba8321083e150c15c8b030a6235241de876f170614d45c0843d114e07d40ad87011a7a)) (q (ReplayFast.packedGroup 6 0xdbc1b58aa3170e141420c84c70e5a00d2019cdf116fe00241908b5111922a6445d8017006600ec19283df0ec100ee01a8b8680730c845a88a3d064200246578b86806f02bc65c40359c3a012c6ee8d8f1a4207e43f28b7f0fa61dc44538da518061f3c118822f0f362edc75287391206169c78586a9074622744558f79000e261402886f1143218242de8eb9023228bc5828881172e27ec1a685b706ca2a74510894f0b6a34342648f211dea0e645ce82cf0af21ab416882c90e060b3416a82d8806700241908b510e5a2e1a00bc32100122d4400b872d170d005e5bf832103aa012c3e9802d184200245a88771058a0fcc45285a7048a3ae47528e1d1bba363c118822f1a4207e43cd8bb70f8e37c43f288a71b4a300c3e788810b6e15b454c84a10bda0dd445d841312060db414e8f79000e3c2c08c85430f8a1dbc10887610bce005c5118b871dea0e6441b88250a0626145cf82c9173a180c7898d29180e34342cb8693185a1bf416a81390e52109c7ce870505a2337417c808c80572dfc4458c6e802f068c1f981e5002e02d417682e5154d005e50e8099108e0b1454c8cb905ca0742004c321004a00243e98b82801319b45868025171619c41bb8009170200040e786ef00660812004cb870cca00d407f8037141e00d40478a07005619c40128b8b06ee2e1447383e501fe006c00c8017000221844228853141628445018b7f07be0f141e183bf040a351c22e88d10c1211ac4ab84150dde016c5708ad10012122c09982df02e60f9a01bc8ef07e600ea01ac0351ef222ec69086651a1a00944318e1d009210cc6c7823103f22eb40b58bb7098637745c587d31be635fc58386dd0a7e0b2c1d1802b006e0f7c7528b871dea234c35587550b8a0c5c5c982c907fa016201bc02517161f4c10480370aa22aaa01bc03716fe283c5058025041219c4332884510c200ac5c58377170e280c0e882ed03c620e447789e500722e1c47188cd11222b442454039912e1d940c388d1178100de5c58025006e2b4433883770056282c05b8b8511ce11ac5c34037803e00ac012829d171619c41bb8a0f140e02dc205854d085a2e1447382ff08fa2f3c3bb805b006e14b44a983f308b900de01281450ce20bfc5c587db140600dc0418920806f00ac338802517160ddc05b8b8511ce007c216854d0816012414e8209141e281c23e8bcf0eee016c01b853b076609a201bc24112a60fac22e4035804a00ac3388b8b06ee282c5018b8b170e097458789cb08b500ae338802500ea3bd41f98f0b1b1e08c469081f9175a22ec3328d0d02d614fc01288631c3a2edc1658c430ce228445bf85e905ae00dc1d18003095e338c0478039006a368c15682c11d72110c0158ba308a2052c2b98f131f120c841fc87d30f921f6c1bb8df31bba17b4261829d007a1bd41d88ea505d2087c3fe4037804a012401288631c3a363c69081f916fe08c45d68327176e199462182d70a7e0b2c1d18d0d0ce23bd45c385e907e63c2c45d8a0b141e280c6ee84c3161a2e2c3e983771be6129c00086dd00fe0a9c6d18451006e0f7c1e18ea511a20b3c3aa88210e061bf41a389c50aea2e2c1fe8833118e01ec1848d10806f0fcc3388025161a2e2c1bb829d00ba199404b8a0b140600dc00f854d0aa210b417f84f7018a0e8412e83b3075a02c444c8934806f2e2c1bb8001041200dc2988077170e20e41dd88d1091501de0e88551055101d65c0890d192e2c34000805786ee2e2a024c3610c3100de283826500ae074417681bb1822008c477402580922e0c3328025161a0a7477a8b87006e3a946c782310f0e34341518cf30d9e130c6f985f9017631744a1866f142219b433880ff095e338c255808f19560fcc5c08da3055a0b0470e8eb9012a0b747bc803b005622043e388ef0eaa16a41ee834703a60b2402c40498092001c19040258cde363c11886651a1a0a8c5d6853f00ba130c01b8ea5009228445bf8b871dea2c340128b8b07920dac0038df319e619b433886cf1a42310c03f8cab11762cfc5c08da3052e3de416b802b18ba0e8c39c80b911a61d542d48347059232ac7bc83fd00b10096012819708161d0401b8ea51b1e08c43328d0d05462eb429f8049161a2e2c0038cf30d9e37cc77a8b870cde130c5088b7f0cda19c46908cab11760fcc7bc86b900fe31745c08da3128617a40db873901723e2402283fd170a3ae42d38881173e16a41a382c90de6148c144851b0e522c241668c7b0056017c68440599d4a3e2402286f3185a01f2012c66d0092154c01280a30142065c6ba83e100e9009601b8a0f14062dfc46f88210092282c508809b004a012c02f821717022e2c38588fd03ee06a444f8b870812196c0d2819f0c2a08aa012c0371d4a363c11886651a1a0a8c5d6853f1bba1e6c3678a0f14062dfc46f882100ba130c02480591ef22c345c580071be61f9462e8943170e3bd401283c3079219b469088bb167e35fc70e8809160e1ce405c88d30eaa16a41a382c900fe2e046d1807704ce304407e805714ee23ba03bcb7f0bd2128445d8d211716001c6f98ddd09863a946c782cf0e060b34022807a804b2c3414e805d032e01242a98a0f140e19b41f980970ec2009404f8075061201dc60d8030813f154c0dd84cd082a04c402b814116d225b41238198813700dc5078a0316fe) (ReplayFast.packedGroup 6 0x2e045c38b7f00be23f40c2817104862f4c31f80e31e16032c70e8da31b1e08c469587b50bd22f4403d8713176e08b430c88830e423bd412a80dd11a204cc3868a251e6a0b7c3768267119609942e388a711860cea12ac0cb170a233c5c3818517a618fc5bf824300be05c40258b810bd223f46c788bb1c3a368c0ff81c71a4206c42ea80db0b5a2a7c13382f109a6335a120c88114362e7c2f082c082c3017c5bf888300962e042f48d8f117638746d18265153e302c34d8d20824718fc5bf888300962e0439088fd170e0c543f682df144a2d52071c2f109a6173c4ad884081972e1c0c28bd30c7e2dfc12181710c32220c0258b810e4222ec07180cb01ca058412088bb030a05847bc8b85170e017c5e9863f16fe090c0258da31b1e08c469587b51c3a2e042f48bd100f61c4c5db86af02e2220c39088fd1dea169c75c8a1914523cd468682cf0886099c2e284f5062e249c09142418a1e0904453889f04ca0bbc13384e104a909067bc8185170a2e1c02f8b7f0486012c6d18d8f046234ac3da8e1d170217a45e8807b0e262edc35781710c32220c39088fd11763bd42d38eb912ce090479a86670cba34846868a9f0886099c2e284f5062e248c091ca1b1d4a048c16042679dea017c70e804b16fe363c1188d2b170217a46d18bd1030a01ec3898bb708863ae46028f351ef21ed43578b850b4e3c2c465857b1d4a286c1cc8a430581090e0258b81013622bc1214161970e2f4c31f805f1c3a012c6d18b7f1b1e08c469587b5170217a45e8807b0e262edc11688830e4223f477a8b850b4e1adc24182670dda0584686850305e23cd449482cf1e163e2402042cd94860b32168c61900962e045c180070c590b3e0258da30d1a017c70e82e318b22a7a166c6eb05810b1e50d8a4305810b0e263832509750b067bc8f8907fa09a203dcb7f1b1e1c8403d42b9970637cc17e42ad8d1a221460141e59b1e2dfc151868d03c90aa645385e4852f160c4048e1d04be2e9214acb7f1b1e08c46958b810bd2368c34685850ba10a2669088bb053109de150828d1a1d09b675c8ea502320e6407fca1b01fd09a6379826881ff1bcc07f42698f76005a0f2c7e50f9d03fe3e88016818b28dc52081e4818703fc1cf40c181860304062426786c2017c358426580be012c21441d586c218646224017802e075429140879432021a12ec6a318f501ce0398b8083af001c0eb40599396016212ac05f04d907ee4cd81fa808722ac0214251851a22f2123c37b085e2e2a112c05f044909165c182771715082e14682d282af0dac0ab412b841604aa121c05f0e162e2a120c05f0efd08fe28c814a847714740a5423786062e2a038c0710f0d07366ee81cc84571e6c3548d6a844f22a40cc875b02d506866c781a0844b220c6394017802e0a22110c401140a0f4a10fcb810096377457840178a36005c27f407b80f62e2a10bcb8b0f2e0f8c58782210b9500ee01d8b8a807300e45c54037806e2e2a021c043171508461548b8a817f02fc5c5420d847e2e2a01ac035171508161618b8a800f001c5c5414382862e2a0e4c1c9171506ce0d98b8a80f301e45c541f7858e2e2a0f2c8111715075e3c78b8a83ab005c28441d38b922e2a0e1c673171506fe2038b8a836f113c5c541b58ac62e2a0d4c6871715069624f8b8a8347287c5c5419f96a62e2a0ccc1b51715065e28a8b8a832b350c5c541918fc22e2a0c3c50d171505e60bc8b8a830b005c190418196da2e2a0bfcca7171505ee3348b8a82ef32bc5c541738f122e2a0b8c609171505be53f8b8a82db30945c5416b85b62e2a0b0c7a91715057e4bd8b8a829f1c7c5c5414d916a2e2a0a2c9bf1715050648e8b8a827323ec5c5413392422e2a084c747171503f63428b8a81db136c5c540cf86e62e2a063cb05171502ee4c68b8a816709445c540b196162e2a057c7dd171502964c58b8a814726145c540a194ae2e2a04fcb471715026e5a68b8a811b30f45c5408996962e2a03fcb45171501f65bf8b810bd2363c1188d2b1b4638740d087a31a42123c346407b86c6072203bc32507be0ca412683d680eb2e0c454862f0ca5009612f8e1c802f005c5bf802500a22e1a00bc36d004a01d45868b83170a0fcc00b80250096149c2098375161a2e0c3e98007079e34941f0876f030604c45b4852110aa14040a9854107aa2e0c4a98c1f04e2195432b80991152287203ac025161a2e0c5c2801717d900f6550803c804b149c0128b5106da309c3b783f3079d00962938075161a2e0c3e98b8103aa229c012407586da309c3b783f3079d00960128d7280b3273442382f080932e045c186ff02ed00f62da838c80772e0438f83df07c61ea40fa813f119d00e624f8da3170238740d087a31a4222b40e440379b1e07e46ee8da3180616145c08b7f10120a6410e85911a1900d63e988a710dd00ce50480c6805b1c3c00bc32116fe00cc00b81d50fa600b200bc017035e2e1a019c321002e2dfc0048b511192068c5c38d5d035d005e1908b7f002e23fc02e87d3005a243421086ee802f00e4190800700122dfc5a888c903462a6400b828d1512082c1068089170e2614286890300660c845a880090de22dfc0d188c9049a014c368839319cd00ce39b803705ca051c0e8401796fe00241908b5111922a643e988bb002e37c40038033079a)))) (q (q (ReplayFast.packedGroup 6 0x2e0a047cd2118062e9458388bb0516023c11f8f12811f3e2445d8d21180e15d400b82d50dfa10ac0478148840308241008770807f00fc64b416f805a0d2a012cd8f004a10ca00fc16f1a19006e00f801b05d614ba153c54b0dba0a9c11b43038b6e098a17ecddd09ae08ea0d8c185036106a60c281a882cf06140b34161830a058210bc185042d05ce0c281728487061412140db830a036a01cc185007100de0c2803685a3061416842fb830a1f7a01dc185007501ee0c2807a844f06141134043830a010a108c185042102fe0c280be835f06140d7420d830a0832009c185002500d60c28034848b061412241ad830a06b2102c1850409001e0c28006828706140a141c9830a07220c7c185031e2e2a04ec185013901e60c280788083061402041f3830a07ca0fbc18503ed0be60c2890917150bd60c2858c818b061406242f3830a2072177c1850fd1075e0c281d685d306142d98b8a85cf061422d42e5830a1b1a0e9c18503a50b8e0c286c8838706140e141bf830a06fa16fc1850ad106de0c281b6836b06140da41a5830a06920d1c185034506660c28198832f06140cb4195830a06520c8c1850321061e0c2818685bb06146744181830a06020bfc18502fd05ee0c2817a82ef06140bb4171830a05c2034c18500d10b6e0c28a5882df06140b7416d830a05b20b5c18502d5057e0c2815e829f06140a742d9830a2b220a2c185028905060c281408273061409c4109830a042216bc185199503f60c280fc85a706142ab40ed830a03b202bc18500ad033e0c280ce818f061406342cf830a2f4a05dc185017502ce0c280b28163061405842c7830a0c8a057c185015d0ab60c28a36814b061405240a3830a028a050c18501410aa60c28a4c853306143024293830a17fa04fc185013d026e0c2809a811b06140464089830a022203fc18500fd099e0c284e084cb06142de42638b522e1a015cb7f15421c84179802a84bb0a8c35a82e0802f2f1437b87d9002d095678f85df06fa13941aa424784461ad40fc4241887a140c4618ab10c9d08e61498b84846f0d1c5c342299be21a4c11440d39bba1f943e780d284533a946ee8b71045209720f2cd8f05462dfc34681e5045b012c2e38b810b0617a41d441e59bba0792110cddd1afe10cc440880d047503c67bc825314363a9407882c083ff200c123808717061ef43ff84df16e9072e6ee8df10fca363c5c188a71c3a1f3c0f282ad0f4e34320d0c1a116fd06ce6f88b831b462e044748aa510b2348a0d8c4e1119506a65c087211b020cc40d9419f87d2040c1cb8a1c833b3c2c0cd88811e262fec08f8a0111ee2dc20cdcddd0f46034a0bcc2a118162dfa0b3cb83000e0c8c3b380c480cb0b2c4a180650d5d00e611c803882c32e0c45481c2829b3c2c5b1880a826702e418b412388a22b5418b411385522e0a012c0250531024e7858b8518f61cd4789809281ff0c2455640e79e163ae4221839908a203fa06dc05f1c3a0dfc11b8ea481972e1c02f8e1d0096368c5c08b8511762dfc6c785e9030a032c51b8371014a02ec051817907e618c406d86e11a0207fc6868d21153e099a06dcb87030a032c0518a3706e230545c283f30c621c745bf817902fe2f4c30c888300962e0439088fd062a2094244826504cd032e5bf804b17021c8406d80e70196002402f8361199a2e2a065cb8716fe032c30a804b1702220c39080db0dc22af444b88d7030a090c0b88bd311fa048c2698113022a0fcc57c411380962e0447e8b8716fe220c39080db0dc20c540658615157a225c3ca8799030a07845c2830d048605c45e9861908c223945158a2507ca044c131822106720932091cf3500962e0402f88fd170e2dfc441872101b61b8418a8503030a3e2470e8da31b1e08c469587b50bd22f4403d8713176e08b430c8ef5170a169c7858123119601040d4826481b7012c5c0805f170a2e1c06586171a1a368c5bf8d8f046234ac3da8e1d0bd22f440c2807b0e262edc35788bb1dea169c75c81330362175406d894d1ef23cd46908a9f0886099c2e2831714360b045218b93173e232c46c4133970e032c3068b85119e012c5c0805f11fa185418686171a1a368c5bf8d8f046234ac3da8e1d0bd22f440c2807b0e262edc357817111061c8477a85a71d72071c46881330fd6032a099cabd062a1e643ca88970a0623840a683e51ef210040998b8703aa1af420441339e6a048c6a986411d4a025418b81cb0481048e79a805f1c3a012c6d18b7f1b1e08c469587b5170217a45e8818500f61c4c5db822d0c323bd478588cb04ce0cec2e3826481972dfc0c28243170e05c45e9861900962e045c280cb02461b840998d0d0b56067a099c0cb170a2dfc02f81850c322e1c5e981710486048c37088cf0dda3de431f804b1b46363c1188d2b0f6a38745c085e917a201ec3898bb70d5e220c3908ef50b4e3ae412a81610266017c0c2861902c2012c5c08b851ef2368c5bf8d8f046234ac3da8e1d0bd22f4403d8713176e1abc3908ef5170e169c75c8a191e6a059c3ff89271d4a02543e38267110217145cf85a917260b1a0b3c04b1702017c47e8b8502ce0c345bf85e91b1e22ec5c38e1d1b460bc40ed826703362a7c1f2869f1a4104ce221850f033a04cc37285d501b616b429e8f3504ce248c2e28ea5062e090212acb850096) (q (ReplayFast.packedGroup 6 0x2e1c0288b85029e0b1c01a8277000e253446e81ad02821234033406f8d660fcc5198b8711ba0aa4109828f0b6a1d3c0668063034e192a033c3f3020a2854109403797060024163800702c21d9c69888cb02ca2a8446e87d5006d01966d2800911962e1c0138b83058e01445c2894d1f12012c6ee8e1d005e3434361822f00de15b477a88e9176e025409185a71d4a00d409c8eb9000e002479a8df11b1e07943468881173e08dc17a8a4318f615d4177811f1e1606440b08635055a0b7c0a986030e6212340458166806f059c2da83f3042500d615482c7000e19ac3338205035a0b5c43384690dc6139c0a9894b106100ce0c18076804f3bd45c38df1005e343436180711706002479a8e1d004e1c9403280271dea2e1c6f8802f1a1a1b0c0388b8300123cd470e803311963a942d3837f006a3ae406586d71bba08bc01b8da500de23a45db809502460b3411b81e517c101965c2832f00a20fbc451825d1702368c5d688e9037e1c045db82cb1e16145c69a8255191603c40f24037970622a416380070e021a842cf40358012232c3928b8311520b1c003832f00a20fbc5c0843d162e021c380894508160ac2019c0270e4a3bd45c3802f1a1a2e0c45480091e6a04e4112809f1bba019c01980511702368c12085e9037e3e241298f0b03ed00ce5c1802f1a1a009c39280670d8608946ee822f1c3a15b40138e1d005e34343618b830e4a08946ee822f11d22edc6f887e51d723de477a8b871152002479a8f8908160ff4019874b1b1e3a9404a81f3024606fc1668da5046e07940e4888105f900ce1fe840b1f123de40048f351c3a2e0c5c08b17037e13a416181f2804f009c4a6802f1a1a1b0c5c180270e4e19ac1128ddd045e2e1c70e8b851d760974115808e804f3bd45c38df1005e343436180711706002479a8e1d004e00244658b8702e23a9401a8ef51be200bc68686c300e22e0c45480091e6a3874003806700662eb4197805109ca228c18388e91702368c12081e5176e019409980f11e1606441ca815308e100ce0178d0d00ce0ff46f886c300e23874752837f0b4e2e1c0a08f79170622a416380071d72032c36b8ddd045e1e6c3f28bb7006e199c03a8603190e18bc0fe8731091a211c0198b83170e054c70e80cb1bba00bc68686c3045e0024033879b176e37c43f285a700e23a941bf8eb90dae0ff47bc8f3501163e240f940339f1200ca013cb85065e01441f788a304ba368c5d688e911962edc1658ea51a6a0444157840b09ca340c09480270d8207941ca886902663c2c078408f80122e0c4658ea51c3a00bc68686c3170e09745d688e9176e1f1c0288b811b463bd46f882251bba1f94180812300123cd470e8df117060b3411b807b01a5022e2da85cd000605c404d84cf081622a40038a41104633441f981351a36022c18484710d820e2c1ce8278811718e44ed81151356320c1094037970e05040048f3517060b1c70e8007038e233c7c481f314821d9c47389e3006e1f5414840679b1e0a8a01bcb83058e001c52087670c6a239c0eb40358012232c0048f35170e2e0c3908b8100a2012c6ee8e1d043e00bc6868da500de15b477a879b176e02540918b850b4e3ae47528df103ca22045cf8237059900ce5c28f79170e002479a8e1d07fa03140f9402f970622a400482c70cb21e9c0b58b8109e62e1c0288227170a232c2dc8a2911da0c6a004c149170e05bc5c0826716fe1c84004840b005e2e0c16388a701b200d43bc8037170e05bc5c08b7f0e420024133802f1706028c10680c7016214c4163887b03460364453840b0116226c03383df0065019e50c821b120605dc5b08a3b145e2a740d5807900da234438081fa806f2e1419784e5020e0fec18382af04720d3c25d805b0996286445080370a3e023c033833d02a62afc3a18349112d023e140841a806f2e0c00381e310fa056a017c00902de2e045bf8721170e028c1338a19005e2e1c50c8ef50292130c0458f79001237740b78da315e2363c1188b8116fe17a4691879b0016028c133811d016e0ed400d808f170a3ae47528d2111e61b3c45d804d006e3c2c36b80950ed222044058b9f031d00be06082a1051a1bec07680af09b2284c200802e81832e1c0048267018206040228b848183052414e8b7f170e05c450c8ef50986022c004816f170217a405182671a4222ec2a6804d006e065447981770b4e3c2c1f98a3b008a025c75c8443018203e407a82ed0206030c09b84dd03b103d66d18ddd00162bc46c7823117022dfc2f48d230f36348402682cb07463bd42288c031ef21c8468b80f508ba387401a802f058a016c6f9823f10fe156c3dc823b031d06560228b84831f0b247898c07058103e602e87210406080413e893904ae0e92047cb87016e06545c2408b9dea05bc6d181491bba002c5788d8f04622e045bf85e91a461e6c5c381af1706130c6f987e518ba0b2c15480090146099c1048b851d7202140b8819715422504396818102ee169c4818f0b1a42100451d818f053a153404b8551011622ec01b80c109ee110c091808f05660fc2047c5511dea102c26187210bd2377470e87b9005e0a8443f888b01f23434195810f011d00be2a885f710e6084401781b8847f2dfc2f48ddd1c3a01ec2534209970e06bc0228b8283ab092c39d4149970e032c0ea8007008a) (ReplayFast.packedGroup 6 0xe0c1c8839500a20fcc0078003001a0024692839706721fdc1f188cb170207745c282c5031a2e0c435885110da12d42658059051e008c18d838d068633c407b802711ae05f431a871480b3000c19c818d17022e1402f84b50996214443580091196169c3fb83e31d4a2e0c1638b3b058a3ae46ee8da315e2002c01d8df1006203ac69082230fca23a436786d71b1e01346788c03173a0a5c00b805903a5014613282930a62109460c847912be1b54268867e808f23c406a402980962e04001818d001e00345c3828d1706001c0288047004600a41f982c70506229c0048d25072e0e441ca8d390c6a070c3b3806310d6214443684b50e2a132c0b280c519e1018e5c180070322000c01d828d030e257c5bf842d053e12b2028c00f001a0fcc07d8009072e3492025c00f001a2e1c00182b700a6012c0288b7e80972e1401683f3189e349201dc003017e2e1a01bcb81170a3c2c77a8b871706025408c82cd1016229c0b88240806710f46a8402f8d021a5c43c40279706229c16380070ca618cc08940179d7230145c28f351d4a169c44085b704c60b3411b8ef50899000e5bf8b8700062e140288da31702009c6908247002e2e0c1638e1d1be2072c03d822c8007009c6908df10066012c6ee80030fca07e46c740038066012c00b80271176348470e80370066387400b85831c12381c1388577170e00245c182c7000e000c15484a3064a05fc6a983db05320fdc21284c10bcd000e00b80330096377470e85830d32244c15a879f004e348401d888b1706387400b8df1004e34846bb80710066012c6ee822f18562edc1658b8700a202141638c0b0cf61a0470e858304d61a643308f79170e002479a8f890d1e07cc6c782ad0f5a000c017403b9b4a300c6c740379a1a10ca019c027006634846f888568067387400b8b830b06171c5c082c70352368c0e540179dea2e1c6f880271a4235dc03880091e6a2e0c1638e1d00662e1475d832f048e01445d688e91702368c5db82cb0bd2050c1d18287024600dc7c484e51a5e1fe4752807b033608dc5218575002e06741248395025100de5c3800907ea0cbc58080b317060b1c5c382cf000e32541688243110601445c0872100120cbc77a8f3509ca31dc67881ff0a063c2c07882170c2100ce77a8b871be2009c6908d7700e2002479a8b83058e387400380330096032c44182d101b60b3c5c081a902e20cbc1fa8c0b114e1c845e888e901660f4c6978bb7192a3a941d180b90246139463b81ff04823c2c078869d007500ce5c38e1d004e34846bb8ddd045e00cc0d486a911d22edc1d18ef5006e018c75280b90246169c5c0872117060b1c0a188a700123cd40378d0d059a08dc1f98241173e202c4408f0b1d720cbc3fc8b0100d60e5405e812901ed01be01b8b871c3a009c6908d771bba08bc01981a90d5223a45db83a31dea018c75280b90246368c0138ef5117634840048f351c3a0b3411b87550d25018e00488ca806f00cc5c08b83170e0b1c00382a9029e00d4172829914c6299c0d88b83058e009c5c38b81029e00d415482d91c3a34846bb8ddd045e06a435488e9176e0e8c0a188a7087a368c77a8ea50172048c01b8c47119e0c2c51585db042e00f40b18b35027e076c03184970ade2ae201bc027170e128c6868ea5001200d47c482a91dea22ec6908f351c3a37c44c38359065e3ae411082f5045100d60b98141120a081a019cb8700a23ae40138d211aee37741178009053a3bd445d8f351c3a37c46c781f911d215b45db8443024600d46d28f890816139c0198ea50b4e22045cf8237148615d400b803707e62e3431d82cd094634346218695023e2c1c785819f021a1e8419e81c107a900de79a8bfb07e6051c5c687f0806b363c0138d2118062e1c6ee80511c3a35dc11781f90ada3bd44748bb70886048c75c803500663bd45c380091e6a38746f88ea50946220417e8237059900d65c38ddd00a238740138d211aee08bc6c781f90ada3bd44748bb70886048c00488bb1e6a3434349814b046e290c2ba84e700123cd47c4801717f60fcc5c68c7b07be042c03b842d0b2500ce00480330f0900be69081f9019637745c282c71c3a160c3e78c431806222c6d28c0b0cf20322013cb83058e001c5c38027006a2e040a7806500de01d45c18007058e2e1c01380351702053c03281390136002439088a902860aa421e85d7005e0cbc0b68359053228ac10b83df084a2124331894503e900be00488cb004e2e1c2d38009170604e404d803517021c8408482c711523e246f8802f1a1a1b0c0388e1d1b461ec40d488e9176e0b2c0a18ef51e6a00dc0398f0b0082079203ac0750b4a06b2037c009170a0cbc0378ea507be0d62037cb87005e343401a8da30f6206a470e8b8317021c8400382c7004e053c03282251bba08ac77a8ebb11d22edc6f88009170a0cbc0b682a9053210940f28287024601ec7c485e91e6a034c11b8a430aea0bbc0ce819111460c1c1ca8ab280cb19ac33381ac806b2e1c01382a9170622a4163800700a22e14032814f006a18a40ac833302d225340a0863e806b2e0c5c38027006a01445c28065029e0b1c003802f0272027c04d8d0f00de18bc2d281ac80df2e0c45482c7000e167c19988470eda1f545c3814f00a22e1400488a9006a175c465894d02822a84163827700de))) (q (q (ReplayFast.packedGroup 6 0x290431a8b1702ea198c269880f13b601744738a8b087e1c5459f812700f9009669081a08047130c00040219bba007e00980ca803b004c75c401b970a004a00cc0af1921004600881b68027000402240118d2219ec067400f800205442a8830502ae10d423d400d80123cd2001cb850b4e2e1c77a85030081000600d800900022e1400780108003000c0048f351be2017c6ee800114e2153c010801d003200ec1468b83000e10fc1f988cb170e3bd475285a7002a007c15484930026237401b800d030a07ba006caf9001a07743fb83cf010e0b1c1f085db002223c401482991d723e24305813b084a342c3c58d0d096202a45c08da30d860b84271838d114e0ccc09087e5051e167c13a86cf18ba1c8c06a86d7012a331c070829b0a7208cc4db895f052e315c1c8826c803f000c004801500360ce4233801f00062e1c1f9801b0672021c02f8001026e008400c803b051a09cc2968c79093a020c205853904b62ef200fc4e30006002400a801b0672119c5bf80011706007c13781010556082c0f381e91702229c68d805b0bae055200fc0030012005400d833908ce13740f5401b80060024000812b004500560c5818d00450046001804b00450016601868d003e3482000c0010012232a000c0110006000462480150012008a000cb831702229c0028031005a009c5c28b8700222dfc023801b17022e145bf840b00062e0c003886d00020fcc5bf800300762e0c00381df0c660514301884702a6012404381f5120618c401187750d1100060008903119e0784011400180022e142058003170607840c581c70d1205c402188e702a619fc17c83ca8003008c0128001066e071c3f387011136056c10c4049866e1c6c48b8688808f000c01d828d1706001c15488dd154200a40ef8633108e011c07e8af511120c2c4e38036808f2a8446e800305e220042da8013041e0dac0dd4005806200b40138b85170e00445bf8b81000600ec5c18007000a0b94014886d0c06011c01d802d1706001c00282e510be000a023c03700762e0c00382e5154223744818235011201fc2bf8718806f004c0114005805a009c5c38011003600245c28b7f0006017c6ee8da300162e04752825f1706001c6f88f350046062c20b8689114e1c840b8809b02a6195c127815b099e1e6444b80051b1e08c469581210fca1b3c369803718ba1604026882f0d1a34844f38a250d763432018c02d004e2e145bf8b81000616940188b8116fe169401d80031706001c43682e4806321b400d402d858e2e0a013c3f5170e0cbc04380110816009c01d82a911ba23c4001828d00be0d5c2258449088a08f441d836b0659009e0018011065e006c01383f5049a0ba2013c32f0316106a012c83b023606ea00dcb83058e000c008801b03160024011c3f3087e093464e8d251076302200dc009087e2e040018b83051a229c0038b8705a6109401d8265018e14c402f801116fe20ec14282830576006c01180031076046a011c1bb0d1204c40a98501048a195c04c827b113207c41ee83eb0a4a2e14488807915620d4a00dc00310762e0c00382d3084a00ec1328531003604c423284b88037046c0dd40118036004400d82ed004a00240114025970a0cd402a83f509ca029a008c011001e003419c8aa7001202d43fb40238036000c0c68339004e000c19c805f1bba368c578800b00360bb40118ea5000a2e1c12f8df100b6015406f80e107a6348405e8d770446343411981b30fca16043678943005a026c04f8b8100062e0c0c688a70672368c45d803b00be2dfc233843d1a36009410b8016805b000c02f8ddd1b46002c00d82ed00463a940028af101c234846bb81b30d9e37c411187e504be0ce406f83d3017a08cc2c089431a1a01545c182c7117600ec00382e5004a005a013c031016a1fda011c0030d9a037c0048d5280372dfc5c383f300962e1419c800300760a34016802300360aa40138003051a232c1ef819701ad009e251808711ba011a00dc02d0046000c0c68b3b004e0f7c00d825103a1009e016805317022e0c001818d051a229c02d8b87004e012c5c2833907e6102c0de83530e020b1c003804900462cec5b1803b010e0c6402883390006063418c8b831dea0b1c0ee88d711a2071c75283fd1ef2000c02f8ddd15e2002c7c48b851e1600ec5c18d8f00c608c469081b3009a1b3c4a18119012a0bcc4058f1300b20b34226860304fe3cd2028c0ad071a035425685b501060744321800502ba076a016c04b170a000c5c1805107e6003c00682b7005a03ec6208d250726013a028cb81114e000c3668b87004e012c5c283f30672021c0c68031051e0c641c688dd1706001c18d840b11ae3bd459d8b63058e07740de80510b3e211c0a98701038e01ac03182b718822a12035c15307e6000c07980f718220aac15d81d1085a1b0417f895f09ba20f41c98a8e80c73c2c6c782310006017c6ee822f036637c469587e51d4a2e0c03886cf0da6322c5c281991a1a14ac15280951016016434c8607101205ec00b405980da3cd4166405180062e0c04c80f701f618bc31485d7056e1f9c2d8404b800606342058d02804f000c0c6800f001a009c590402980762e0c00382a9035a028414c402780962e140148b8717060034163833907e6000c15d82ab058a003c01d800700121fdc4b18d2507c2) (ReplayFast.packedGroup 6 0x8400d800f004a3e246d1800b170217a4001800515e2363c1188d2b0f361abc0088119094634343468585004e253402b80070029009e00f8021003a004c00d800d170e2e0400180051d4a1f1c6c78da31a420a2445d80010b36220400a8e1d1dea30d410a8c7b0139001e00b8b87000e009c05d8204804b006c5c380170042008c0078af11702000c07280dd014a06d4480806900223e246f98d71004a2dfc3c68d2b1a1a1f9462e80158042007400d800d0026007c2d38da300162bc46b88ea50d9e1b5c08c87c71702000c14a88810b6e0e64521857505f6024c000823e8013005c1548b868003002400a8000802f3bd45c3800d002600840168e1d005e2bc45bf81a90ada004400b879b176e04641668f8917021c840b883fd1d4a3c2c7bc809501ce202c15c801b170e229c120402f800200b40188c97006600840008d8f046208bc70e8bb70f3600bc0e740339f12008400d8001003a00340098017006200fc2d3802d1c3a00447528d8f046208bc29f837f0dae0ff47bc8119143609a45218ef5012a051c0a640318842000200bc02d002d005600a8b7c805b0024000801516f90016011801f00422dfc5c087211b1e08c41178d2b0f36368c62e81cd0fca00146f94017803a00840068b870026002477a8e1d002e2bc4018856d005a1e6c5db828702460b3411b88cb0899005e000829d0c92102c0a884e700ba0624096855108422ca44e082f7007e0e241cd810f009e141c443400f8002192402e871b09ce102c00b800f097500b601680211c3a2e046d1800316fe06a42f4872105721e8c002403183522dfa017cb7f1b1e17a40d2400596fe363c0024029804600840008df31b1e07e43f282b91012387447f821c804f001c16382e4802300244654003970e008c00e800900020084009801b00ba06c42d380031be6153c7528011004a08bc6b886cf0dae10fc77a8b3f1c3a2edc04a812300420034009801f1dea38745bf85e91b1e069415c844d1f121c3c17a8da3047e31ea012c01b04621b0c0778d908023000402e80250026008400f801d0006363c118822f1ae22dfc0088e1d176e17a40d282b9180a15b46d1823f17460754131800d0026006c16681b108b208da012c421002f139c282802880230004004805d04c21c6c6968b3e8007000c3908b7e80072dfc00080090036232c00888dd0552017421f8b3f0006175c018808d004e229c003809b013e226c0a78aa109461d7c4a6803500ca06b413b81090c4a1cc409d848d0faa269c033803d166a2d5c35940118012232c0188016800700240108001003a004c006801b0062002c578802500ba3c2c453809f1a42232c111843f1d4a3bd43cd8b3f0b4e1b3c70e86d7176e046404a80390012000400d88a7004a009c04d809f03da00c46d188cb1a42088c02e843f167e004400d801d00260004010800d1dea2bc43cd8e1d176e02542d3800b1d4a1b3c36b81190aa23e24785808d022e03a44fa80030a062f2c3d1880b06e208cc166802f02bd00461f988bb1e1623740088371134218c40198b7e8023008400f8013001a006c1548af104461e6c70e8bb700163a9436785a71dea3e244538007011a026c04f8299084a0044686843300821e7412786ff006d00e61668b7f0482202a01bc013001a006c00085a71f123bd402085510136027c4ba84bd09d20182018c00100ba108427385050051009e013802d8012000421f805d0c92325c38d8aa700a60d6405a8378805315f4000402796fe00947858009003600040108013001a2bc4790805d119610fc77a8b3f0b4e38740d48f890d521e6c6c78bb700720102012c0130042007c00e8007011a0094146817916fe363c70e85e904620694117879b0ada2edc0148da30072301401382a905ce053c0328f89127a13245d181d504c606c4009801b001a31ec2d3871105e9009e0108013004a0a345bf8d8f005200e470e8231045e17a40d2879b176e15b4013402996fe00a420580310059009601284e908160b0c01b803b003600dc171802514d22abc04d809f13c22774325403b96fe006c00088dd05520ab457a80fd0946030c0684037804a13a420582c3006e005e0008021002600246d18af100ba10fc59f8b7f1b1e01ec70e85e9035200e4389856d176e005a01bc68f002600240108001004a13a45bf87731b7223fc70e80370012000400d802516fe1dcc55782a905c62a8446e8425007604f402e843f0e92141419c81bc80770ab404d809f157a186c43f828f067d00de2058d8f04620694117856d0f362edc00b87a30062310c44585b90a7a355464188ed038a0242018c01b0f022abc15688a7000e023404d809f148218d440a803113ba162c26a819301c500c6000812f13b5009601480090002009470e801516f9009600980210012006c57882ad114e00945bf8d8f0c9e226c11882f11a5615b43cd8bb7004e0aa407e803103620d6408a89bd061a0afa018c01b00120004154800705ce2dfc0a782ad0c9e229c44d82f101fa0b7c0ee85d500ba15441ac8c1519ee10fc0dd83910eae02045498aa10b5a21343fd402980020af40148013000215440168125081603fa016c00102a2139c04b805d057a24345408a53015500a600d800100b6175c12c4027802600244658016804b0084012801b0042000400482ad114e001c04d809f0bae)) (q (ReplayFast.packedGroup 2 0x7c00b801d004600840098b87001a006c01285a7001e368c0058af11702000c2f48d8f000a08c4695879b0d5e3e2400382ad05b637cc008801b002e2e1c00188ad129a015c16e80010031004669088bb000200a470e823f1dea00ac6028ba3054e052c6868303148610ac2ba8bfb05f5001e0098017170e) (ReplayFast.packedGroup 0 0xb7f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440000020000800000000000000040008a00890000000201000a4000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440000020000800000000000000040008a00890000000201000a4000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000020000800000000000000040008a00890000000201000a4000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 29, 31, 44, 53, 84, 87, 91, 101, 103, 107, 122, 187, 205, 230, 234] 0x440000020000800000000000000040008a00890000000201000a4000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
