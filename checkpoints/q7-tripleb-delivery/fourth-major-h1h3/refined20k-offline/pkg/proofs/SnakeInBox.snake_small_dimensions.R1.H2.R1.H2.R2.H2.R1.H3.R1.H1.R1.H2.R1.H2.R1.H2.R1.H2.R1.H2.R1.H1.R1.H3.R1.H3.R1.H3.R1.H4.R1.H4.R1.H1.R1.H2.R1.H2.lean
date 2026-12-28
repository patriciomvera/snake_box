import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x152874)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1be17c2781f) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d234464889)) (.fork (leaf 0xf61d439833) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1d21a433865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235462855)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bf)) (leaf 0x1722d44c839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c632c61883)) (.fork (leaf 0xda1ac3284d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4e891) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15222414809)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x185703604)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619431823) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5789f)) (.fork (leaf 0xf61bc3582b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4b88f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x101153) (leaf 0x72064)) (.fork (leaf 0x1622bc56891) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1bc33827) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da394628a5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c66891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x154878)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe619c32863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x107145) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822f45689d)) (.fork (leaf 0xf21a432829) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea394718a5)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1942a835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1942682d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x15e2444788b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1541a815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18c7112ae)) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de344678cb)) (.fork (leaf 0xf21d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15623c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457891) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744a88d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e234467851)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e2c45782f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437851) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16228448889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x153876)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1021842e851) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61dc39853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21a433829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21d432835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xda1341680d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x188f0a2ac)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf61ac2582b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43a859) (leaf 0x128820))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x16629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x109159) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2d459835) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15587a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xd619431843) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61ec39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xda1ac3182b) (leaf 0x11b806))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18624c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x4f01e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1762744d81b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca35462845)) (.fork (leaf 0xe21bc3584f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744c821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b7)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ca1b432825) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d89d)) (.fork (leaf 0xe21a433865) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12e25449883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a6ed2a4)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1021842f851) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x16a2644a893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1cc31853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d21e434867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a2544681d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3646a855)) (.fork (leaf 0x104a07) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f478881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2f45d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e639c718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45288d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1da1b435865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239454869)) (.fork (leaf 0x1c22844f89d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1568fc)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619c31843) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61ac3182b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4b81f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x7506a)) (.fork (leaf 0x1622bc56831) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xde19c23827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39462865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c629451883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14224447889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x15a29416825)) (.fork (leaf 0x1722d459835) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xce19431823) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a23346584d)) (.fork (leaf 0x1e61ec39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21a432849) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ce1a433827) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0x12789e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b3)) (leaf 0x1722dc4c839)) (.fork (leaf 0xd219422825) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023045e8b1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1962ac45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c457831) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2844e895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622bc4782f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b232463889)) (.fork (leaf 0x1021c436851) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a22c448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc598a7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17def42a6)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b63346588b)) (.fork (leaf 0xee1cc31853) (leaf 0x123896))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21c434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c460881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec5989b)) (.fork (leaf 0xee1bc34867) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394718c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762d459893) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1578fe)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19623445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457891) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234467851)) (.fork (leaf 0x1021e42c839) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2c45788f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121812))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c62cc51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16224446889) (leaf 0x130830))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x184f022aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3346584d)) (.fork (leaf 0xe618c29833) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac3184b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be3646b897)) (.fork (leaf 0x13224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5b036)) (.fork (leaf 0x1622bc568a9) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ce19c31827) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1dc39837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844e891) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63746d89b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bb)) (leaf 0x1722d454839)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x1b22644a889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19631461883)) (.fork (leaf 0xe21b43582d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12222408809)) (.fork (leaf 0x1822c456891) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd219c32849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3646a855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439853) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13625c49883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2e45b837) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1528f4)) (leaf 0x16e2cc53897)) (.fork (leaf 0x10aa13) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d236464889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b452825) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21c434867) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3646a895)) (.fork (leaf 0x102a03) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47c881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x63e)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e639471863)) (.fork (leaf 0x1b22e44c889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2b45588d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac3282d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1d239464869)) (.fork (leaf 0x1822844f89d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x19222424809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(finish h)⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15687c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3446684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61ac3184b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be35c63897)) (.fork (leaf 0x15226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x108153) (leaf 0x73066)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da39462865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1de1bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6589b)) (.fork (leaf 0x12223c46889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec59893) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1548f8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xce19431843) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61cc31853) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21e434865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14622c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea39471865)) (.fork (leaf 0x1762744d88b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0x12781e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c48821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18ff1862e)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1c61cc35863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023045f8bd)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17a2844e895) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023f4768bd)) (.fork (leaf 0x1de2c45788f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a232463889)) (.fork (leaf 0x1021c436869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1538f6)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1021842c851) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x123816))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe21a432829) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3783f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e460881)) (.fork (leaf 0x1de2fc5782f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622b44682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15787e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619c31843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e25c4781f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc54831) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422744d895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c234467891)) (.fork (leaf 0x1021e434859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c629c51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14224446889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2e45a895) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619431823) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e2644b893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61ec39833) (leaf 0x124818))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf61b43582b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18628c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5602c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1ce1dc33863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x17627c4d893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e324638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844e891) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6589b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762dc59833) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b9)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1d432845) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b45582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43584d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a472869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x18620c21803)) (.fork (leaf 0x1622b454831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1422744681d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1de2bc558a7) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b232462889)) (.fork (leaf 0xf61dc3a873) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16625449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17aeee2a4)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1021842e859) (leaf 0x20230440841))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61d439863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1d21a433849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b23544a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f470881)) (.fork (leaf 0x15e29c4782f) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21d432855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b45282d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2d459893) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1887092ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619c31823) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd618c2582b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4781f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x79072)) (.fork (leaf 0x1822c4578a9) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622bc5388f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768e9)) (.fork (leaf 0x15629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xea1941a825)) (.fork (leaf 0x16a2cc52835) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x181efc2a8)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe61ac32863) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da334658c5)) (.fork (leaf 0xf61cc29833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a432829) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14624c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc35867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c22844e899) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b5)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c658c7)) (.fork (leaf 0xfa1d439865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12620c09803)) (.fork (leaf 0x1822c4568a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744a81d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c45782f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d232463889)) (.fork (leaf 0x1021c434851) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc59897) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e6f52a6)) (leaf 0x16e29c4b837)) (.fork (leaf 0xd619c32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744c895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21a432849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x20220438861) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xde1a433827) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1b43284d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f891) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x18bf102ae)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3344684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c457831) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17a2744d81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e234467891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1de2fc588af) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ae33c63847)) (.fork (leaf 0x108a0f) (leaf 0x121892))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1a224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ea2e45a835) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1857032aa)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619431843) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16e27c4c897) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e61cc31853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1ac3182b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4d897) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235c63897)) (.fork (leaf 0x15224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc33847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b472865)) (.fork (leaf 0x17627c4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1422741081d)) (.fork (leaf 0x1e62dc59893) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bd)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722844c889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32835) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19631c61883)) (.fork (leaf 0xfa1b435865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4e899) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c456891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd219c32829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235462895)) (.fork (leaf 0x1f61ec3986b) (leaf 0x129822))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0xf61d439853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16625c49883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21aa177c1ab0add026604c8b9c85db149c5d342eb9402195c34942e9881e12c2172c335066205ea156c33905590b8e5ce814504b50b86389878e85ab23ac4d242c9935a31c44d542c792a231bc4aa42c5961a2e9a161ca45148e05f2160c423057f157c29142b99426286c5d942b78ac62e72157c9b5055d0ad64fc89f317650ace1458993055f26e40cb42ad866e05ea155cb9d0abe0a9604b8250853b1e6462a87928527105c2198b3905250a66080810303290a5660087f2852723545518a6a85232e7412d8beb04ad0a2e5cf898f02b6264a144c39d073605ea142c40113d50a0e1bf838503290a0681990428383070474f427383823a72138c1c11d3509be0e08e9884d7070474b41af835e36da12ec1af1b69094e0d78db2849f06bc6d8424d835e36ba0d8c1b11b51092e0d88da6849306c46d242478362368a122c1b11b4106ce0d98d8a848706cc6c442418366361a11fc1b31b0908ce0d98d828463002c6bd422f83aa3492114c1d51a4508860ea8d20842f075468f42158376340a0e2c1c519e5084e0e28cf0839b073467241d9839a338a0dbccd503b206dc663421183b2330a107cb91061908164f38c7713d507fe5028a1913d507a65a288ed1521079e19984b483cb28644f241e38f3230e43cb41e18e1a1e5a0efc79d0df61d720ebc6cf0da22eca0e7c19b0c1a18020e0ce9300023a520dfc08300f100be1ab802f06bd06e65cd875d185e1d6a0daccfb19fa023e30b808f173d06ce6bf819d1b0106c66ce8d9f0e3506be6d581a31b5903766b58d6917be34fa054cd5301ba3552005c00b1aca354c6aa80e70016074c0ea8d65015234546928d37001607540dd8d650152359c6a58d4d1a7e34cc69181df1a25039e6948bdd1a5502a66aa8d531a162f54686400b83c202a40ea8d2703a634640e78d09038a33e407381b1036606d40dc81af0016410481f8c888017002c64b41af835e32920dcc1bf195d06d60dc8cbc836706d466641b183623372073c1c119d502a60ea81d3037607140e68d3b1a7a34a46958d251a2a345c6858d0d1a0a33cc67280e7036e06cc6628cc7198232d40548cb281cf33546678cd101ce075a0f0c1d503a606ec6a78d511a7e077469b8d251a2e077e6818cfb179e33f20eecd3f1a522f6469541d983b232c40cc8cb283b306cc65a41d78d522e620eacd1b034234720e9c1bb039e341a0ddc1d303aa06ec0db81b319ae33646688cc5198e330465a80a7196507560e68ce683a7071467a41cf839e07340e08ce8839f071467b41cd99be067c67041c599da066c67741c1836206ec66d41b1836a06c466541b5837206d465d41b9837e06e465641bf837e070481f903d190d07060058c94837f06bc65141bb836206dc66441b1836a06c465c41b5837206d465541b9837206ec81e903b190906ee0058c92837306bc65041b7836206cc65b41b1836a06c465441b5836a06dc81d9039190506de0058c90836b06bc64f41b38362329c0d981b5206e40d463f41b5801632320d9c1af193506c60d881b3207240dc64041b38016323a0d8cc9d035f2e5464c400b9722322a004c009185a002a0d6c0091856002a0d5c0091852002a0d4c009184e002a0d3c0091836002a0d2c009180e002a002c0051786001a0d1c0051782001a0d0c005177e001a0cfc005177a001a000c0011776000a0cec0011772000a0cdc001176e000a0ccc001176a000a0cbcb9717262eba0cacb9517222eb20becb93172e2eaa0bdcb91172a2ea20bcc00b171e00220bbc00b171a00220bac00b171600220b9c00b170200220b8cb7d001505be5ba800a82db2d5c005416b95e2002a0b4ca330015059e517800a82cb28b400541639206001a0b0c901000d057e47f800682bb23f4003415b91f6001a0acc8f9000d055e47a800682ab23cc003415391e2001a0a3c8b7001504f645a800a82771cb400341398e56001a09ac729000d04ce3928006825f1c84003412d8e3e001a094c71d000d0496375800282471b9c00141218dc6000a08fc643000d04763208006823718ec003410b8c72001a084c637000d03ee31a800681ef18cc00340f18c62001a075c5ff000503962fe800281c717e400140e18bea001a06fc5f3000d035e2f8800681a717bc00340cd8bda001a064c5eb000d031e2f48006818b179400340c38bc6001a060c5b5000502fe2d98002815716b400140a98b56000a053c5a90005029600385a70009028e00385a50009028600385a30009027e00385a100090276003859f0009026e003859d00090246001859b000102260018599000101fe0018597000101f60018595000101ee0018593000101de0018591000101d6195800480e70ca40024071864e0012037c325000901b6190800480d30c74002406785e20002032c2ed0001018e172800880c30b8c004405f82ce001202ec15f0009016e0ac800480b30554002404d82460002022c09f0009010603a8000807f01c4000403b80de000201cc06d000100d60348004805f018c002402d80be0012015c05d000900a602c8004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1d6c5cd459d8eaa2e6a2cdc75d173516663ab8b9a8b2f06b45bb400980122dfa2cacb09174d164e5898ba68b232c3c5d3458f96162e9a07ac0f5173103ce0798b988a4b14945d3458d8d6e2e622c5c19b0c01162635d8b988aff1ac45cc457b8d722e622bcc6b3173115d635a8b9889f700242c644f7848213ec6b980dd1ad235ac6ba86c71aaa35646a184f70adf34a432c8d2a8a9b34a43328d2a89f7153427d8d551aa615bc27d8d530a9a02d427b8d451a5a085c2548573836a084c0ec84f5042232fc5e38cc08adf34fc6a180e709ed02d669480b51a5515b60f7856b85a60a822b4cf4508423d1a2b3c86918ba21b221ac883086915964fd86570409158619e833f02f5156e43e86150d2d15564f28c7513d50c166f687a51bdd00d620d817a805700d4015830481f303e45cc41e18f3a07822a9c29d025a1e840cb4551939e274c5d944f589ea334a27dc4fb1ab9135e26b90068a9f135c802454d89f6357a0dac1b519fd12a62548d0e82df098c1308195060605bc1af423d84722f9c11e454b9e060e1c78245479e8a26ec7a34545800a06522a0ce79115639da29cce4d1c6238a229bcf0312c63c12298c8a710cd14a633188668a4f21ec434452186be2f141ad451f974a109c28dc4e10a3312cc60984aa8a2b26dc4d98bb2857f0afc5d344d1973a097c12c43ad875a2e9a265c1bb046d07561ef89bb173d074e0cc85b683771c0c5cd40a98a0e142c0d781b1039a366c0d984d10996002e00581bb03a607546bd8d691afa34a40ee80a91a5635ac3358cfc8153340c68b80a91a5634a46b58d691a16343406d869f173102a66928d131a4634e46a580a91ac1132e26585139a6608c406e8d4689a308c406e84d10a1f352c6b1800b1af9142e2648dc48a0f375c6e345038992370a0e6c2430a0613ec6b181cd09a23532281cd7909f613f66ae8d531aaa35dc6b58be11ad113ee0e68d491a8e077427bc1c51a5d07360e284cb1a69071611084f7036f13ec0e281cd09ea06da27dc1b51a0113de2548d1089eb333c2f08cd089e73a140d28e8689e33afc0028ec089d73b344898ece89c73dd450f8f7289bb2e6c7eb8ad11fb1135e80184752001135681181ad2049134e8158009205913462658d39045e12a4267c1d31a29132e11484cb042b06d410a44cb8952344a264cb9b1b721cec6dd44c59d6223bc75944c384c608e404589fb173d12fe1288b9c897b05f448789e48953342c04c8d0c894f35a46b586df0db2065a252cefd1e1e3c44251cf031e0a3bdc60b8eee8943065c0d08194893f170c3af449d8e1a1e52249ca0b140e2eca248c965092112367dd848d1f7912464b58196891705840ac8a6a891319242de85b6890f1c6c04c8250890b1e4c09680e1032d120e5368c6b14dd04b63c7812d0f2512061cc838f0329096e12d8b9c83cf2e9426f81e688ff14a45d3447d9732198c23dc8a70d6111e63ac8b9a88eb2c942a28ba688e72e6435a845908e31b040cb416f84be09841328195071605bc5d841f383e207cc0bd446f910e2e6a236c4bb098e2ec2235cbb1059a097c12b446991da26ba0a7c14f04a105be25d838d06bd059e0f98078828f059c0a3816f1765119605b80b902f51186218842f02f5117e5cf899318d6265222ccb990d6a03dc358445785060d6222ac98f173d0c2e4d7830b1349114e130825880b7094412b805b08a3098c0ca444f8db61b745d9444d954a2a8454f8aa3032e1b5436b8bb288933eec5538fbc888f27444ea8196847727b462689ee846f08dc5e6823a888b2e942598c150959110e5b2866713c911063058692887f1efc3de8bb2886b1cdc3f088688777220c1dd4433921605f2214c71302f90ca64418328884b220c4344421939627140cb43298e66192c4538328883f15441e6441d95522abc5d944159be63822209ce3d04ce38fa205c73105c110264d78c411351101e3998870880b2e9421184df07cd100e4cb8b9e8803189c16443f9882e0be217fc8ed15ba0bfa1fbcba5084613841f343f18d861edc45c4321952a31bc54c412382460c821f6c73707d31bdc37743e789562e921f0cfeb03523fb2185c10906150f7648489ec87b33eec7de8ab3156a065a07ecb9905b203f21e9c0fd17310f2650e82c8878b2c346338b12813302643168b9887873c7c79843c19efe069c7c043b9a01a0ee21dfcc190a550ef620b8524877715f42bf864b0e660bc2197c32f202d0ee61979014876f2a8454f8bb2875f193434a436788220d9a1d6c52d17f6148a1d2c3a50d6d0ea6441864b0d290e9661a86b887132e6c3ac81330ead0dde5498c7d152d0cb61968b9a86872d141a143758dfa065a1b9c54306e307d4294436d91c226b21b4c7cb0ddd0d9e5d3855f05f10d8e32b8b6513d50d86399889b0f3e1e5a1a6c79f0f462eca1a3cb9b0eda1dfc3ac434592ae30e44aa434391da26921a0c9c717650cbe80881ab20250c9e1938b98865b04a4096875486571f8c3f0817c865321ac6338870864f1ac462286b2864b19443494323943226b2190c1210ead0c7e3268a2113d10c763c78c590f210c6e08e819686332e6c3ab8c590ea90c4e59e8b4317650c36473894c85f32e9c0fa82f88617058c0cb430582a213840e842ff929e31cc4a642eb91060baa159c2b3173d0be629f852a85e728644f742f1914e) (ReplayFast.packedGroup 6 0x1d360c2874b89d20f9a25cc4d9097212d238ec8830e391d1e4b8896d17651d0e35f860f0d2d1cbe5cd870115a229ba396c87b080d1cae56f85a2861323641848b9e8e5327d450183b68e4f2b7c274894c8e4b233c2f1472384aa2fa412b472182fa1c140e9471f90f61c7639988728e332354533437196422e9c23a83708e0f219c62d886c8e0b1cfc39e817c8e071d0425646ef889a1b342e185c68ddb0b4415046eb929a25440aa84848dd31ce439b817c8dcf0d64605835c8dcb00bc5688b9a8dc71cdc1f446dd8cc627ec30886bf11061a5a36dca6f02ba29a236bca39147605f2369c185173621ec39d88708da328e435c46cf82f607cc09346cd95462a940cb46bb91560b4443646b9919a178a35bc4ad17e212d201ac41900690b6e16582db17611ad617d82f48d672e9c2a1820308fd1abe5cf8543010a0f321b9c373174d1aa6291820b841a082c0bd46a7829616aa351c037030e1692350c65b0b151a7e4fe83f5173d1a3e399887b10dd103e2608ba5081e079a345c4c1066612c2344cf9b1f6117ae7c78f6b0bd51a167a48f588cff3c9c79d46779e4e3cda2fecf071e3117ee76f8ef289e73b7c77c44eb89e613aa2fcce431cad17de7218e5c8a4f149c71645419c2e38b227ace171c65137626e8e08898b37346f242338466377a138cdcd1bbd09ae12485411e11092612484f51de90926262824904e209ac75444c5898a3b82124c5f3049217f473745f38be617ec72c45f38be617d62fc8e448be7149c2c2c5f71c5d149e29385838bea3862293c4dd09df17cc705446b97f614ec5ce853508d513761f884c9899237d21f8c233049b09346f041bf8336004c14481be84671354103c2331b9d06960c281890a4e2e6a018c00f001a066402982e5006102de44881a507e101e60cd80b70106081c03c44a1873225a44b9838f09410da639e8a3b033a1c4c37c836887db067452087e107d90c46277831083db16140f6430f8b060c3a0e2c1c50c49135e0e282119ab2084426e8d7089ab0714122c24509aa356a1f0c3e109ad17fe2ff84d68ceb3ee47e446739f6e3f22337cfb91f8d19b67db8fc68cd73e547d346659f2a3e92324cf630bd9191e7a08f548c8b3d0c7a946439e823d4a320cf1f1e6518fe7908f308c7b3bfc789463b9e023c4a31ccf011e2918de2788eea8383398c0e046359cca0702319ce391c9d18c671d8e508c5b384471140a981523802312cd590489071630f81c51a61187e6968d448503406c1404617a0320a02303d01b203d13de80c901e839b07346f440a9839a02a46f54247848e37420e6c6070a06097412584f7039a3662303c2471ba918061238dd285034074140432fa01e0cba26bcffd09ad153e7fc854e87c33f541f045ff9fa60f822f8cfd10be117be7e785f08bdb3dc42f744e39ede17b21e0cf6d0782138c7bc43c187823e122a0cef109eb131476e44f19d5e13d2254cead095109ce755827289d73a9c13844c584d613ac2788ea5098a3ad2278c4f11d8513ae2758ed0838339d40e0426f9ce609ba127ce71049d13ce736824884d717f413584f31cd6150473d44f389e63a222fece550bf739042fcce2b0bef38542face070be737c4264cddd049b08cc6e542459ade0842119c4dd099209341228d911ada08ca264c4c91b7913766ab84d59a5a35020ecccc103b1134e65f81d885030a0426984d52051134e269903085030a0426e84d5204d1376269902e87c30f847f484dd1fbd0f861f08ff28be317c47f384dd1fb917c61f08ff08bdf17bc2718f7c8bdf0f047c445ed8bda138c7bd45ed87823e1a2f5c5eb09c63dda2f5c3c11f0513d627a85eb098a3af22f5c4f11d9513d62758ed8895312a427a84c51d7513d62788ec8895313ac76b427384e612a42628eb8895313c4763427389d63b52138c27104e6131475b427389e23b12138c4eb1da507060e082710a823a0a138c4f31d2109be139826f0a823a02137c4f31d1d093e138824f0a8239fa127c4f31d19092613782490a8239f2124c4f31d15091e109825309ee08fe6ca8248842713246e042118422093c123823f1b2508462648dbe83b3085c25481b5836a084c0ec821109e917a67f08adf1fc517967b48f670bca3d9c1fa8f688bcb27f45cf45638ac611a202dc05b1739059e0cd809702cd049e0ce81810296049a2f1c001121e23a446145cd8336181c300449d8f3a1272294c8a70a51127e5cd87a1093d12260cd80af012e01e2229c19909110fa60ce83e8889f2e740a28452889b2a7c550844f08991106327844083bf077c5cd4251973a118c233825086770cec0f242c185822e9a28cc5191749073e33387cd039d171e34a8c3d0d35048e0918b9a815b0684056452b8a562e9a291c523174d14b62968ba68b8b069445c45bf8ebe2e6a1e6c3cd173d16ee00088c2835306a457941ab83562d722c3c005120906b60d685868b6f068432245b5932a2e7a2d9c991173d0bd600082f48b63264c5cf45af833e17da2d6c1a7146916ae0ce812687970f2c5cf43cf879e2e7a1e8c3d1173d0f561ea8b9e881b069c20645a983461cba2d3c19b00f116960cc803089f306a427c406b833e01aa259c4b3174912b62568ba4896312c45d245a3895e2e922d0c19d0ddd095612a8b9c84af095c5ce42e7834a0b9a12cc259173912d625a8ba48b3f))) (q (ReplayFast.packedGroup 6 0x262637c85a092f71e843ca429185a60a424bac2a7047125c64fd89ea92bf02ec05e817a9163179433248219db63b8a28bc393072e2ec2178cb9b05e215f45d243d39042151c5cf40f9973203e45e583d285e32da428b85090e660bc4237c46f173913fe7a583c191623d6c1e044c3803e006443588ab00b602545ce446f803e006422880951106257a178cb9916d2145c27f8733040a2e74261846f05e11c8e00f8019173a114404a872292df2aec7de496d8e462e724b5c01f00322e74169805a8d331a5c617869890031e8440048418272065a3fcc01f003a006422887f88f2302643c848219e8a0f947a3410d9ad635a40868849173119d67cb8f9d1f6a19d42ff832f10420ee42a788410bdd165e5998596872f3c0c1cb8f0492c71b5c46385ba87273c141c98f028d0b3c0c60b8f048bd71a142f54961923e3b6a4afc86b121b22ac12b4433921a10ca4aecb99144215fa4adc9fb13e125467188e468f5b227c3d6494b9f8617ba179c1e518920bca4a3c9ef18922792405c80b173d1fe614c87f888a30984228491d905a24723c8c0ad04c62e72198c70d15ba1e4462e8794862f0e6c17d8331062d25160c6800d067200dc49b493d806e0d5a1d2c3a5173124e605e85a4926f05ec23285a4925f1774496c735125716f40e942bd857a0a9c178492986b630241ac49278982115a0b7c4c102dd23de05780b102f5125624a8195156623da492c69f13d5248e7a78fc31ebe3ecc2718921913e3e8248ec4bb08da041c1f783fd0819246e60483d0923318440cb468b89d21a2a48bc6690cce05f248ac099134923f633488fc920f28644d249058c1623340be4903921e209a212c6e9084923f603e807711f9240654d8c55152923fe43e86150d2505be373803d02dd069e0d38bb091fb21ec374886891f729ac6278a7088af0ccc22b48f98256098411b48f7833e065a47ac12f0f2923ce47585ba897b079450c8911097923c65ce825917a60952477c3f3119d23763e7887b0acd07a656e81e888d3286423448db8e660bc246cc7330b35234e3318b9885d7172417548d1946e2d1458a47539dde3c2c78685371db617ea32ec65d0ea522865d38b450b21135e45084d688e31afc23848cf860e13041ab48c9921228044f4405d846a017411c48c586020d7a461c5df0ae9041e08281071761050e09581430b5523065cd870115a2166245fc8a70e3d22f656883330b450ef65d3853d077922e65d388bd086222e423048bd974e150c295852d04020a2245cc2890d6522de455825886ab0d54609835c916b150c1e648279442198c4f242f18cc60bc23bdc1a3032d100e5cf84030b65192632b8b650acd17a62f48fb50cea21043bd46378bd21dea2f2c5e50c9117ae41385e50bd50f062f283c08c03134c30044eb8f8213aa139c7c104e512a63e084a884931f0431b424789a6091a0e6c4d30399076626987c103b20922293c4d303b2149a135c1d909a61f041358f188467076426982328be7134c0ec85f289bb134c0ec84dc87e3134c0ec83f089ab134c0ec84d4838b134c0ec81c4916702a431645ff8bd217fa1f0c5e907c117c62f485f08bdf17a42f7466b904e19aa332c8270cc9138e2f284e28bdb17947b285ec9163209c7c8489f904e3e4a0c1c64f0ca605f20bfc17f030605ea448c15104b122360c5818d02f5222e2588bf3096922262098e4a88e72e6404f85d308e521965cd849f0b861e844324887832e1b344718a9691032b7c1f3487f8b6631a42d84879973616fc432cc4f08f1128678184a11e09217e5d284e9030e0f9a405c9fb101521762ef8add1299216e4558b9d03ea0a4242cc385007a0d72424cd6b0d8e35a2190c6cd146e0c82423c119022e11b2422ca370d9a29ba420cfc3089120f65cd85bd11261662406cfbb101a3ef241dc1d909a60fc41828414907312b461085a290671a7c4f6482f86b220b61c08383176120ae50c89f08b9f173c2dc81d2903f0cbc2a783b9104102a62698dc7103e02a2413cf8b147a3e32269cd8d0376363a0eccb9b03b2172c2694821a0420a0240fc2470399012e02580330b4920460ad8153135920365628ac3032d198632e866102f916362c680c50afd1b1636186c51765202e30a8454880730f420148099732065c2ea8472809300cc02485a4900f23b454e480597362b343808318862f0c5c17a43f587ea28445cf40d381be034c34846cb8f3a1c343c846c98d961b245d948018f3a065a3dac9a50f6a26bc084819689af1e7c3c941c5838a037426b47ff9dc63bda3fecfbb158a3ef2223c2af08120b244728621032d07ee4dc86211355047e7a284471e8d046e08f811b0b6107e60fc81fb02f51fe604a80ac8feb00040bd47f1935e04244d246f18de216823f6c5df17311fae2d0817c8fcf1cec5cd47df9e5a1f7679e8f4e8f93027c04d80c709091f0675083091d451eee26f84b48f6b23844d7815f12ad1ebe2cc80cd0b351eb67d0878d9f663f0a3bfc1d503291dee2ff85ef065e153c27b83b90c2d1de6398873502f91dde70d8e308d6f1adc5d24769974a13843a747638212158c5ce47618c2626623afc2af032e23844d7475d8b1231042ba475b97321afc310858c8eb32e9c0fe87578a8614923aacb9f11ae2ce422a474d8e9a2e923a9c6270b151d4630a88930d251d3e5d2818507cd) (q (ReplayFast.packedGroup 6 0x2e3e4fd8692971b037c062894e97170abc5c4c61108bd1d5630a8754970f052c0bd4a29945200225c2c25f04b52c7e46a8b1e8f67281c48c47ab8f561ecc0cb48f5826a23d22c4cb99114e04ea13dce3d04f638fa239c47108e6174c62085889707031406b87929677171c58c826b967609ac34b411b8516046c0cb40478066011a348c0c50d212e06466880a92d325a40cb454f943227b21dcc54f07712d2e4fd8b318c9a28744f649db943a276a252cf171696129233acb4b0ce917a65a585e890772cc42b7883a8c6f2d2c31b45fd9e2e17f2320cf170c810f0e78b83c28a4f15bc5988526846715bc11945f38ade2cc42f944dd8ade2cc426e43f18ade0fc20e2c56f03892dfe598841491672cc445940a9966202a47088e24865f2d2c19743b996960ee25becf171e352dee5988e0e96f32cc47064a0d9e2e3c723aaca0d0ea9034e069894e96ef28945bac5db12992dce4768a9a808f011c2d2452d974e14b45fe852496e32d4c4d24b6f8c9611c434e4b6d9342285a5b5c70d154a2a62404c1f70412159a135c3f506ad04ee5cc864b144a1d6c404412f825e04ec54b41d996623c5c2b781d90bfa2d54135481f96960f8440f4b6795ee1cb22fbc5f7049d2d8638d878e96bb16445adcc7b0b292d665cc8a2111852d5e22c86ea96ab1a147774b4ba0122d4c8054b439c6e14e259ec705114e21ca59dc69718621a6a13dc27f04f6065259bcb9f13f616c2598ce0303ee3812444cb9d1c5238d444441f783ee2e72595c9211f652ca6487891102f92c9658c8356927b0fcc49e4b1f954629c2509c5f909d510760b188e5120226bc509841c924f065401e8926963b00cc4944b198b962e6a58ac30706bd24be32a8911125d17ae33b85ea96272a8c47d416182aa05844804b119c26104c70d895082c7055c0b18900961f2394480816308112c3626685a295e7195c57945bb8b7605f2585c56f01d2036c6aa8d6907e12c2604c80f2960f04c40934b058ade2e646a9884907e12c06228825a89ab13542b74aff9c3a38c4561415d82a605744804afd931e3bea57cc8a917650ef629e8417077a2ff42964af78f961f340be44d589aa071457ac8491aa92bce441886a95e32e94260841711152bbe0c286ec93370abc4cd89a10b1924165cf8403120a117a54cca9718e22a62576c6cd0dfa120a087c10f07221032575c87d0acd2ba63e7856695cf3c0c2408f048f83093c7238e5a892f3c0c24b8f04849f1f0412744eb8f8213aa137c7c104dd18d63e0863483831f040e041d98f820762135c7c104d52b962608ba495c70fcc5cf46eb94421baa3d6cba5084612c223bc15108ed18fe50685c90d2512967718efd094a18e478e863f1e5a190c79e88b11e9e19b44ce87ad0c6d2b865d38b650b2925ee2eb897a959f0adc2af8a9295931c343d3879695771334260848292ff25fc63c8aba958b177c453812c92e73c0c4b98f049587104c7234abf8e662e6a420c4cd0982299a29dc7af1082166a078c9b901e226b20d6c53b035925fe4c1897f14cd2af648885dd12992aee4c1897f14d12ac65488c7915252abe4fb8909047512567dd8fbd156a1252556c5bf1866166a555c39b173e28644fd8362955327dc1ee41fb83f61d7a442c877110a2eca53bc5d70f421e4a532c933090929865b2807b00ee19a425e491992322e7a52dc79f0f460ae245fcb650f9e22fa2dccb9b0f4216e443c4a578a2a16b252ac6270afd294e5b2832b11a129265cf82b30c22281248cc91905651fe604387f8940f2e7c4da8a06948b239454d4a438e360fb24b5c09512d50f7650c83dc9483099412f8bb0947f025407c4a358e3609622e6c61d0b9905265ce8261029223c243ac875113621ba3e8c7d10fa605f2519c79d0b511f0673488971ccd07363e081cd146328bc6f141cd839a37ea517cded1bde2fdc6ed44959f7612547de4a2d94ce28ae63c8a6894472a945cf86cd0c220aca3abcba705121d5a3ddc4230f75287e47b81be87f30fe45d3465b8cb6197c0be4a178c16162a50acf3d1f663d3c4ce892094232e7c4fe85b08ddb07bc3764a0b8a8e3d2a1a0c9bf068128265cd879d0dfa166a503c8d508052816157819711ca26ba4ffca1d13c927c63188e351c51042e34a810b0d2527a615381fd0541227e5b4886a82db29a40b68a6c88172b74205454d9732354c2a681c4905f037c063857a8e331e8c3cf87450f3a0ad40cb8abd0e3119ae236882e8ccb0edc5d98b2f14d517962f2866a8bdb17b433542738bda1992127c24f04e51f060e68dfc8cd7227c33544f1913e3e8a254c4a90f8213c477649e789523ba24c7c4a91dcd138e7b084e2912f225c5cd4963813a263a46fc8df12c52286306865c8d171a2c5d2477b8abe2282239c09d08e51cbe325889d0d8615d2392ca390e491a8e260872e8d431f3430686a088570ce435141bf801a06fa18bc42b062d125e4b4848112e61dea24ac497092921fe43f8b9e9117222c5d2440f881e2e92107c309041d277630084c493b727ec32689ea85230a445ce49d58e36096c1698b9c8b272d142c949d39736172418c8acc93a313642728994939f2e9c2308524939b2d1416249a7974a0ab44d1c4c1095926767af84e2932f177c3c7405580aa16924cac2a905462ec24c9c65912e126462e485cb06ad263e36686ff14d5) (ReplayFast.packedGroup 6 0x13343a68e53195e3c8c7e58bbf1fee0c24038807300d201bc7dd8aa91db606b41a58c0b069e12ec17b8607108e066c04084771f52100c2ae86f91aa6041c077897f12391be63688f970a8e091c0e68e29173a3d5c0e28ca31c4222245f3898f094a2d2c5e389110df22c424bfc2b101b11be659c86f88807066c295847513f62d2c201845516521bdc4bf4caf878e0ec42924cad8a560eb402d83c700ca00fc107839f061e0e82655cb9d0abe054425f497992f20abc533c6fd14cd11de2af847691232e742af8890995321ec57b8868994f27dc21989ec994b386c4a88bc6839313a465081c907cd06b626381ac994727741828be499432da44ed47bf8afa02cc3df4a3f830208040a68bac80df01a4037837c82032e640808a3e993f2d942b24c9d95a212d209bc261026d1bc638486f099371cec1f3484789d2217c63e83e68f23211c3c84c998cae220c36e8ba90d99325e05080a50dfa14ec5334c7d830205ea09bc137046d1efe0c282d713d1164620b84b489271efc21f80d701c21454249458f8b2231f42c74c9590d2312c4374c938cae21a2648ce4704dd322626a8c88991f26742f24c8d9e1e1902645c5371db532264ee8be4990f105c4d34c85989a21ba624c09b023d1fb66248f4e8f630abc3d88514865f1fb44ae4281865e0a02641c9fb0cae153a640c9fb172131fe0fb87cf0a452136427884d040931d67fb852d0a7e30025e1cbc31ad531ce4768a2510b931be2ef845898db229c39e87050cb62952634c09d08e5319e7a584e296af2e644538a2116ad2fee4538bfa98b7279c77d47df9e1e1f7a5ffcf4d09c512261f78a40841b0834244476193721d82534c61117fd1be60be86d70df229a25c8c64d172131665308a5298af083416046698cd2199c48b86d718ab23344794c538dae2a6a2ebc5d712991bce37985a096e711d459085248c2f2d145b944f789ee185a627c7cf10fa1922624cc3d1e7915ae4af856a9707263c3218efb11623c3c3ef8c008f532e0c0cb47a78f4e1ea45d94c2398461492622c1c504e130fe31086bc987b3c3c5bd4c3b9e6a19da61cc00d1fee129450686b31e45155e2a1808d047114d62ab85348b5b0da42d64c37808e05ea035ca19155d013e027806a8b5b1b4448b4493892616b25eec9b913590e46520839117b930ce5ce82d905552f56050809b12311eae6f687ab1bdd287e37f85a8941b0a245ea47498ba61e4a38cc95f13b62e62066c749019a1c624a2c013002a287a46fc07d0112237a31ac011001e2512254c635095107060e084a8849318d4124460783820922197c32f0c0d13de19784f68c8328343204c31941a3cba5bdca0d1e5907360e68b7a84df39841374b799bf22de260acc3117392476263891c981330245d3442b88562e6a5dfcbbf174d2d765ae8ba6877b0ef45d347bb8f762e9245fc663117d258e0508962857702c415d47558eaa2e7a397c72f17312bfe60a8b9c8bf32bfc5ce44eb8bf213aa618ce2911122bfc5ebce5f1cb609bc5eb4ac991362b22617c5d30ae930b60408234985702042444c2996222f42090ca990242120a613caa50e122a62610cf4f1e6a3cf20b3c08502cd283e5078596983b0abc2b14c1b95322a6c5a9848697ab3cd45ea4c19973a07d410f8258808b12fc0228258976f2d345db496992d22fda60bce470bed30567148afe97bb2f742284c119e6a3ce25fbc2af0d9a2fdc0cb44739732027c2394c0f832e30360028450981314f4144852c980f1b3454d4c058ca219540be4c019f523e5c224878c97ff26e42da4b7f96fe13d25feca1915792eee0508bba8bf3149c20985f897f717643c7442988522ac25fcc62707492fde47288d50b0d1f7e50687df13392df67868b7c822335ac0888d6897eb0a0c2904bc39ad2044c5e14bf3942e05f25f5cbeb09d52fbe55188e315352fb62788fb297d72f3c2fc488f9e063c144b989688d2723a442e40c981921a4a3a9c6150d86223c59d468596fa1a143a94be9973a0b2c2684be79cbe09ba4ccc8d513312f966fb8b78918b0dfc4624be39e162df25f0caa1153e2e6445385df0aea11645efc1d70d990dbe1b5836f0a412f761c58a4097b709c45bf4bd98402080c0bd4bd7931e093c2524bd59e46129231bcf0f0c8628344588f2d0cda3cf431b4b0b9a7e2c2c5824bd396fe387252fca6314be11525e8cbc70949265e4538996979f2dfc2a0413d953e04f436645fd8bf6125c2fe4b619dca3bda12acb6104a92f362a08a1297973c2c5be8f2892471b3454b4637924618da40fc9211fee207a5e4cf3909fd2f1e72d824e978b2dfc70e8e30903f3ecc7e185ef103d2f0e08a8bb08be717cc275478d8cda24843c68636827b184422f811d0aa204f434b442b8f3a1bf42cf43fb80a202c421542bb806e00c20d6c2bb07f606b22b6c0b3054e15b25e0c17d0d43189c3504531914e14c4630886a977f156429ac5350a552ef62fd85fc9777026c157862107912ee659f834c976f22a40044bb5871211c204ac09503292ebe38d825a8817177c2054bad826216aa5d5cf030e8e3c125d4c5c30d82171a0fdca2503f5154e0f081970ba6154a5d1c8e508112e8657b8aea972f2e6c3ce86fb0b7d2e5659f8bb2956b1c3455a8a98972711d43d9447997361e842e1847895672acc2c34b91944227b2064c0c90d2d)))) (q (q (ReplayFast.packedGroup 6 0x227428a430f910a16fa032c409088e26cc37e859b0f6e019217bc4cd09690b3e36682a509060dc437e82b705970abc5d18196857f0b24200862102fa1b34090414382860c540ca42a58d9a29bc58f8374850b2c9c2c7427d83e22c1a13cc57b189615e20f9c17b03e62c1a12fc88304bd00ee01d856484bf060c434403b8076083e5b28ba6827b0b64152413984c2098c493410585962e1207ccbb114820ac411c40cf94562102065c269105901c60c28c850da501be64e8b390e0228b2034ca1d0cc61552032c7af0b36281409c81350f7214540d58bb280c7061c63e403b866600ec089406184fa09e40ca403b8076105c27482f680770ccc15f8065076213a40348b9900ae00ec037820f061e0e841d8806500d22e6402b839f008200fc07982d9173900ee44182bf07620c2451389fb0cae29a411d803b00c228f4031807103361b444a0893516521ba461380d717ed01c60348d55038a18040e684e9173227ec32b828516d20afc6e38ca31c42018451e830911060ec45348b6300762d7c03186ef11f62ce47098e1b1c6e14e469f84491f5202a44f88fcb1eae151c79a8f2300ca3e5c02b8c9f1fee0e7c23083a3030e0c4445e85a3041e11dc1a8834f000a129c76d8939107609247298c1480c70afc030850d0a3a10c451e8069173227ec32b8285144e2d8c5af823b06120ec453483ff00ca015c1fd88f708c2066c01f816d173a210c391896d01fa0084038826504be032c067891d08ad01862748069173227ec32b828516d20afc5138b6316be08ec1fe83ff11060ec40328057193e0c2464e88470a3212d40cd8203008200fc39d835106960d3c2638b29173a1bdc51d8bbf01fa06e43d78a6d0cd6041409e403b89d201a45cc89fb0cae0a145b482bf07fa0ffc44183b100ca327c18484230e661eec48c8c9d108e0d2c1a784c7040600ec020803f0a6a19ac16780f9020a018c06b806108ea1be248fc6f70b3124661a887ba8a6b108c29a484397322e744b680fd020611422adcb9d05b232aa15fc2bf02272da42b24061822601842ad82388f7b3f2c2f742bf857e195c4fd8883084628f418487bd11da15942a78b5f16c625045ce844d11f62a6c15b837081af170c2e380d710f11136377844d0c221a623dec06917320afc1fd8461040630ac5ce42bf866613a464f8f9700d235540e28601039a02a47fb83091e6a151c6e38ca31c4227c47ab84b50e9a0d447298edb0c0e2e74714888903ea0afc5f38caf16e63ea44c78f23101611240e4479192de3eea1c4c55908d901a66508069082e13a45a5891305ef302c25a40699942327c03482f7173a07d4714830913f6192c4418ba90dba20341d880651a7e13542748f35143a276c5a58b5f16c63f2c1c48a3d0a1a326447d8b390f2222f423b893517ed0e2619984e9193a211c1f3819b0e761be423a852b056e111c1c484768f23104c30081cd1c26387c71a8e4b08463ea42188a3d0a8e02a43198f571f2e061c0c284611ca6371c0cd8be7194612a4588816d178e3b6c4f38c3887130e242de86d68df3281c64b891888ef1bf45528a6c85ef0ccc6508e2900d234fc26a8601039a02a45ce84130c6607d42748c9f08ee32647d48f570c96220c5d486dd101a27ec7cb8ff706123cd42a38a1d13b60bdc5af8b631f9628f447d8b39165a0dc470982b71c3e281471a86fd1c9629b456688bd158e3b6c0c286c50492394c6e3869917ce328c4c6898f1622124e7918bd088ef108c1d684038abe2e721e3c98d1e450bde1848c9d075a32bc5b982b714ce29220e4cfcb094a0f1c5e340ef8c4e2692034c4030846105c51e806911562e7416c81c91c522e74209806905b2354c0e28601039a02a431982d11ca607d450e8403082e108c2248c251f2e3ea44558663193e15543838edb0c0e287433185551db627944f58601039a38a45ce85471e6a3d5c7fb890311da24447e580ef15ee371c79182f683932eec1848b4b0da22d8c5af8a1d0cc624444a08935128625742ba862700e62ca40e488fb184e2b1c59681d717ed100e650806909d2071c28c43c79622371c65142f79c26328c70f888916222f5a034c33300d2105c6128a3d061213a45dd8a1d13b60bdc4fd8b9d0406066c03489db16c62d7c50e84231776105c51e8663061208ec4768941126a250c5948c2717ee0f1c039840310ee22743de85750b8a025c61582670a1a25b2201ca9f14ae0eda1e3cb9d15362a5c1e382b70e360a921e3c12111f6306c5638b2d03ae15ea17bc4610332061c1fd88bd0b4623b41e38a1d0cc6100431380ab134a16344cd86cd05ed0b5616a817c878f2d8c5af86630da2072217bc6fd15750726374817d0dee29b455186cd00e614ec2ea88430ae905b65668ca7123e1cdc37b816d090616642cf86cd10ee124a077c3c7076225f423f82b7081102ae4d98b6316be227442783b70cba260c47d4073953e2a845ef406986661ccc50e81c90cc6327c18484e9173a07d44ed8b6916c612d4266806900e6067c5dd8c0b0d9a23b407782b7088e269420486fd0c4e26dc4d9897914da1b5c4f680ab0712167c3dc888481df13a425a84cd195e0c241d680650806211a039cb9d03ea2efc2288c0b195a157415b88ed134a102404c89bb05c60654043879080d32e742098e2909d2371c12381cd015218cc0fa8f35096a) (q (ReplayFast.packedGroup 6 0x2b8222bc8ed16e10fbe6438ba4878f280432b83dc87432e9c2be8758870308144f78375921e245a1b8c9f90b2d0d2e446856c862b157c1764311914e1c72098c131046d0b3e0fa8b9c857f220c64940338066159215bc8d5162506f61e18642835b2b2c507416d84ce16a208bc60b0d3103fe2b881ac81fb2e740fa855904ca095a079cad511090196009801700c9024e5ec875680df2d3451440658862211a01dc57d113d00ce1998b9d0066104c7148b65174e0194211841708923e5c7d48a3d1f963fdc6268b6316be3d5c5b4803b09d23cd46e38247039a02a4319806f1db603cc69f888313f613542268ca31c4222241248093099a2b1c45e8187030a1cec7298be7131e03f444180d71b8e34fc26a8ca313f6113476d85471e6a11247cb8bbb062a03fc59c8b2d16221b145e38b3b078e129207fc8fb01fe262c4c086990d4a0f2207ecd5501fa22e415b88ed022e153a07ec247039a13546518e2111122f9c4c785471c522e747918c15094a20ec5e38d6b1ad22c44370861502d9024e0498b65174e019420b80f313f6313451e80ab055e03f45fb8a19126a08ea0b6c51508bd03fe2a38f23069630a207ec9fb0c221a6407b8a19059103ce0378b9d16d200cc16c805716ca2e9c0fa8065082e10c42178a3d007606b41fd88f708c2025c040820d0a1a1c8c227896d0506099429084cd097602ac079885902060fbc0b680fe81e7016c0498005032e2eec07980fd07fe041a049c883012505b61ff8a4080df2d945d38065082e31345b18b5f00de27dc5ce803316ca2e9c0fa8065082e31345b18b5f07f611840cd8097128a286447681bd02d901be17586110c1605b44ef806e837b03c44dc845e820b21ec380859a81571bf4552848281271ccc23c40339aa6071430081cd09d22da46e38ca31c4222245ce84131c5202a43198b9916ca2e9c0328423082e11247cb8fa9086210bc51e8fcb1fee31347ab803b1e6a151c0558edb049200cc6a981c50c0207342748b691b8e328c7108889173a104c71480a90c66019451e8b65174e105c21180ab1db609245cc8bbb143a07d4218842f1f963fdc6268b6316be3d5c01d81ad057e394c5f3898f020a133456388bd0a42018c1c18381070a0e1c1bf845101260a0c0d18bf7062202644b682e30ab20b6a082cd53038a371c6518b991f52041404e809f0b11041676d85471e6a11247cb8a3d059e0a941b88b3910b22c441d58492806734fc64c88831696212441d8ba90bf209bc4c78033117a06140318e53178e30e415b88ed022d00ce76d84231776151c79a8b9d03ea104c714841708923e5c7d48431147a120c16786fd0e0214345fb82af032e384c1c383c9000a150404c85f712da129450684511e4600cc082411792822a6a082c3ab06a9024e5ce81f5012625b42ae855917620b6c1588105022e06f417342bf830a0afa1b8c1f5147a0b3c15286cd0a0a31ac59c848308ee303c26540ab97322eec50e8c4d16c62d7c46b8acd02da11dc05542bf88ca0b444f440ab8802189c15780ab0b1907265768bf680df27dc033ca1904750196199806516d213a426084b480cb0ccc50c8b6909d20f9c6e38247039a02a40338d3f09aa328c71089f116be220c5b18c4d13f6326c06b885f06ea2d945d3818105123c8c3a78e53096a0bdc2248f970a8e3cd47e58ff71eae2e7444481f5177e2f9c25484c7097601944fd823b11063b6c4b08441074101960e48dc71a7e13546518247039a388444480a913e21d3c7298be709522e744418c9b1e6a3fdc36e80651f5201ba0e4cb991aaa0b640e48b9d05b22e9c0fa855f195614ac04c8475140e2f5447682a5150626920e4cfa9182a20ec5e1813b8aba0ffc27d4065974e157c2958475054a2a0c542806480cf28642748b691eae2d9417b885f06ea2e9c1f381810512220c5ce8e290826371c12381cd015218cc3a78e53193611247cb8ff7189a019c7d4813b114e13a45b48b6505ee217c1ba8ba707ce0604144888300ce2e745a58c4d03ea326c0e482b70a5611d450382bf0cf62ed215fc6d1122225044a186bd0c4e268459486d70dee1ebc15f41c988f22824223413b9aaa07146518e2111122f9c254813b15523b6a09dc74f1ca6371c12381cd1aaa07146518e2111122f9c7148b9d1e46151c79a898f03922ce41b8406f8e9e394c6e38247039a328c710888917ce38a45ce8c9b08923e5c2a3898f03921c04037859b11aa2002033c4e916d22d941ba8ba7173a07d45df84b50abe05445f4806716be2d8c2748b6905ee2d945d38b9d03ea157c2958475189a2e645dd813b115622746558099059226dc4d98515076e23b456989a515060a94417845682772d7c5b184e916d2326c17b8b65174e220c5ce81f50abe14ac23a8b991776313409d8a8314fa0a9424188fb0b1a1bdc466862702fa2ca42e7413b973223b42048065136a027409d4457887e06a2033c05705b20524619872319560a0c423809900ce0b241be89bb07fe24721d4c8010f350e8e3fe8b8b10190e8665385c9123d0dd61998374873f28e462a437591062da427482f719362d945d38b9d0a5a11d42a18371941211e41a8c9fb0f6505b64fb88d7194e08ec51d816c86971d4c59c86150a2a284218ac88313220d7c1d48879070e1b0c3628bf70a2a2cb459f813503550c465cc858d0792) (ReplayFast.packedGroup 6 0x19c633c867108bd04a60948b9c908b2b7c28c437795be13a4190ca3b16d904a620d829f025211d41bb83210cb221144828ba4908b106c14f829b10892db650c88ed01de1b5c5948b7694e331ec30b437791da2a943868add18520ddc05c490596ca0cea094c41b053e0a6c32c812906422d945d2833b108904a620d8023053e0a6c0948904908b210c3ae4321852e0a7c20d89ff173e0a6c64189f70eb904a655280a1013a2d1451b83210c2e04a45d28b731089241648288ed154a106c14f8297174e2b743868b6b159e28ec1df8b2919062e7a482c8ed0112316450c89051851299e4418b9a920b01dc03f841b053e0a5c32c8b53077e2e7c4fd8971120a21845b649ff974e157c1df46f38e121bca3aeca67173513ee463817c88370a3c14b8ba509f61d7432c8a3d08462e64453841a886705f421986f8934f3d141ed8f468ebb2e9c5b28ba709f62e64530890317361c66195831089f72e9451e8659017a02ec2308ba716ca1c6423b87e3097913b627684fa8ea72e7c046854313151c665d387e108ed106e6348b99143a1d6c366841b1739107e5388c5114d9106e56e832f11da306a20cc4e91179100e4538c6885c73e5c71485f91e6a09bc5c140698a4e104c2fb40418eba2e62011c40300462e9c20b8ba48073098417140358ea63d1a011c6590046010401c80bb17322d9450e89db13d61a7c20f4023880600d45b284030cb228744ff806913d6244c34f8023174900d65cc80bd006a2e92011c419083600d438c8023119e2e7a201c29f05360a5c32c8c0f1226308c5cc80bb184e2d94619851915be269c5d383bf16a6100c4768ab10e362eb2619cb9f185727ec2a74c298e1a1b12613cc0f122619640f24c23981e30525abc5df16ad30561fa869586662e921fac91318e50d6e1af83f506b509ae177826a86b70d6c58c85210d290b0e1618592981f0a7c14d89a29817182432e49a393462e92553c53d060e2a9c2254be991da2d3456c8a9a8f532b143d44bdf9732229c331832e84ef01dc03d8275965228644a64133826604d43f9406180c209dc030827516b509de5ad827703292f6e3f383e697af11642ba80df032d2f563808b1485d313041744bd19aa60fec69f430d921e0c322c8cba509821642067cad1019d2ede5cd85c9100917463d085d10f292ed62e987a105392e8e5d285610e9902e65d38b530a5608245ce4055817200dc02a423783ea08da5c8c17d11ce16ea5c2c569033e1dfa5b9c4cd15be12ca5b8c2c308ed1e6e046879a96b7136c2738bb09677057c238498d85a22e720e9c94d12b2074c1c3898c8b272d142c98c630b292c9e61d8f4c964b2e642828621023a15ea58fcba7184611fa58ec2ad12352c565cd86e90b312c4e5a983f91739217e5d2833f10bd2c1e5d28b0180662e6a170c5df15ba0b823bdc2d900ae0742247c55f0ef50bbe58c869a84cb099424782ee8c33181430c858a95f31354406483b90762e6a564c73303c22b2457c4a1194220c241ab4aff88262e72578cb990c9a28741d24109823a042413c4aed86662c921a1c099068529960e68979848e371a0f5cb9b0f4a07aa0c8cb9b0e7606424bbcc75174d1dee3bd8ba681af035c5cd457992ee25e226ec4dd0af10156008805487470e8c5cf4847908e2e9251fcc6d1731080e4988a64810b080c04246f994721be2032c06517490c463258310885b10b451f4ae598ae2e9a44acadb176d148e0518bd4877f2e9c1df8522878b0f145d3420d873a083213ec41b04f909e613c8b98835b22540d6477f8efe3d12570cca31735164e2c98ba6955322ac25f46bb85b2234c35d46038d9a065c47289008997180c2654a9783ee11d457d852494d3189c36b402f898200ba271c4e31e963d342a38f250ced299e441895c9317262c5cf402d87b600b252bc8830191292603183f68347068c2b44a2b8dfa06e23bdcb450ef62d6a513c88d07cd283e0dd8318941b2d144d749f79226210a20fcb9f060e107a4f7c91315ca1ada4f4c6e91951272605189c08eff3d1c1e9877e93832e6423881970c4215ea23dcb990bb2197c23d499b9736220c4c88598931b2c641ac498b85f60f324c1cb9d03ea2fa24b7c86b18c2219a4b0cb9b11061ccc432495d97361ccc504491f96022e72162c7cf16460b121c4c55d071124765d281810862146248dcba50982105c35b420d8106083248cca19168a23b43f846e5959a1b9246bc4c11629055e0ab815f129d232e5b484b490b3244c5c84843974a1334256484188ea2c8c296482f97ca124a406cddb1736371c1828bda8f3707f42a1805c8ea727044e48bb28df3232c47946e195be2bc202ccb9d08a2065411b805911e11b762be8b9b0e662da415f8b690cae1f8c3f084bc8d8b2b74558434394320d0a361c08f011a0baa186ca1906191a967a683c088db2ca441340f58d3e0812016c3e308d900a6016802901e90e561568b1d02f50c6e064831a872309841318391071a0e540ca466b9646234218ac315174d169e5b48b650a5905fe0bd82e500ab05fc02a43cf973e246c1e745978e3612fa2c7c61513f61a5a2bcc4d50c02378c5f28afe8aab1f342c545398a862da45b2852a8a6b136c2d14505944a18844d841f3806a07ca265c61d0b150c3e5cd8733069a0c3a042c00d051202142d34493860a2e6a23bcba7168a))) (q (q (ReplayFast.packedGroup 6 0x5ca3a9c74b0f6913b656e8a7703c2065a1ffc75302f50b7e16f83ff09d91516183893c821b04340888545094d282e33f8a0a810f007c00c82a708a2021c0f7823c82032e6405982d302012c465d38b0d85121d6209fc91313d904ae095813f086216aa571c66308351666021859892af255c5d34a2790de3134438498b9e4a19fc59349078a2a20dc157474b96da2532342ca3d0a3119d63428be28bf72e942be8a268a5f150c17686dd084614ba1a5c57d069517165f18b7d16aa17ea02ec08d00b906964838b9e82f32e7c4838bd882ef2b8c4c54175974a06943a5417382f205dc0ba81730f3e22142e242c5968a0b122f4cf971f3a19d45b485e885d7183c1754af997f22e6247fc65711fd2bae106846094e313a40198a5d923a0a245cf4167973601f403b8acd0b822c5205dc0bb02cd28a65a98b45077d160627b85810501283e6b58d69021a1b6424b497784ce2e72160cfcb174a2e9c0fa8ff70582300420b897693a72e9c5b4899383ea27fc2118ba488bb117425f4957884627fa037cad9115a2d8c0374919914e2d8c5a68adb1451053e5ce855f029d241e1f987528d07177c34149059bb60c142d748e991122f9a468c657171d079e56881e68a0b26e428248c996d227aa176c47f184a0bb2461c0990645215638d8b531561214e5868ba4908b23ac2dd41a383461dfa406cb9b0b7a21e237bc8ed15ba2af201ac0351e891abe47689068c772e7c1ce86ae8c7318e431d8b551df51b0e4618b988d7b28844748b2912991a7626a82708d07289435e467d96a60eb233cc65715d518de32b85f9943223222ebc98f0c7a3bec1e186368b5f378c5f2459d97ce07f4729411793f6194408b42f5866e0bd22baca3d0846240223bca3708ed136e19c893c894b2d4c2888b5c84ab25b412a443f96a628143ce829c875f11c41d7441b914e101a1d4c85510ae279214fcf451e8e0f4c79489cb053d0dde50c88e713490d8e3d085ae86a32be45e64347974e08244ff43138e660ea2171c67d16790a7e24b8be28537185434e429792260ccc42e428f93f227cc1a64129947a1c6c22e8a94824715d42bd8099155101ce5cc86cd00e630ba047c09908f5008e1df8aaf173d00264768a1905360a7c20d808f174a14642708297053e106c04783470cb20a6c01180b3108a0d440048f57174a04a41478b8314ce3b6c1b1890f0626218c32c834701660a5c14d829f08362e74047884517063b6c5d28a6709b6139c56f802306a200245d38ff70252223c7778d3f09aa18040e680a91eae3f2c4f28993122627dc4888b9f1e4a12b46e383bf098e2b845a985591c42222455889a5178627c4124863d0786048c2b4819705c62fbc41d83771aa90c4e7fb8ba71f962e9448989f7122212b4263843f16a60c4c1df80d7173d10fe4478eef1a7e135430081cd0152371c5708e2113e22224124863d09b6139c56f8b9d15622694234848702460abc2ac8569032e3c945e18bef07860ddc1718d5510750d8e56f872712ae031c18987b482472e6c2e1812302fa038c5c6869a80132e945b28a6106c6279419d8a67140627d428c89f7121e1da456f832b173623445a28b1714e2297448286cd0a76170c429859d001210fa1a8c297053e106c094891901361fc4189cb5301720efc23a8351173d0a1e5cc809f0baa2f5c4a74235973228744538c73065e177c488890f0c4e28fc170817c811f0c4c6ed8a651c522e74094841b00460a7c14d8297050e0d1c0598d3f09aa18046f1882f1c4222240478ba713fe157c5cf852b13f611d43d98960811f2e9c26a8ddb0c02378c4178a65015238844f8808f077e3cd42ae855916a611247d48f571fee3f2c7cb8235077e2d4c4b0841d855e11a211acf25046a2e6c28c8adf0e661c0420e8701060a1ccc43e851915be3cd42248fa91bb6299405484d50c02378c4178e2113e23f2c5d28f97088a13644e984cd098e371c4b0880d107a3b6c5e185690bf20924137898f094a01a46aa8a1d11da0c2c0778c52883b286447686c508d21fc420e89f712c206e40cb876702ad08d67098b110826150c13784a91736258440688830ad215042fb89e7094a3b6c5668234868f0c4c5d38b9d0252106c14f8297068e27fc2af852b08ea281c2c4434785360a7c20d851915be19645cc88a718d20c4c5d38ba5173a04a414b8347077e2d4c50e875b032e1b344728679120203bc38d8a390dae06645fe8445099a2e6c44185bd162a06ec2d58756868f04a432c8b99114e31a4189841b053e0d1a11ac5c90d86283c11a441d8bae1ed2047cb9f13f62e6c4b08733055e1ecc22f847516722cb4599808f0c2202e411a819717ee28140dd816114b6292c0dc4347973228743ad819711ca2e7c50382af08ea02e44d7431396ca19645cd841d053e106c5d2865906762e6c094896111060a6c55f88430a322b7c5ce8297051e137c0f28a611432243c4f5832b13ea280c247871d11360c4c5cd84870eca06e443c86f70d06162c594431387da2ca4265819706260264128431391c22e6c2c58683068e21e40ab87a30625107620e871d0fc61f8432c84bc883b2d1451b812912c2214444d88a911a22c6c20e8919032d0c4e18989b092d725ac5ce4b8394020f725b9c7f1032d2db60638956920b28dc5f74845888a2e94609874c8cf32a8c4728845159d) (ReplayFast.packedGroup 6 0x3b8c5b6429b90fa0a6a55bc69d179e284c7778bbd141e0762007c00f0416049a415ca01105513ce77284f29417195c044809116ca12f24c5ca0b131502565ce8095123d2aa655b81968f532e642ef87a90d852a6e7dd8ac11f792a1664684a30c8129c626a89051b9129261828c45179d28b66ed8bac91ab124c5e74553987a2dec251405580aa05ea1c8c8a70e66154a025c18d0095097e3808b35159628b203fc07f01121f8c12f416f872205ba26ac4d517ca2de4517869c88ff11d4591847e8f2b28643a945e996a6157c54d446b8cae2ba21ccc5590aba20b21c7c4131801053e3108bdc80472e9451b8ba700462da42be8a391476245c1338c23150a29fc5fe86d7018303ac2b38a668047099c5428a7f0f2a03046118a37174e2354167814f1ca6039470988b304ce3bbc0608f57184602647e58a371fee2e9c51e8ddb14ca27c450c8b9d0c4e38a4444855f13fe104c17c8d5517ce14ac0118b9f1e463e5c5d684a91db6151c70d8afd131e38c41e187c11dc63bdc5bd864511623cd479e8f4f133a24842f483c11e963ce47948be31e063c141c9839707320e3c23582dd00b5053e1338ba5146e2e9c5428a7f03fa2ff45438a8318f21b5c5ce8ba70afa108c4ff8b9f0d5e15f450c819b08460264313861d17320b4c148855b029e09441568bdb173625ec5fc875e91ab02645d38b9d03ea156a072ca491846235407180e501d6026451b8ba717361cb4380887b14e2308c46a80e514922afc03b8a39173632a451b89d3173929c65cf8b39052a216a524ca37174e2e942be8c230182026451e8b9d0abe0b4c1048257044e14aa46ac2670f632a1453f879597fa1b5a34acba509c22472133cb9d031e2e9451b8ba704ce10de0fa895684cf28dc5d381f5031e2e9426f8a3d0d2a2f6c5cf8b9b150e2c1c4bd8c230f621b5c30e8a3d031e28dc5cd8b9f174a137c34a8b07096a2e9c2af852b086e11d464e8bdb01322a1c53f8c790f2a28b446a8197100207842d488ab04ce095a3d8ca3d031e2e6c5cf8ba509be1a545838c9d17b62a1c5418a7f0ba210ac20e479597362e7c54186fd08391da64418406831f063c51c8a3b122e2da425e418f946e2e9c5d28c230afa03ac5b4818f057e2e6a2e7c9b70f4e1ec20c7cc5d184603ac51c8a3b146e2e9c5d2857d122e2da43838b9a81832a145418b99018203bc36b40c197322a1451d8a7f0ed229fc5438b99018228dc0c78a391476308c2e7476994420c82356c73f17f5173e5d28ba7033201dc330809917361ba45fd8033173e0c5c5ce855f041605445548883113d063e5cc8c23188229fc5428ba517322af451b8ba7150e28ec51e8321031e0ccc356418f94fe28ec5428b9906422e9455e8a87146e28f42e7818e8d5b005c0098ba514922f6c5fd45cf974a0ccc0cc8ba5174e2f6c5cd8bfb14e22b945ce432180ee2ca45ba418f94fe2a145d28abd033228dc5d38a87150628f40bd833717b62fec1908b07062e2e7a060ca39147619846118a37150a2a1c5418a7f18f228f40608a85150603ba060c6d7031e2e9c5d2857d1226030405f87690f1e1e545cd86ad0f422e743ce834718722e7a0c7cba5157a2e9c2be8a1d16ee2e741a38b9f081227b428c8333081e063c5cd82f70b9e15e261cc7f1140917065cd8acd0b8110ae5cd842b014e127255ec4df14422af2618c2890a5d04160828b9a8aa315444004c2f967a2222613cba70afa0d1a4e1c1ab138e270c0cb452f8abe07d42974c2395061aba5dbc893176d304e34e8bce95c32da44f245c18b822b824bbc9770b51303e3288a169803389c5e74bf984ce1bf45194bd5973a38a42098bcd9c623242485cb990cc6242a0e2c1c517ca2de45178c44975b2d746f18b79120a37246224b919736371c1828c88838322cc0e04b8d963a2cf40e04b7b9e222dea5becf1118611906788864093cf3c3c618463993ce18e25b8c9e71df9263e4c7863896db263c77e426f9c9209ba532ca651c3d2d5e5328e208153299405441cd839a387a59ec1cd1c412c760e680a8907720ec27a49dd90761502300c83b1c39135626a89dc89bb135430041c5838a27720c4c4cd15be12d2034c4dd00d101c60c4807085870b0c5d346bd81221af2143c09d050d291e5b88ba690ef2c745d2454996522e4223bc733113621dc43941e9948e07a2095c18102550cd623b8ba6807300e45ce42658a92099205ccb450171015619a80548b27164c5d34047817a0ce40c6804685db0bb45d346f394761bca077ca1d01dd17e62fc854d1db631345c14b3381321aba3d4c4590f51242e5ab8b988bf3195c2a68edb0bf11be648586f8905724244154ae1973621ec5ea482f9bc620ba474ca3d0d6d07064f888e9038115365cd8a6501522db47098b3d173a2ccc12488891c4215345b28ae08a9b2e9c2a68ba496db387c4f8824911111536376854c96bb07143004ae195c207146aa87cf06212b865708dc68ddb0614153857d00121bb22a6c90516ba15343004b5d8f7e25e64828978967b394c3038b328b6b2e7c40889b50b692cce7148b9d0152104c3194b2791da283258dcbbb059501867818f0507260e3c03042e18e7a229c1704aad955a2e6a4bdcadd12f50216009808483d31c4c0f4469181861a4258bc87901860a721f6c71307d924f60fa81368f6b298c2cc41739136)) (q (ReplayFast.packedGroup 6 0x52c112825880f319ac03c80e503ee1f2c3e68b29173a255c5cf866918550396335807909c203ec08480e5190504265cf811b173903963358ba705361cec0c3842309c21a5448989ef193a042443d87010f5e03944768a1916720a942418a7d0fe104265cf8c31173903ee43d866b174e0a6c0c2873b173232545ce816b0cd62e9c14d887b173a1cec0c3842309c21a54072870111da2864489891113de327408487af173e0a2442080fa82d7048c5a58b988247274c5cf410991421b5c368891313de042435b411b87f62e9c48e828915d63212084cad10e0221ec4768b3911422f0455d82b70dd2168453d85050a7501e605f870110f61fe45cc845302d6302c36b811b017e1fe45cc845302d62e747d488ed143219ac5d3812312260cdc19c8727123a0a24156810900f20264193827910ae1a0418f41098cd62e745d38289077a3e5c5cc845302d6302c36b86570e0221ec7fb8edb1ca63224374842502fa289c2d0809311560422091cb9d0cd62e9c376866b174e21ec38080bf173a1fe45cc8c0b024602fc3358ba70cae14743e587cd165219d46448af68a3b1fe45cc865710f6106a08dcb9f167218544fd86d117820a2c3f986e90b421c245b785c3023505ae5cc86570f961f3457b8b2912062cc44278c9882132e64229817d0e121b5c6e38d53038a28643978b9d048e3f2c4768449085e082c0848a9f158e2b4c2f4873882133cd45af8b9900de2e7450c8eef1eae2f4401a81090a2a223c79285d682472e6422986d70cae28641ce839b00c6048c168820902d62e6422986d70cae23b450c8adf0e4e253c35e8b290dd216843848bd11676057c42187af138105ae28c88530a1a1ce44878b3107523262091cb9900de2864397865711da1b5c0918a190e5e2e6432b88ed15be1c9c4a786bd16521ba421285a10e12289c5af88ab1676210c2cd87af02d625944e041238a32214c28e850d19261af4487890315a625545988b5f0d0205943948041192e048a649c6e902fa2c5451385a10cf622ac6494c998d02010239cc6e902fa2c542d0867b1925114e39c891108a5325e0b881289927121c13c4b3b8e362e6428e850d17a22cec0914c8987e61b445f7c725116925964b2817117dd1fe65ce86571b8e091c7d48fcb10f62864777866b1fee2e9c2248edb1eae32245cf8f23167218544fd85470da230ac29185b1027e24444dd891b15ee3e5c3fc87bf092e394c79a85d7038a106c6aa4c89973a0b641fd866b174e2bac1068c8900c60e6c6424c89973a23b450c866b174e321c1cd82890416052c2d58a29134a0264112825a990f2e9c642c5430a5923fe4fd88fe85bf157416f4953860e136a495c94f18ee254a33ac739125517ce5f185f30ce9003e218800e98fb23545094a9b8e1a0c4a47dca0f09d523a60be86e91255033e47d80cf11d1032e06582828947279c2518b7c8dbf35ac36f8d688f231e4454d8bb28be735542f94c7b9dde31d662d8aa898db2c6449445f3941e17ca635cee51dee19d2010c021003e2b9a55cc0a3014a223a00dc01900362b9a162cba7146e0b12554cc3d1916146a0d4c1a915722aa20bccb9f04020a240bc4c638bb22f0230ec61d0c0a15523c6c99d1fee1e32630c0a1013615a262ec91712dd315633381e498a7314c3e687cb18aa315e32b8b29185531565ce8b9f017e19ac62981f712ae2e92629c65718a302fc3c48c4b974a1b4c14d4c418b8a3ca205fc0bf078d2fe6104886c96ef38a45bb8b9c97a30b242b184868baf30bc5c68be70bad04f659c88cd11f5030e0e284d51aa6083469f40bf817e2e9c3e78334817f04f40898ba5027a195c61580bf121e2bdc3c0878910fa01c45fc8a3d01862e6a09ec13d17392dd60e28bd109a92bae1fd8aea90db0b4439bc009054119ae3e78b650cd504f609e88ed14322e7c5d286570f1221f45cd87010e6e1e1c3ba85dd0f02313c46c85bf16ce2b4458c890f10662dd419c86c518811cde50c8b69113e21b439b87cd16522b8241fc83f138504f65cf8ba50412177c5cc8add0f021dd43c380090afa0614476887d0bc22e6c38088d90b7e2b4458c813d12260ce42a98c4a827b23b42d186b70b4a072c230813d0d89312e2be8ab118832d4c45c4c3b8d9a1a8a09ecb53027923665cd877511b12e565e98bd482e305c45ca4c3996322302603cf25187930065f18b7c97fb149c60b47b98f7215a229ecb9f07e6020c29e43e39e8a0f8c7a3451b9dc6146a5bbcbd316ed2dfe5e98b7e97f73cf44588f4f133a0b025e6ca7306151ee63dc8034927f1fc4603469b9c362f3233ec0c50d3503ee5378aa50cfa0c2a061c65713f6030c59c861510fa1c043f988ed185624fc499812f01f52fe632b89fb01862ce430a887d11da30ac49989f71736041438081330fe603ee5fb82af01f60c8a2a9cb6505e5146e5b8855285372e94211851a81870314061829a8f5b13843d6469b81861a6a25bc2ad096d1cae3958c250961262651d89888d8728ec371453d973e0c1c29e83cc847b002472940d5914e1b0a068c0d101aa08f25f5cdc909a9248e211892297cb0abc4614bdd973a38a42098bea975b104c6524b79860a2f4c7298b9d1c522dde718898b88261f021e0c98b07812dd603e808906ae0c2436b88f296db2ed41654ac18cc614c245ac08d116904f609e8b9c957b) (ReplayFast.packedGroup 6 0x78434e856907862f3c7ab8c1718f61ad47cb841705c628a44898794853f2e7c0938ba70cae15f40fe8f251dde384c69f87b71c3613740e688890b9e376c79a8a19173a38a45ea841312ae38c4254866f1f520f0c2248b9b1b8e0c1434e8bcf1f96305c63d86bb1db63b8c77b8f5713ca244c1718f970d7a0a7c35a42e3974e15f4128c4171346062c1d04127824e2e920f7c64b03cb229c24b4127824e28dc56e8a190c2e2dac4768b4506162582093c12716ca195c53081e5121e0cac3248a66824f195c1718b9b0aa62e740f78b9f12260b4c09384230a5e0e6c1ce85fb06860942093cb650cae154c488890f065611dc38e88a918ee3bbc7928b9d121207bc093896b0292384c69f87b71c3613740e6888917aa3b6c57e8ae7187a3cd42e784a90cde0f0c30089eb14063d5c489841311060c1469f87b71c3638a47188eef1bb6371c4b0869d179e305c7718ef717c63ca479c863308b615a433a803485c72e645ef88a716b228845b286570c4e298448189eb06560b8a33acac712b908ce6ed8d3f09fe0f4c3dc8232892f188435f868287a73bbc70984ff0d4a3d147a383d30cee272c4e284970f5619d2410ceef1c2631ac2498bdc903f3e7c33446e59e8a0e9c37247f98ad21f723fac42f111919d65ee8bbc88b726742f68b9d05a63f2c5d284ff08920d0c278845b04a2166c4458581098219d41dc47b982221b7c0d146e5973615a40d186e514110fbe329844887432e9c20b83a116220e740c683ee8bfb13fc35283d30bfa19da3dbc4dd14e111765ab888888b7116c22e47ad877216023c6c32102f914d65d284bb0a6910e621e843883af075c0cb426d826a111a065c26d01951dee617882e8d0b158434246759f2e19d2016cf45005a3d1a21cc4390a411dae5d287398afa2e9429bc18505350db64da836c8947279c29b84a28e5f323454285378a6e2082395c51d0b011a161408bed0d091a067e1856116d23f2c340471f8a3a13da35ec6011e7222c431986bc8e133ce44b98bca8da707146e346bd8cda267440f46bb8cae20aa35ac6430fba22c43c646818d0213da33ac6750bdd1a164a5851c8d0317bc28e46759f86191e7ce86468cdf3bbc31e8c8b131d13c6278866e8cd313c47da4653924219ba323c9211f6918ce79f8f508c033cf432345ff9e7a3d422ebc8b30c65173e58e89f0815302a44f845c1916627c22cdcff50bfd0f867fa83e087733fd41dc45619fee17fa299cff707c114767fb83b88a1328f44914505908a05f227cca751799123e0498ba688a72b7c39544259366173a030c01b00c110263d68ba481ab03545cc43ff916a2e7a1b2c0770b810c8603d83208113022435e433f8ca619d2025c33f00950c7e41c8ba484030804095431584f220ea152c7410d0909e626a860084d32a34547840884cf060c4744225878619120edc5690f6e1ee2093cb65091d015602a8b9b10f61c0409381a78e662ab43b88b9b10f61c040b383690df22bdc0b5c9170e3d049e5d28055173621ec3808167159a31345b28b69174e201439988d900862ab43d2877101f60da437c817d15ee2d9c0cd8b9d02371b4c0728ba509d2015c3bd814b17461584217893681f7286417f40e59732287452a405580aa2e9203ccad10961017e021835680ab01e402a805f173a19ac5d38b9b00662e7c18b820d00c603ea02fc05500f22e745cd8b990e6619ac5d38423173600cc5cf8c270666017c2028b691581017e3358ba708462e6c0198b9f184e157c0a8831707e61c0443d866304ce0ccc27481870302018c105828915ca14f418a85770ae2126c44f8533118a22ac44e88ad008a224406583590a4200f402185990612065443c8acb158e076c134805f0cca13e40d3405580f2015407280fb97361ccc3358ba709d22e6c0198b9f173a2bac19983e70afa2da42588ad1041a0fec380887b0b360da43b887a512de1dec48b814b0fe9039602a83fb00f22e6c0198b9f0cd62e9c0c082890e760fcc380887b06662e74575820d00c60bec35a80e5173600cc5cf83f30cd62e9c5ce820d00c60bec00081850e7621ec5b4849b15da21e41b4877118b903961998b9b09d232742cc836506a901565ce8b990cc601e45cd8033173e21ec19984e90cd62e9c07288db17be20242be874d0012026448e842f037e0152072cb9b11da03945cc8a1d0e0221ec03c833309d219ac5d38b6918a614644298a3d0e6611f456e859b0f5e18843b5892281cb03ec5cc8827173201bc4768b9d030a2e6c39d8663143a21ec03c833309d22da45af80bf038e11f420d8add03862f8404c81f7097e306c5a98a3d01ca1dac36240fb973606145cc866310f624444878af70835039617b810480f32e6c50c86f70cd62e9c03c8b6901f61f2c3e6811b173e2e74093820d05b20fec1f98af701c9049e5948b69104e2e6208dcb290cd212f2084c973034503ee3358ba700f22da42be88fd0212209c5cc83fb02362e7c1f98c5510f62e7435d820d024e046c04880fa824f05f4072c725173e309445a850901c9046e03c8109143216b45704109821201e40894109921e03ee5cf866b174e03ec5ce820d10f601e45b486bb07f630940fa81090296049c11288f104b62d4c5994109973e0fcc14483fe81f719ac5d380790afa2da447e8b990cc6302c4f440e587362e740fa82890d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x19523d6c4f10f7a0f843d645c78f7a1122171cf2305c63ce444540c59106195c4fd85c30882171c062826688ab27ec49786d70c160a2c22a8a4d1089035e44185c301ae11043744649925e0cac32448c5942a1ef245bc949128627b245ac7dd0b01225659587bc8e3f22c44ce871e81532994054471f9656194c38f43e3934e0f8c4ca467d8042006c13d41619e6a0582271c7dd0c66151c33e416182c218cc79c84e291173c8c445484f94362252348c09b1391155632b86090aa9034e34880d28def2e7c59c8b6b05651a9650c86f68cab1954352482f9dde20bc321836399161ffa0a2ceef16c2213a065cb9d05060514065825886b71b041b1835a890727ec226848282bb2ad40ae8196882310444ff48b38786146c2498b7686cf2e6435f8366915b13cc62046458a8e1912450cd3f05c623ec5e5431b93f6194418d81169117222c05085fc85c73bbc171488b9e462e7c27f8c490bfb3bbc2fe487f893a30d40f0471f8f7a14cc38f483b933a20ec27b484f9802322c2e2467d9e4a2f2a2bdc67d0af521165cd88011456065a2c0c99d0bda19b42b0883b0b011cae3de85330e5517c67df85f08c833cd4320484196fe09ba41dcb2b0f7a14721b1c5c306c517c67e285f087c33f0c1f045339f8614ca3decfc30f791a267ce868890733b945b845619f9615822cdcfcb0b35180664686008c83190430043c387861802321cc8d0c8520be32086428c8b1904322427984f22d0a416cbd3168517162e28b7c90571714795416197c63caa09cc16102711ad643f86b4904f058449345ef89be17ba410cb4516250d9603e8364801f005c007466f895219ba3d5cb9b0e66280c4fa8bb3069a2b1c08247819a7e135434e8bd31c6230f463a8a0f17f902ee1ce80ba8eab2e7c4fd865701921eca3a8cb9b110621944ae87b2823b04745cf472f973e2ce45c04479912627ec23c46ef83062fca133cb2904cd1b966ed80688d971d545cf861510fa041443c8ad1158e2c6448386b48d7b24340f14479973e18540ef847905651aee5cd88930e02127c32e81a30ad20e145048b9715a231b235aca110b650bce59482f286c7174c1b146a58b7a1d422a8c79f0f4615422e4cb1906310c9644985c914020c9234bcb690c6d1a165d38a3713991a0669f8b991aa621244ee467f8f0228fa1e2c0bf0e4d0e1e5d38b45146e2c841e243638d820e1c1b146778c2a2e3a33ac2791c6119a656e88ed16d61c3451e8a290d8919765db8b9a864b18241924633982218ca30bc00915dd17ce5cc8a1d0eb517be56f8b6a89470fc45ee449780a224e2240cad10d6d0c2e151830a874b35544ee42e585ca30da084c01b02110e3e07b82c886bf2e94199891a86070eec5d2416d973a38a4209816d182d0586260833306060dfc1af415d82c605740b043678c420e92025c04b03290586472816115650c2e154882c856f0d9c5d3416d9bb60c2a08ecb8b032d0306060838f174e2e740fa82b70abe2e94089895708460fe42958475140e2e6c4b088830e66320c2b2865713f6244c5af8b630a461ecc400895d0dfa062464e80230dde0474386846702da22da1e9c14907a50ade0608113157e11244768fa91a7e137470981cd0f6e22242e78e1b17aa12a43378e291c620e3c5ce84130182151c7778ddb1e6a2e947ab806b0cae286476d8fcb15fa2e6c6e38961060a1a745e78c170e5e3b8c77b82b71f2e1ad425185f317c6229c24b8ab909d90ade1fc8b530fe230a43af411d9736258444181e1056e065c3088697023a16c223bceef17ce2bf455487c115fd0e3e64f80c084df32441c7826e88b7281c0cb43d392d62b9a1d0c73315e50c2e5cd8dc7060a304a171cc6b1e510a7e305865c84672b7436542058e2625ea0e0c80d02f9049e51b893e81832e940608b990c9608d2060c127174e0b3c09381c104660a7c0608b9b16d20812060cb69174e23b450c8657173e150c1768b530d8a1c4c57086af165203020e0c233173e049c5d3854305c62e6c0938fcb1eae0f1c79a8f251a7e137470981cd0f6e0a7c72981c111122f9c33783c31c3608cc7148e31173a104c3e08c7b0c0211247d48ddb040a0c2c34e8dc6840b0a7c1198fa904090c2e76d88211e523ce431983d3133a2fb42f686730d01081644188db1aaa2e7c32b8a1913ca244c10289f51406249439983051dde384c69f87b71c3638a47188e53173a104c3e083c71db63b8c77b8fcb1eae3cd479284dd039a07044448be70cde0f0c63d86011bb6371c4b085f3156e1b9479486770cfe1f745ff85ed06150b8e4768a1915ba0bb42928b53147a24fc4b04233824e2e9c1678b9f024e2e9c50c8f350cae3c9469f84dd1c2607343db829f1ca607044448be70cde0f0c7778e1b078e3b6c1718b691eae2e7471484130a5e157c71887c105e227940a48c7b1dc624945738fcb1226180477b8be31e523ce4319899d0bda299c5cd873311b62bcc6aa823315ba112447684f10ac20a0428e85ef1f8619a47ce8f9709820c1c46b8991090221e43b6892a86173cd472981271e4a1ccc46d8af31aaa22a444d82330f2213c434242e3974e108c4ff8b9c853f0a7c5cf8127174e218c42b8fcb0afa07f47928e131a7e1edc70d84dd039a22242e78ddb1e6a2e7420989571f522b7422488ed1c522f545cd8dc712c238c4254866f060a) (q (ReplayFast.packedGroup 6 0x2e9c0bb820d16c62d7c396889b0f060edc567805f066e0ce423086a880bf2864476802715ba2534396876d0e0221ec3998b9f07e6017c50c88ed004e2b744a6872d0f060da43a58ba7061211ec30e8509075911fe2b086331075017e08285bf15a2017a22cc36908fe1f345cf8459174e0fcc23d830907fd11fe5cd8027173e11645d3836907e61ccc43d8869122e11f639283fe88f71a9436b854888b3009c235887b1735111e32b84bc888b1f2c3e684bc85ab229c5da887f16350b1e5cd8733114e2ed4380887b17760b1c22388ff032d0b1e052895d10fe049451e818884072b7445385df132e31cc3318275129e2f4430e815f0405097e39988a716d908d62d987b50d6908264748ba483af1cac5d241bf97361c044498367093e2112013c0270cd505de5cc86630469033636481d6811f28742ef8add11da2ca44ac408997362b1c3d1859e808328842ef869310ba238c33082c704662f5a013c0cd174a009c2198b9c804f2e6c5d38b9d041203340bb8ba501120da4004857d07e61ccc43d8701090a28740138a3d082e010412f839d037e023c16a809916a629cc23e847f14d61dcc351830915da21e212fcadf174e10bc20b8a3d02ee287402a8733114e2ed4380887b06d215f43318461111a066431a88bd0bc2077c27c847d08b229b431384fb032d01065d38ba5004e105c51e8485019a2e741048009088a05dc02a873310fe287448c88a7176a1c041b48663033218d42f0829d008211f422c84d70f46189c366819702fa239458788c71342097c33281690b0d111623081bf01322f7a013c17700aa2e945d3857d011203342428b9d041228a42228a1d0e66229c5da83330cc6066431a80270bc2220423e845910fe189c36681970dae2912222c44503162c42222c1770e6612145d38089174a15f443d844511822874331867b01a90b560cd81bf013211ec16a4485973a03345d2808906da11e2044cb9b0e66015456e81770bbe02241708a21114e198c63986a511da2ca457b894f0c3210040af848488f32e9c1068461041215f41a580170ead0db60298634844f2e9c5d2857d082e268c1de839b111905de1b48b99019a2e9c5d28227173a0834046854306960e6c0bb431f9736371c524422780aa2b7450c822714322e9c5d2857d016603344be8b9d04120b4c1068563054e0a843fa83be844f0e0411d884b189a215c43088631652073c07185cd173629dc0f0822716720abc4cc40cd9736033456e41258e66229c5da83690d9a200409e8c63053903360928ba5066601541b48b9f0e662ce45ce8ba70da201ac50c8917063e2e6445385df0d422b141618bbb12320a74594872112d208ec41980430dce033218fc3690da2245c50c870110f61ccc59c820905a60c7c42b8851075212f449a8943039e1874071849d01320a545fb89d512f50c7e50c873303c229dc1578bd1052311a41b0831d0f2e2cfc5a688b70f460ad2113c19710022c5a092cba5174e241c211857d024a2e7c3998b39044e244c6414227831211e2092ca19173a2e9c483855f063e1c0402a8733173e2ce45d2857d041204945cf8227051b215c2b2422780aa2e743998907174a2e9c1698a190abe08242be84230a562e7c59c8a77044e0a4412c80990e360db40f1879d10020abc3098b36824b2e64146890b0cc6229c3508997099a1ea459481250db5241e380887b173e2ce45d38b9d041201541b486d1122e1a94476823502fa2bdc16981cf01c6026414a89d504ae2d4c3624749837a1fb42c0431f974e2e942be8b9d056e1c0443d8b9f16722e9c5d2857d173a082402a83690da2245c11a86a511da05f457b81cf01c6208404c829513aa1b12146cb9912162f7c4cb8913090e0a3418f42c38f421d22081ce29173a0b0c4c5404f820600f41c2804e8bfb14743de8bed09fe31842fe447988f22e7a384c51d0b8d17fe7cb8580823f3c8c28d87ff1e462e7c3ee85ff0e12047a47dc0231f5120de5d28c0109c6241a405cf350d8110ce5d38423184d023e5cc8a1d033606fc04784328fa72e9c10489568def2e645108c6e8de32e9c2a181fd163d16065d28fa908921602370cf250d810d9612486c082330d9421940ad823202b2360c98f0d811a162ef8232858728b46ed8b9b1b8e0c146228bc4850b2e9c1428a6105850ba61748ba48a47244c4f2445588aa2e9a142c285174d1156591868485670acc4818b9e85871f4c16142b388aa1bc4152cba506662e6c449857d173e27ec30a8b39140e117c380852314460acc400870d0b5220dc37b8adf0dc22b6c56a85151596077c15280aa8def2e7c4fd8b39174a2e6c30a82b31016224c2be88fb174a0ccc5cf8615099a29343dd86f691f71ccc0ef46f191f62e7a22acb9b0e661a945cd8b9f13f62b744768a190c2a224c06986f117362b745cf89fb16721ecc55285230e1a115440346f1973e27ec30a872f1672281c22f87b30e022a94291880113421c342d487e5181e1b5c0be87790de124863868aa50f3a287a45ac95f0061221e38989888823104461487948d8306f428d88b48b2f221c36685e90b2d15ee5cc86c10c12189c2bd4909931e124c5ca49078c821602481cc9f174d23fe1498a2891f72e6c2e188fe91d3105c4d1472b89e21caa46bceef18b620ba445cfa9112919f633e8c7c8e332d9438c465593f6) (ReplayFast.packedGroup 6 0x1c045148759073a0e6c7ab85fb111a268c25688431f2e0c642de86d7173a2efc1db8b99181603bc31387e511ca2bc44908470876f34fc6e3869d17360c1426a84dd167a20b45ca8e29173a197476d8449174a131c27284d905a62f0c1bd87cd18150dee69f84dd09aa2cf434e882d0b9e09244c78413174a137c7d48f350a9635540348527157a20dc2798a1306f20dec357823d16110eae4498ba50c2a18fc33b83ab15d90ece0508690875b3e5c3fe83b686df3e5c7778c7b0fba26743ff8bcb1e7213fc32383ef0ac21c240924359907230f427988ad063f190431983fe858706f402f404d878e01320b2c27302c90ad62a58c008503152c321413b8aee139409d42359bb60c7a0aec5330be20a02091cba70f9e2d9447e8123148d013602683ad174d048e33388dc80bf146c161404d809a2da42b2805f009a2e945b4802708b213045cf8953051206741ac404d82462e9422c84c1173a0eb4199840f0412164456f836f046a2ce421f805f082e13045cd870110f61ccc19983ab07620ecc1cd8953181223bc576820b009a16645cb8879011228a42258aa714c6293c3d0879f02ba1d8441f82b486df2e9422c84c102462e7c183836e85871ffc3ee8bcb133a3ce41614459804e015422c8b9b10f62b8c3e587cd0bbe2b7413381ef07222ca446f445988ba11645cd435997360d6222ec0551736048c7cb845d16721c0443d873306d215946268c2b15ba1b4430a8961125e24d44a18b2915ee1fcc47a861d17ed11760138e5300aa376c6e3824717360c142d7845d17ce3b6c6aa8103188a2e741d68f350bf2263c5cf8f251166146c7ab88b1089211f45cf8b9d075a264a23ecfa90cda15840fa81250cd2258428e8569118908d65cd870110f61ccc5cf8b390c2a258411a82af03be2e5c3468a5e88b72e6c3998dc71bb631146aa8ac512c207bc22d447b974a14642d1833908c10b0e27f82c286eb286432b8ba1121e256a091c0271736048c2358b9c858f09cc79c81658cda319c163412386ea2d7c5b4805f173e23b421f86a515ba0da43358b9d14320e745d28b9b0e66048c0fb87cd15ee255c3348b290e4a1d4c11d8345167e28a40b28461069a136c266810482473bbc76d80271ca601546ed8dc7048e2e6c18285af08ba2f9c57e85f9131e2e945cf870110f61ccc1ba8b5f189a2da402f88ed087e2b743358b9d14323d5c1cd872d15c6226c6aa81030ffe11ec5ce812288f7258423d8f970982105c23e89531226104223ec30707e615144cd820b149e28a449f447b9f5223b42248b9d1e4a2e7c1c18ab9175607d459f866916e510461058a2908210e0676d8c410c663ce44ce85ed0cda15842fe812486eb009c50c8369070211f45cd887b0e6623b43528add06d228642b3868f10ea199c1ba847b04ea1b5c1a287830eda05940828ac7159629640b8880680bf017c5ce443f96c6213a161c5ed17da13c416143ff916226741dbc66d058f2cac161c5610585017e02f8ba485871ef4140c51d024b13dc5b4828080bf009c02f8b9b10f60edc0898125174e105c29f852c824b04945cd42bb931e2f9c22e412587fe2da402f80271eae015415d8f230bf23b6c79a8701070e19ac2248f970a8e394c6e38247120a11745f3898f037a22c41618a3d08460a4c7d4866d0ac213dc28e87bd165626743ee851b020635545dd81248587394c6e38247120a11745f38f350cd6151c160899d0fba146c0818d550e66286456e88a70bbe0b1c1618bbb087d11ae380887b0da216b41b48b3915ba1a94476817d15ee2d9c30681cf052a22ac0fa809910b6095c42a825a87331f744ce8b2b0ce615841408708858f21ec39988a70cc6106c44f8c7e85772e941cc833300be009c02a8b9b0e6621ec1db8ba705762e64453866315c6227c0fb83bd143a0b1a15dc027173621ec1db83ff16d22e9c106839906660fcc235842f08620aea235cb9b004e21ec1db83ff174e150c2d343ff87fe111402f85ac87ff009c5cd805f10f6159c2d643b796ca11aa1cccba500be1b441cc86a515ed0e66013805f07322da45b28ba717361c04297887b0e66289c45586d106d22ce45d38add10f623b4352817d06e607d430681cf16a60a5404c8baf15610e66013805f17361ccc1b486d1122e1a94654405f974a017a1c1cc3d17961904319871e80bf2e6c013805f16d20da41acc3b708f9017e0138055173e0fcc33583bd10f61ccc2fc8edb1ca6371c123890516ae22245f3898f08fe28f41cc8b9f07e6017c199866b174e11fc218842f041a0aee47b8461006e0aec24c838306b10e665cc8d53114e2b8c5da8f571e6a3c9401380551ca6040c28d8ddb1b8e31147cb8ba7116622c416083ff0fd2267418487dd12c615a21c1c383174e0fcc1b980ff011a15742ac8399020e25fa23fcb9f0cd6321a22ccb6908b21f2c23ec7cd088d11660138b69076f1ccc15f43ad804e313a02fcba51736009c22c8c4d00aa1a945b48b6506d2017c594861d121e2bdc7ab844915ba17e476d8ddb1ca621ec5718d5516ba1dec5f3898f1dde376c5ae877b17ce2bf45cf83bd1f2e2e9c79281030ffe31ec32088b1190a2e9c7928a3d08462dac7d4888f0cda2f2c23f405f88b22d945d38b9f0d4a0fcc5cd805f15ee11f202fca19004e0154476834508b22da45cf8b65189a27b40b28add129a))) (q (q (ReplayFast.packedGroup 6 0x1aec0a086cd1c522e5476d87e909523cd453786c108321b92152cabf173a38a40ba8ddb11b606fc18288bf0cba1aec1288c2707b22e540348edb1f2e3cd47d4836482eb0b145cd8ba50e020ccc032885f05122e9455f8b9b10fa0094162833309d21adc0ba8c9d0f9a2a5c41e87af0dae30ea130cb99114e17ca0dfcb990c96100a012cb9b174a0ccc6268b5f16c600945cf861513f6295c5cd8733173e19544fd861511261c043978b3908be2bdc3f9828b0aa21b2a0d0c0a3014211c461f417394721b5c08ccaf7099502265cd8325023100965cd8ba50e0202246268b6511262da439981bf174a0ccc5b482c5004a08247cb84051f5202247298b9b1a7e13746e384d5167a22245f38b8d16ca2e7432e8edb131e1ccc35d836908921c04449849f1c520c145b18b5f189a152c0fa84131e6a098405081a1014605cc2538d550cea1f0455e8643054a133426388c1020a20f458c879f0f460d0430e86d702fa120c792851b0fba059479c88ad09d6376c50c8b290e4a0b6416f85631066032c1aa42a58a962e9479a8edb082634fc6e386750f822af43218333058a08247cb84051f5211245cd85a309d2376c2758f5706b60d645a98f2506d60dca130c08917362e745d28b65058a07d41998b69004a0824202870111261ccc24f8b5f189a1b3413084cd020a211447282a5147a15d4351841f167e1fa452d8769102222ac3b78c1a854b2e6c39982c5174a1c04449849f108a239436681f516d20ccc4408539145217a451c82a484c30b145cd8ba50e02224c399849f06662e7436681f5080a19742d1830b095a2b7c2f78603085e10c454c819716a61c6c00288b911e20034130826308a20a0c1ca41bf9732287457187cd061e1334260883d037e1b5c3f486da861f2e6c3998b99143a0d9c449865d0e02127c18741c19736180c480879d11d60702187cba5173a0b140fa895711262b8c3e683690e021fa43f2802912420c3c0cb84170916023a1b5c3b1075500965d2802509823e5c1628b9b0e02022439984cd107a224c1998b6916ca2e744ae84990976131c7298d3f09ba371c26a8b3d11122f9c5c6865d1db6263c35d8449093e38a41828b63189a152c0fa854313a62efc29c8a290a4a3ea479a855d073a0e6c5e188471bb61a745bc8abd0c860d6c2758d5515c605cc3e686d70c0500965b4808916ca313418582c5174a0ccc3dd8fa91ca62e6c69f84dd1b8e135459e888917ce2e345ce865d1db6263c39986bb06d211243808893093e38a41828b630a963cd401280a10146129c1bf842f082e3e5c0b98d5507e22de455e864306d6376c27584f306b62d4c45c8f57033218741c1817d0d723c921bfcb9d058a07d45b48539145228643b186ae804b2e6c5ce8ba5058a07d419987bb0cba1ccc3808893093e0c3c1f58b5318e222e4012892906fe0e1422888f10e362b7428443eb9736224c399849f0d9a23b448043af9f5234fc6e384d509ba2e344c7851b044a22c43368561024a14741bcc7bd16562674610436b974a3cd40318b07073a3c947ab851b17f505ce3078b9b11262b8c35f86210e861f940b985b7138e1eaa1adcf351db613cc60084e302ca3ce45e5841d1e490c3e5d28333096a28a42f7860286172e6c32e87330e02224c24f8028858f2f2c1634029974a0ccc51e84b5058a2e7451c87bb03ea28a449788ed14320de41b586690d5e1b1436b8b670fe224a40cb80990e3603bc4558029000a247a152cb9b11261ccc24f8105107a21145b388e50eca2a4a044c2b301122e643268a1d06ce2d945cd870107fe224c5b482c5174a0ccc12882a5099a0c642de85c30d9a1a8c20f87e90fde302c4908197118e1de4443817c854b0b145b483ff16ca02245cc864d143a0d9c5d281fd173a255c0a08d3f1b8e2c145cd830509aa137459e882d172a38a479a833304a23e5c32e8edb0b9e09244248d530e02224c25685a309d217bc6ed8069054a027c2e1886506b615ec1d787310e6a0c244ec8504854b3ea42248ba50ad2065c1498f570dc105062a18b9b0e0207f44498ba50fce06340c5849f051222e436689cf16a624040cd860311d61c343ce8921101a1f943f54089858a2e6c44980c90cba2d945cd870107fe224c5b482c5174a022426683191632170c1bd8141017b2d4c45c80bd006105061628ba5028210bc218895f0062118422c4141974a0ccc5b482c5080a0f9c2f7860303422e745b482c50eb20e6c22e81fd174a2efc16982a50456274418585ab07fa0fac18083a70282043c0ca42a583fa2da439b4089858a150c5b28b9b0e020ffc0fe889316d22e941778b5301722cfc5a68c71117210bc2188b9d001a063405e803105a615ac4b0847b16321ccc10f8c1916be2b7c044887904ae1c6c1878a5b013214244df82c881932e7c152861513f6195c064430b974a139419989d106160fac1ae445d916a2c421bdc18d0932062c58642ef858a2e9419987bb08ba12b42d185ef08fa34fc26e8dc709aa2cf45cd8305174a13a46ed869d105a0b14218842f12be0ccc1288f971eae197476d84491126028c30784a7173a02ec1698461006238a45ca837b0d7e195c177447d92c2180a22ecba5058a150c0fe818d03160a244e7845981762e72225c7ff106d09465d2825087ff0b140fe8b9b11262da45d28333147a2c0c3a68ddb0566) (ReplayFast.packedGroup 6 0x30f45bd8b5506c505d6313832e80832ca4020405580aa00920b9c1c50d3505965108b65088611b209ecad7158e06a2099ce13092609ba094ce1316ba073451688891bb62e6c6e38305188a210208ec22311e10466366890111d61c145cd8883038104165cf89fb01470284051811c81a71b443998205018902fe0128e131a7e028c0f784a7074901a65ce81f50d9a065c6068102806b2e6451283b2804b00d45cf8025174e2d941424025806a2e7c30a8b390e5e009456e86a511da21f43aa8af706d21bfc3868b9d154a04cc14a86ef159e07d404c8abf12da1af2029c973094224fc5a9844e806b195c5cd802515ba00d45d38b450d4a286447684550fa21f9448789210ea500d65ce80350232014c012866b020a0942029c03517361c04012889302322b7450c88ed173a014c30a89fb01a60094368854303fa1a9450c8ba506d219ac57b817d12ae132c33481970ebe0a4c05c4053973600d408c865d1db634fc26e8dc709aa2cf42e7830500a6376c34e882d04923c947cb81fd004a28644768eef174a1ccc1b4866b12c205dc5ce895705a6104c7148b95121219a479a820315fa15a46aa81bd0f021f747ab802880a700d45cd8119004a2e9429b8b9d05a207f4334818515ba28644768961017e2fe40298197129a087c0ab856300d1048e447844a82332e945b4857d0b262e9c51b4103953217a451a405391262864029858f13720e3a029c09b014207f40048ba5030a28644c682a1043e23b4029806916a61fc2029cba5004a14dc05f8a1911da253427c805280d324444878af704b225b438d80990d8615540be4053974a07f40048185143214dc05f898d054208ac007866b0a86087c116889311da1c9c19f851900a62e940c28a1911da14dc05f87270a3207f4004898d0542087c1ce850d13ca0a241d482ad08f625b443188c101322c6424b832680a70bb41e78b530252096c04c855506ee26a43748af702fa1bcc2104035806a2da4029403597362e740918025006a3c94235403597362e7421f8c4f0246224c0128a1911da2e9401a84c1060e04141b480690c1e18743f8826b16522cfc36a87ab13d901a65cd889302461c04399849f07b2394c69f8dc709aa2e7462780351e6a137459e888917ce173c012866f078e3b6c0348ddb0d3a22cc5bc8f5715ba3bbc15b8102820b2e941de839b082e2b74476891306721042081cfa9011225745278b6a8113223c2b4805e80d32e9420b8a1913de01a201acd3f09ba371c26a8b3d0b9e2e6c44480251ca62f9c3378893174a048c3808733093e38a45ce8c4f060a3bbc7cb84490cba3b6c57e80891bb61a745bc87ff18ea190401a80a103de15a46aa88a10c6630440b28fa9086d00d60128eef1ca62e6c69f84dd1b8e135459e888917ce197476d8afd0112376c34e8b790ffe173c3378c750c823e5c4498ba502461c04399849f1c522e7421f8c4f060a2b7436681030bbe3554450863304e60464011895703ee20243b48b5f11361e0c3b68807020a2cfc5638bab006a3d5c79a836e823311247cb8c4f1f5219b42b081250a3a1ef45958f571339040e2248f970e021ccc21f8c4f004a2b7435288ed061a24ac24e8ba116ce223c248819716be226c7ab815912ce0e0c47d86648113009435283691736224c09187010e66127c5ce8c4f15ba0224186826702322e6c3998123004a2b743528a1911da2e94186894d16ce244c3c287710a1212040824089974a02fc62881f712ad01a65d2891b066e0ce4105841711da30244ab83c5123900a64ab8580804b0094014860f173e26e44fd845e804b040c0148025058a2e941998b9b011210fc5ce866b06d2094403486570c3a21f44fd8655035a11340b9813d02f901a63e98f251f5200a45cd82eb1db634fc26e8dc709aa2cf42e7809b0142028c044888904920c1443e80090e66195c13082c5173a02ec03482c5174a0ccc27480650e9a061421785a3187205fa034cddb0d3a2e547ab8e290ad2129c5d28333089219ac1288f971e6a1b040348d5503c9050661e8bcb063d040e01282c5174a15f432b86790f9a1f2c01284bc80530b145d280290afa0226012865700a719e42224029973600940298029004a1592029cb9f0caa0acc1ba4029804a2e6c399887d0cae2e74162802900a6202451481410176022400482c517362e94380887d066601940ba8185085e10642e4817e8113376c7ab8ba50e02127c199866b0eb2255c1288bbf07363e5c44685fb095a210c0ef883d0c060edc36b4053804a2e6c399887d0cae2e740a0802905a60b1405d8809174a1c0424f8333147a10bc218842308c2223402989390ad619ac3668b190632230442982ef15be2d4c54c871b183100a6162865710fa00945cd8733173a20245d28701093e0f6479283331ca619e4574853110d61f2c3e689571aaa022435d86cd1db600a40ba87850f1609e2014c103005234fc6e384d509ba394c59e888917ce2e945ce8957082e3e5c7ab83ae805328a40e086d7107a2b440144279947a2a620a0c0251732276c5cc88491b8e34fc26e84d5167a354c13c8b050b9e2e6c32b887d004a0b145d283331e4a3d5c1528f571e4a2e644248dc71a7e137426a8b3d1aa609e458282c517362e9438085cf10fa00941998a3d082e108c7cb8fa9089219ac46d81bf173a0c1439983110cba)) (q (ReplayFast.packedGroup 6 0x31345cd88830066000406b8011002a11845b48abf16ca041456f84df173a07d479a805110ae07843d984750172011c50289df030501467d480251c26371c1238d3f09aa2cf444485cf17362e7c01983051bb61a745bf826f09522afc441854b13f6151c7918e5316f23d5c31c81bd00a22e7c2a38f2316a620842958f9717ba11d445888390f661f7c1d6405180a2045c220860b0ce226d418d88b7093901465cf805080db32743a8847500b62e7c5cd8883193a282420e405b96a60b3c295405191da30ac55887131651011e56f8ab111ca2b7c3cb8801173500d63ee87ff058d00a65d2857d00da03040fe8b9d040a195c01a82d711da2864014891306720ab46158461001e052c5cf821904b628a448a40299e6a3bbc03680251c2634fc26e81cd11122e742098e29006a2e942be8dc709aa1ddc64880c1030a07f432b8b831db62bf402d85cf0cde0b5c50c8f57001214dc48d8f9700de014402385a51632024451e8029173a23b47818021069211442298103154a014a014c08b147a15f45ce891b1f2e14dc7d481850a6a3cd40128e131a7e13740e68889082638a46e384d50eee32440fe865717063b6c57e8205112e0b5c47684491eae20dc3ff8c17016e15f45ce8b9b12363e5c0fe8205112e061432b82d71eae15742738723089e214c0ca877f000a190c01487dd187a3c944fd86d10156042c06b8196816f0f8c05b864301fa00a446187dd187a3c944c388d0816f15f45cd85371e6a07f410282a91b8e06140128e131a7e3d5c5e183e313ba190c6aa80290fba30f479280b71905024658c80c10afa2e6c48d8f970a6e3cd477780251c2634fc26e81cd11122e742098e291b8e13543bb8c91030a07f432b8b831db62bf42e7866f040a0a8c154889711da28647ab8bbf1086220428c86b709ce2d6c1a9834f0a2e022c2a18a2908d226943f88ab107b6026438d8713065a096c48f87950436001448783cb018a065a037c06d01822e942be8035173a246c7cb81850a6a14dc79a8eef004a384c69f84dd039a22242098e291b8e13543bb8c9103fa195c5c18edb15fa016c2e7866f040a0a8c15482d711da28647ab8461177e220428c806f09ce305c28b8bc313ba35540458a290eae2694077819d0d5609d2045cb9f1e46151c3a4406f88c23cd42248f571f5201bc5a98a290e46113c5cf8f2315ce151c161406f9f521ffc5ce8461177e3cd457e8f57134a2ac404c84870e36157412d8517043a086460089cf0d4e18041448b9f1e46151c02f405b806a01b406082d703fa2e741a1803914c22e94505857d040a195c50c832b18b2327c5b28475173e07fc19d8b2700b601b45d2857d018214dc5a28a37030a23b450c8035033e011c048893e80b7016c18081d501160f2c252821b12d9016e0ca805b0a2201ba048c4611101022e5cf830103aa0f52037cb9f01160f941e8406d974a00d45cd806d173e2e741a5828d1e463cd45cf8547004e384c3df80a914ca22245ce84131c52371c12389050eee324433781bd085e01bc2178b9d05a62e7c50c87bf0e6607f42be89b90ac62b745e88b2711da10fc234852b01e22cfc23a85b1051e1e5a037ceef173e01ac76d8afd1b8e091c48287770a8e286479a87331e460c140fe857d1eae2b740f084ed14ee223c4da875f187a158c59388210fba17fc5cf85471dde01ac76d8afd1e4630f43ee8f57133a17b420982b70a560dbc23a8c17179e2b7422d406d80de009c0fe82a70aae02342a18035174a0fcc01b803d08c22e741a5845107360bec17a806d07ad01be013808d006a02cc153879b174a0fcc06c8299060201bc01a83f3004e150c04682a70f360a641808ba500ea0f5c1cd834b173901be1e38354806b01bc01a891100f605945cc406f91a62e745cc85df174a01bc2118a210afa0244090852f07362234453857f0c4e05f418683f5110104865cf89fb11a602445cc8a210bbe27b459488a714a902465cd803501221c645cc406f80de00d206fc2a70c2d01be505806f173217544768a2115ba21740f4894f0cc22ca406f8af880df2d144768a37173228842ef890103d21b343308b24806b354c5ae8b99174a3d5c01a8b9f1e4605dc02a8e13039a173c224806f084610bc21884171f523e5c090864d13f61b4c2a383dd11123b6c1248b9d1c52104c3bb8dc719221a0460b880a824315f41538465024101be5d28b99144200d45cf81770e72198c0c2857d0a322b7c0378177174a15f400482a702432bbc5ce406f969625c44fd806f122227bc4fb884b10c22d7c5cd844d053e2ca436b8120806b05dc6a98b5d173228845d2857d1dde3d5c02a8e1303fa07342e785df173a38a444484130fa6371c7d48f35038a05cc2248c7305fe081433487770cde244c76d82a7044e2bf432b8681006a3e5c60b8122818300940604205830a21b2101cc55097907de217888d1179079651e842315ba2daa0c4c18912b9077e3668801032e1c344bb418397360e7c389870d03060abc22f860b02fa24b43b3880c839311d43a8413396fe04ca0a7cb9d0abe0522097c2b7173902de4418ba5082e28f40fe88ed144a053c5ce82d10c962ea43668be9038201a4284812f01562f445638acb0a2a227405b41c192262b7c49888530391041604d8104835b08d460b4173973a104c7148e1316ba073444481728353) (ReplayFast.packedGroup 6 0xb3c09680d383920592067c897054e106a043c0551c2622245324067973a021c333811300ce27ec09f4067813a246c2c88adf00cd021e0678667010d033e5cc862717bd021e552809d11da2b743868acf00ce07d416c819b174a00941fd84610dfa2a9405280a111da077c47882570386052c0e588c3055a01e428c85791191019e05280a111da1c345ce843f00ce199c5d2843f0142016c59f882115c223244f989f90f4e0cc44998b9b027a2b22033caa500b60e1c56781f517361bf440083610e6613b424e81df121a230c4d98087158e04f42bc893300cd021e59f8171110a2b2c5af837080b71c344768aa50d8a008c4034025870e00364fd80670cae00340608add116e24d401281051736034c3998049893a2fda012c00d02261b444fd856500ce244c0608935004a2e740fa86691736195c4fd88ed01a60abc5fb83230c2203dc34c40258cae27ec5d284df0846103c0968b9b01ae03bc5fb8b9d040a026a006c9fb00ce244c2b286570da22e94089891b001a138421183f7025a061c5cd80d701de0abc2348b5300b606945c9400d93f62e940898b071dde019c489891b0aca2d8c5af806b1db6195c3688a19004a384c47682851a7e151c5ce8e29023a104c15582491736371c06b888309aa11343bb8c91131e2bf4006804916a6158c3f88a051302261437e80ce809300945d28f351c2634fc26a877703ea104c7d4891312363e5c7ab88ed089207dc0d28087147a061c02480291ca61f0441788b10cda08d43de8b2b133a1f7413781451e0a008433e893108a22c1416c8102801b01ac76d8285004a34fc4fd8ba502262c1c08e8249173a104c7148e131b8e13543bb8c91131e2e6c32b856516be2d8c441844d0da2035c15581f51f52019c489891b1f2e23b42a381050552394c0c28aef001a00a416881c1153217a4081871b097e087401f820a855701ac76d89fb174a044c5838eef0012394c0128d3f023a2f9c57e82850c0e263c5ce81f5082638a47d480671226246c7cb86570da228647ab8e130892151c5cd8dc701ae13543bb87c105523cd441788b10cda08d43de8b2b133a1f7413781450042006c33e8a1308a22c2c4b68b530cd202fc50242a99a7e04747ab84491e4611dc11288b10cda08d41bc42039226080a0a0cf2502810a963368895046909be60081a90ffe3c940198eee8207040c5ce4047867a011a06bcb9b01ad075e5d287ad00fe075a00ac011002e0052116c26f045a0f8211ac26f046a166a150c4b316d2148c2584295974a01fc360421f97a2087a05fc0a1017d028e25c8ba48137026c0514281850220ba149c07f16210a3605280a1013a211209dc2dd027507ee03f86f0833f0c0c0cf41d3884601fc613412d96d20bda047c1f500fe2efa013c02712e9021e1ce807f0d6501f6013808680f72eec03bcba51222023c56e85db00fa01dc03d865f114e1cfc3568721053a2a0453d8a8b025a0a3455d412d825a0ccc375412d825a27f42a7412d8bb628940e9408f8bb62b7439f88a7025a01dc03d808f0f9207ea146c745173504ce709813284df09bc0924027804e0092142c2791a7e13742e74279804a384c69f84dd039909be1dc807f0a39016e03f805a80db01fc03640c580fe0312097c07f025d09ae03f839884a301fc128415d80fe0572133c07f06dd017e03f805e828301fc0a0408980fe0222130c07f06b1096e03f838084b301fc23c423580fe1582116c07f0a65089e03f82b6844701fc247421f964e2e9a10dc07f12ad086603f82c0841701fc176420580fe274a0ffc07f068d07e603f8b1e83ef01fc1df41f180fe0fe20f4c07f0ead075603f89ce834b01fc45c419f86522e9a0c1c07f05f1059603f852a82c71f8c5d3413180fe1492093c7e1174d048e5cf89fb12c20e8a090c247039a222208ec4dd185e22243db81cd00aa384a08cc0a1014a2a6a085c8ad17b901fe03f8ba481173cd42a38bc880ff2e74045865716ca2e6c39983ed00fe12f202cc1f500b211bc5cd406f898201ba045c08b193e2e7a045c10b173202ec0148a1901162d1436e810b17322e6c05d833311da28343f88a37023a058c56f811901e504760458b4511da2584093411983ee3272085c08b173628dc50e8b450c9a2d94453896107da1c7457d87e302321fc40d088eb0bb2294a045cb9b0216327c5cf852f073a022c55583330846137c2fd410b96ca2afc32b807f086a0bca026c04d004902464da89b7012103f632d8a5502f9022e5b28a610aa6243c1958abf01fa154c487810b01162e6a07ecb990a52327c00480fc822f12240b7410b973607f4014819b16522e741698a43055501be29f802700de021c49e8bf480832e64205804081fb2e7c5ef8099010a00a2079cb9b0e6603c64b0884481df008c05540c5974e2e740fa811d0a5502e6010801b012900d62a38f35048e015470981cd0b9e22245f3866f037a2e742098e291dde2e9c5cc8d530c4e071422b877713061f0423b8517006902de0f88130812303cc1c8408b91061922037c2a7087610f417e81f9185a05ea00acb9f05120692006c18516d228f451b8a39147614645d384e9005200340098015033630142478b29186501b65d382510fa63e5c7d4880a80a3066c5944047973e0e1c008801508c22e7c4fd8b9b00022da45b28c4d157e035c0368b9f13f6)))) (q (q (ReplayFast.packedGroup 6 0x9e45cd8d3f1722220c026888917ce1ccc5d283bb1ca6371c18281330d3a376c0c28419141200cc5cf84e9160a0b5c4b0823d0b3a0ccc3a7876b147a012c5d2833317360eec0268e1304f234fc5c8888917ce394c6e3830502661a746ed84e90e9e10bc0328033173e1ccc4538b05047a287457f81a119221dd43bb80a31c4e2c6405d817e8097180c0cb8b53000a113c4b5804b034900265d2804d001201a42be80af001201a406f88a7174a1efc4ed8b4b10c20a7c5cd8b290815037e004806901632e945cf80b101af2e74061c0bb032102c60268ba50afa02be6a980819b8e07147098b9d1c52104c06f8777035901a65ce88a71ca600245d2804d1c26177c0f78b9b1b8e25841dd892f048e01a404081c5120a354c01980af0162108c2af84e101ad02c616c8ba5006607d40298add11da066c04b81190dae165a057c1c51aa607d45d2821b0186014a034c2470bbe01340fa8a1d174a384c5cf8015043619a456e88ed052e1b340408197038a24140618d5307f60b640bd806501ed00260048d3f143a2e940268e1311da0a5c5ce84131c5202c405780e917221ddc60b81ef004a00345cf804d03ea19a471488ed15ba2e94709818505a2371c4b08681017600a43a68065147a10bc172806881d301347098e5301022e42057cd3f174a0134709857d015d02c65ce804d03ea00345cf8d3f174a384c0e9821b015f394c1dd8beb010100265ce80f50012229c0268e13047a02040fa85df143a2e9456e88ed052e07bc3698d53015e03a407680b108c22e6c6e38961023204fc12386cd032e24142ad80f70066005442340f783ea287413b8157079229a460d40f5809a384c11e808101e9028605080f683532e6450e8366822f1a9456e88ed0851028e5cd888310f10186030806b9eae3e5c08b405582763d5c0518f9703520c140268e1316fe01ac02a41a980c2045e458812d011e2672051c333009a03fc29f8417127a028c1418117087208da0d1c4230259067e5ee82608327394c6e38d55038a013470980808213138c08487dc83230d2c008825883072fb433985c7046901ae28d806b1db505b602684131c2632443bb897882cb01347098f570102053c2508266806b13fc01a405f9dde017a0aec8210225051639982d48283384c600867d0b89041e5d284c1082e14fc01983330e66236c4538b6911962ed40b28adf17762d4c43f82ca81e727ec5d284c1082e14fc5b4816517762d4c42c88cb12361c0c56f80f281ef029437e81de81e721fc12f40c5903e3e5c22483ef018903be0de8be700bd0316344815c816f04e405b405d8a860172047c5471841021e28d822480ff3cd407b407598021912033caa1165a26dc59f826d035501862a3822480b3006c0f8812c80a70fec2308020805f157c29f893d098207d407f816f016e08dc478843d08ce00bc1ab852105d2016401b8075071606441c6826503262ec408381ed059a0ac40f582e6806b194c09e4021973600844f78c82804301340fa800d14322abc76d8eef0dda394c0438be715fa003c79a8e131b8e008402681f5001a28645578edb1dde1bb4729808717ce2bf470984131c52175c3378f9711da151c0078f35011e3d5c56f8bf1006a2dd40e281e91aaa354c4418c811e460c8416c81bd116204b402989fb00ce182c31384010b6a0abc2e18b6e80a727dc36b899d0156014c3f640218a321d040c380ef03d2020479181a9004100d62738eef0dda394c5f38afd009a384c2098e290bae19bc7cb80ff03ea02043bb87ff11ae22c4096899d0fba300423b851700c23c8c1588556801f28645578edb033a09f40a5800f0302147c28c8adf09ce23b401a89f7190500d622486d11f523e5c6e3800d01fe07d404786ed1ca6286401a8b530ac61fc44da80f2806b07dc0628f2317321e3403f8034827b3e5c32387bd045904764ce82730259006e7d4804d082615f47298f5716d2384c71485d702262e7c79a8a19027a34fc22480c10cae1a5c08e8edb17ce19bc00d813d01eb34fc5c8401b8102006c7cb84c1060e148c5cd88830e660e843b8887901ea264209ec13d022615c42bb8f5716d218dc76d8141009a00545cf83f30a86130418389530c7605ec0ce80b7122e080c0b741418892013470984131c52175c6e38247039a22242be8e5317ce19bc5cd8f351f522da47cb813f00373bbc57e8f2518f61ffc05681411162006c4b981a304d504fe7298e13010207140cf8d54827b28645b4890f128d04b67d48f9708920a92082c5df114e0a72081c05f089103f607e8b9881f3300427140f78c8618042a38c06815b3c9479a83c281032e747148bac80ab2e747148493179e104c60b403f982e2352012cb9b1b8e091c48283051bb61a745bf816c80433d5c79a85470fba267402a8f571e6a151c012854d131e235c2f28b9d0432023c0fa80ff14323bbc47680210a7e20841138877030611a43f88fa9010200fc2ae89bb015a017c1c9839701f102b6246849501f2098c0564021973a07d47cb826708920e4c1cb80210036194c16d8451046a224444540ef804a01ac76d854d1ca6021c5f3898f0a8e3d5c6e381c51aaa2e744fd890310b215940fa891b025a07a47cb828d1e46026c0de888f116230f43ee899d0892194c11a87bd16563ea42af80d79736229c5d28b9f022627ec39983a110b2) (q (ReplayFast.packedGroup 6 0x22b41a840359bb6009469f8dc70d3a2e6c18283c71db600240268e1314ca1edc4448e5317ce2af4054824905763d5c0068f25173a38a45ee851b115a104c279802f0c663cd44ce85ed1e72013c01a4061804a2e940fe857d0316063402c85430512075422c4059801a2e7a027c0371aaa009469f8ddb078e3b6c0268e131eae13fc1e087b903b100de01283c70182152c5d28333006e394c0268e131bb6299469f888917ce02a476d8249131e2e740238b9b12c2229c1d08dc70d3a0124182800d00973e5c1e38edb00122af40268e131eae2e7c79282050a36042c03f8633023901263998305078e3b6c0048abd114e0b3c0268e131eae089c2c880f31e6a01fc7d48adf1e4a078428d810b0ad218cc79c899d0bda13fc0c14047974a0eec5cd4037974a15f41e3802501820ccc0238b9f04a23e5c01b8fa91e4a19340268e1301523b6c5328889049211240048f571736012c79a82951e8a3d1c4e289cb15ba0e4201bc047173e00940608037174a15f4199842309be07ec1ce85fa808f0094006403f878e152c2a3803f1eae002476d87ff1796146c319899d0bda022c024403f9eae00241e38edb1f523cd40814037974a15f40088017085e0a4c5cf804713b500961e3804f173e0fcc02680151e4a009476d854d1c2629940048ba51eae00fc1678f3500b22e74444820d17ce05ec156898f0a3600dc1e188cf1f2e22c45cd8663114e2e947ab8733110600ec10d8669025a2ed402fc7f9133901660278b9f007e01347098a65173622245f38025059e3cd42ef8f25114e08cc0268543173a23e41f984a1170a014402acba517360eec10d4051878e3b6c2a6898f0012146c1e18f570fba26742f6804d174a3ea4081812d016e3bba027cb9b00a22da40278023174a108c01288a70e6601540f38bb5081e02ac1578bbb079209a412f86ab15120c72028c0250cc628744b8404f804a198c50e80511736013c46d89eb13e6229c3998bb5087e28745dd809105921aac14e8067051d013e01285df004a2e6c02a8733114e0a743d2804f087e2d7c4538733053a1e7c21287a30f3a0b3c5da8663143a0f1c2058add11da1b445ce807b17ca05f42b1862704aa1a0c4d88451167e00140664055914e1ccc5da843f0cc628742ef840b04662b74476810504ea0abc4a785650c4e2d7c34189b102d22ee2028cb9b004a229c0288ba50afa0f1c76d854d00120ccc1b68b9d018615b4791818b00de015428d898f00c101460148c730816014202ac04d1c262994444816d1c5101265d2857d081e3e5c323844903ad00965cd8dc7004a00fc7918009078e3b6c0268e131bb629946aa8a2d1112394c2498c450266146c2a6898f173e151c1128f570092023c4ce85ed1e6a2e942be81fd173a04bc2af83d30102099a024c025007e3c8c00483c71db601347098ddb14ca355451688891ca6124c62281330a3615344c78b9f0a8e08945d2857d03fa3d5c7d4806108922e7429f813700fa2b9c79a805500bd00fe72980a2806b3ea40c1402f8c8a02b2012c0251aaa376c0268e1314ca28b44448be71b8e31145cd8493005e00a401a8081173900d65d2857d078e3b6c2a6898f173a030c0808b9f1e460152017ca1917360f1c76d8009157a15344c78ba5009a384c32b89610e660b3c017854b066600fc1e3854b0cae2e6c0268883059e1ccc4b08a1900122e9476d8e131eae01241f98f3500fe2e745ee814f040a157c27984c3074225c415f80f9104e226c4548f25109a26742f68f97115a280c34689f51e7221e43c881db006901265cf811300ca2e7201fcadd173a2f7409d84f3056a00fc1e38edb00122af42a6898f174a013407f8f5707e6190479a8109133a17b409688ef02de034201fcb9f13f6044c03a806b013622dc410849d0ebd00be5cd804d12c20f1c76d8009157a15344c78e131eae00fc0248b9d009a2e9432b8883059e3cd41e383f300123b6c77787ff0e6628647098f57040a086c2af89e509860e844b882bf0aee05244898ae717ba226c4548f25109a01fc07c8bcb177a280c4fa899d0bda0f043c884f1005e04f2024cb9f1e46151c089851b010e048c5ce8bdd044e22b46108f97133a17b4329808b027900fe00483c71db63bbc3ff804d059e286455e8ba51c263d5c7d48449173a38a45ee801b028200fc33486410ad23cd43ee825b133a17b47928c1d00b100fe56e8a19174a2e7c79189fb00c2026c0ae805b0ebd00966aa8ddb009a384c532888917ce371c6228b9b09260f1c76d8009157a15344c78f5703363cd4012806903362e6c5cf89fb0136195c45b8c2b121e24d44a0877912c20122012ceef125e1ffc0128f35078e3b6c2a6898f007e01a61068b9c807f00241e38edb009a384c7ab8b9f1e46151c089851b010e048c3ee899d0bda2e745ee822705c613c409e40259f522b7436b8b9d1c522f745b5820d02820b8c08f8f23078626742f6818280132e6c01280090325009603480b11a7e2e446e38b9f174a15f40fe80091aaa2e640268e13173a38a4012841305a602ec30b88830eee00fc0c2873300520a8c43283f109d210646b58d690eba1b6408a810d094e1b34227820111ca2d4c1c48575096d028e5d280d681032e942be81d300c901a65d2857d00123554026800d010101965cf89fb17361ccc0fa8ba50846157c0f380d28097) (ReplayFast.packedGroup 6 0x1340468543013a02842ab8027112e227c3344015804a1ccc21f800d1732229c00c8a1d112e0a9c06782bd113e2d7c00a8f451e8e15a44e5858d0b7201cc07589a1133e1b5c4804015878e3b6c00480190a9a01a4792851b003a2e7c1f980150a863cd45d28f570fba26742f6812d006a01442608545044500962ab805d02722e147cb87dd0239008e63981770d4a177c56e88ed01aa1bdc487867f01ca03f45ce894f050e1b3436b87131736201c54c8313167e086c4b388c9028e00ea00fc00d17322e7c5d28b9d1736074c10288a7074100760068b99182900660068b99174a0064489833318e500665d2801f082e3e5c00e8b9f173a006402684131c2600346a98b5d039a173c1e38edb1a7e2e64424888904920b3c7928f3500123d5c6e383151922263c28d80ad116200d44ce87dd1e8a3d1c4e286690b11007e00e8b9f173a00647d4800d03520f1c55f800d037e2e64453804d1c26354c5ae81cd0b9e3b6c69f8849111209242098dc7062a32444c783f117360c145cf82cf0a8604c41ce839b08922e9400f8b9f001a0b3c026854302620e741cd8e131aa62d740e685cf078e3b6c444824908923c940048ba51eae00a4446806d0e9a22040f08568803f394c1d0801f00c603042a580490095007e5cd8305009a3c9400483c71db6384c7ab884304121d747cb888f033d00760068b99008d00660068b99059e0152007c00d1732198c45383c70bbe1bdc36882e100ee03940be400d9736003c7918ba5004600343df80190066286477785471ca60f1c76d854d1e6a00240268e131eae2e740fa82d9003a053c2ad81511b8e026405c88ed048e269431e81cd037a22245f38065133a17b40ae8266803b008c5ce82d9009a07d40078f23174a00343df801900663bbc2a38e53078e3b6c2a68f350012384c7ab8fa9003611240298021012e079401c84a11b8e18f409080ee801f2e94006801900460b3c2a1803307f6003c5d2820b16a6044c64181f903aa243c0cd8116801f2e940068019004600cc1fd839d051211845d28b9d0226003a00cc00d173e00545d2802300320ccc2748057173a2e94011873307f60b64106846100c605ec3678079029606ec0e887a5037100660268e13078e00345d2802307f6371c12381cd173e0fcc00a8f250f7e394c76d854d1e6a00247ab8eef0ffe00645ce888905b208345f3806302f607cc4c78abd0a3608047cb802f02122b9c458899d04ce04b400e8f450a5e00f401583a706a900760048ba5078e3b6c7ab8201085a2b9c3bf8266803300345d2802307f605e400a8b9f003e007400c8b9d05b208345c38094801b013470982790b823cd40118009174a0f1c76d8f57001a06143a081870302394c5cd89610c0e22241678be7131e00dc2a58b0100d22e7c79285430512146c1058b53004a2e942a1865711060b3c144820b16a6227c5ce87850f1630c4016c8ed156100961af81311f2e22c401a8add00b6017a006c2791e6a2e945ce8e291112104c012802d082e108c0f28f971f5200347928009078e3b6c77787ff009a384c13c85c10492112469f8f571b8e2e444b087770ad2324414a898f18f6021c0448e5304b602fc509402d804a00345cf88ed15ba28640118b9d05b207d40228025001a3c945cf8009078e3b6c77787ff1432013470982790b8222241248023173a0b640fa8d3f1e6a2e947ab857d0aee006c72984e1029e05442af88910cae25845f38b9b172202e426882a101422af4034802d098203e46478164808b0a6c3348a290d8a1e1c3be821f0ea61fc40ab89f701e100de1e38edb00122af45d28f571dde00343ff8b9f1e4a146c0178109133a17b401a81e9173a30c400d4035882e068a012c023173a0b640fa8ba5066613a402b813b17360094211829b08121dac0a8855f0ab6224403c8b690ae212ec1d080450196026450c8a410cae00cc4b0873311061d743b882c907fa23245cf887908420df434f852f1632103408781430512036c0184025878e3b6c004854b009a384c13c85c1111209245ce84131c5234fc5c88777192201a47ab8023004a3e5c4588abd03ea3cd4096899d00ca03e4279800d1e4a146c3ee87b9006a2e6c1828dc71a7e2e940268e130afa0eec7298d55094500d633489610ad100965d284170d15008e5ce802500b20f1c76d8009004a03042a5804d1c2602a4532888904922e9401b8d5500c201a479a81f50826019c7d484491eae013c0118ba5004a030419982090afa00d2027cf97116204b44ce804f1ca615f4006866912c23c942b48294809f0f1c76d8009009a384c0128d3f001a3c94714804e80d3263c55e807e806b00d4033c023006e35540268e131bb602a41e38edb14ca009469f888904922e9406083330a9600247ab842309be101403082e909622da42be898f157a2e6c6e38f97099a394c182869d0eba195c4b08b9d1c520b3c5ee85690826053c27985c5021a286401781d912e222c44158f2502c20f0479a85eb018901965cf8f230a36023a030c04d0251008e5ce8025174a018421180230afa07fc02c4023804a0164012843f0cae01340fa8061029e2e9401180c10e820f1c199821b0a5e081424d82f10506286449488c915c22e6c58c8a0313ea24ec44183a110f2226c3b787a30eca1ca40b88a9c80c3018401a404f94ca22245f3851b0c66))) (q (q (ReplayFast.packedGroup 6 0x2972067cddb060a033a068c03304e1033e6f180a08077044401d40878e16021a010cb99115e008204ac779012900561998014819b15f45b486630e0d032e32c89e480bb23944de89ae808f1c44451804700b9031e15788e1007d03165a98b49077d013e0cb8047106207f42ab400d801a188c5a88717009e001c0cb86cd11ca2a7205bc8a3080d02d60618b9a813b029404e4091816a2e6202ec0b71035015602e819680a72d4402a403d97b200f2028c309079900fe50c80188057386c71b802a805b2b74016403d974e1f6401f401d806600dc6f180a104e202440288e13007a007402985f680f3199c03c40c38da2195c4fd854f122202bc01c817c8183205440b8c64817f1f6c0fe8870816b2294010409d813a1bfc05a40b9806601fc05040b79886207200fc70502fa1774451801e816b1f0c02387f2805b1c5c01640b197322dac50e8a9908e61d6c366408f804609c2016cb51005901467098e1b09ea014201cc64f00710096012808e811737e404540af8faa28ec38a86e2815b1f5c31488a30019009e5a888a3004d02ae45187c310e5029e053878e803b007412740a9812213d2051cb510c5622bc013c717004d01460288ac2814337dc045409b8e1e2a9437f88230b5102660488e1c80cb02442a0403b84f6001401d40519c3a389c0328e3100a1015e4518056812f1f143e3817c812b1c442d040398fae18a450b401d8ade00e400e403d8ade00e401e40238ade008a048c0390829002e01c800a811f00e4707408b80723832023c823008d014e2098e2680a3392470985408073380c3ed8e04806715bc01c802315e9005627480148057392c015803300a5013e0288c43009d022647089b50031011602288af173101863e188a300c2313439640878df6208c5194025810e28c40128dfa805300a43188e3d1c7e38d46018e26810f00946fe4041884e0102040c7c70c0a186c2c5407f806e131203cc7c700f101f632b88a30fb21c7203dcaa311ca2a5203cc60d00c501de487891100e501d6441806e80e71f5c3ea817c80df21ac632886880db1ccc451886e80d7219c623886e80cf194430487c700c50196713803312a1018e314858a805739340158e271c61012e0258196807700ec026819680830604020406191461a3a01fcb470b2900de2698036803b134c00e803f1cb900962698024807b134c00e803c8073134c00e80388047134c00e80228017002c31640359c7a09fc71f4027902a317c409400b89a6371c013800a803b2e6c00e85cb0069009e013802480bb056c0a989ae80b7057c0aa89ae80b3057c0ac85b280af1e7438581e280ab18ac4d2403b9c7a20c471f40238046037401d4007803e1c5c00340539c26386a028c70b0f2e04d440e404f8e16206c09a8796809b38f441a8e3e800f001c3cb404b81c2031c3cc404980920abc4d540499886188c3af4047904a065a022cb99144a2e6431585df0afd01060a685aa807f17d401ec5850b0613bc264824d0072081a011c0230c4900ee01182108073008c12240299c76393a005c00b1c01008e30f80231a6100960128de8801700940058dea804f00a46e840258072140c12e824b004e00946cc40398052375201bc0291ba50076660801c806b32fc00e40298426094c013823e803b085c00e81b4804f09040148d7301ba35a46b58d750d8e35546ac8d43004e15ba014c035005235546a980370052354c01a80b5004e35146968217003a15ca01bcd3f1a86039c01340298052357201ac0291abd007600e8d0e806738f44148e3e8057392c71e8e3f1805008631586b0803f1c5c3c7400b8a0e142c0d781b1004a366c0d980210016007c289402184620374010850e804b090c01580291ac600940108d4c805735e427e8029804a35246a381dd004f008c69740258046007c69a4023844206dc00e8d108043007c69c822f003a133a00fc229042a344c00ecd0b0c5e343200dc299032a00f406c4019935e310c4d64015974a12ac60f84ae801f23ac548400d96a21c5c40940039176000a003c5e7000d0026004800d002a003c223400980120cd200ac00902c5003e004820e801b049c004c009002a003c777801a8013005400680090032002400dc015160d00665ef8b9d013207d400c8cab038e0a6c0894019801a2e6400a8bdf0c4e18844538019173a28745d2801b004231cc56e88ed16520a1c389850880132e6c0068b99114e0134709800d1aa62d740e685cf078e3b6c444824900121ffc00c80150a8e3cd45cc8a1d174a3d5c011898f157a007c1408f230a8600742a5833301f226742f68035035231a41dd82cf026228a41da8a05014208e444b8015001a2e645d281890289007600680190039008e026800d1aa604a200fc04d1c2600346a98b5d039a173c1e38edb1112092400c80150a8e2e64004898f010e007c7cb82cf003a00fc4418106803f00241e38edb0ffe002400a8547078e3b6c0268e13001a354c5ae81cd0b9e2224124898f010e3d5c28d808f133a17b45cc84491776194c11a87bd0c8e022c5e58685111d00765cc81750081006600688d2802b00345cc8663173e00345cc8a1d174a0b3c453843f00462e6c00f83c70a9600341678b9f00320fcc76d854d1e4a3cd46a98009174a01347ab8b9d1b8e05cc28d8069002a0064399801f001a2e6445382cf173e) (ReplayFast.packedGroup 6 0x2e940068e13054e1efc0598011011a00041f9805d1c4e1ddc00e8c171c7e013401a8961000a005a01bc92f007200da008c0bb002100a65d2802d084607d405a805100522e7a019c423006500f65cd804a80230d2c008803e804300845cd40378da21b5c01b40339f523e5c224803280771c344768aa50d8a004c40340338cda22540194001854e00043cd4033806600f2001c00300a500de399803a802f0a9c027400f801e005a010cdc7004100ce0198124800300040074025801e384c69f8037004900ce019851c807f00cc23c403d80661582018c03305d900a601989fe804f00cc3ab402380661492006c00d001d006e3ed81fd016d0016002801a8043008c6ed830500a9003e5cd800f15ba1a9450c88ed16a2019c02d86d70052243c3a9400f801e2e6c399887d0cae02aa007c03d05660b145b4804116ca003c5cc8ba503fa028c4ab8020801f0b145cd889301922d945cd87010082224c5b482c5174a011c2668319163216f42e1837b017a0b145d2800f085e10c44af803108c202ec042862f004d003e5d2833316d20b1420283e70eb222042f7839b0c0611740ce803f0e2e003c050404796d20b145d283330f7600b2020c2c51736224c5b48ba5066628f458182b30e021d641ce839b111a210c18c85bd0dae019a01fcc0513c62784475805311e500766ed803e801b00f4000c66b000200b400e8ba508661f0c4518abf15ba004c006403f9736371c037401d97362b7400e8001173e00fc1b486d1122e2864399804110ae0ea425e89351286187424e8bf70e2e25ea020ca190e66078453b82af01320a4200ec00106d221ec39988a30f862e7c00e86d102d500fe5cf8b9b15ba286403c800100ae1ccc4518a77055e0224024803f008e2d045a788e7165205f411d85dd13f227cc020401d989a2e7c59c88a315ba007400381cf0102038c04e819711c6016414589d713b20d1202ac08f00a900761b4801c80432e643268a1d16a21c5c01088af06ce02c403d85d30ee6026a02dcaa5010d0156045898b018e01fa029c7f100a900ee039803a80a315f4028404396d215f4025403b807605f2020c34d0f2500ee38883e8803b1b4406b40179a7e034470980171c3638c40328d55173234fc60b803b0039005602081131736015c02089610e66220c01688a300862e9c5d28423055e195c4fd8a19002a02fc0248197018a2e2200fc02d1146004c00f800c8087327c020403b8dbe00ea020cba5005a195c02080430fb6228c3b48b9a80872e7c0198041008601465b48a190cae228c0288a1900ee251a028c06b0ace1cf457088c916521a1c031404b8e6601d2021cba708460efc5a98b9b1146286432b8733125e015c3b4807700e6239c1bb83450fe2200c02d804a80832e7c0198ba70afa07f42a1802d08462c7c1df839b073a223428c8462806701f45cd4029925e025200cc8ed00a5002e0058028802b027c052400180022e6c43d8701034e2e940008b9b10f61c040b38acd189a2d945b48ba7100a1ccc46c8043155a1e943b880fb06d21be40be8af716ce066c056811a80032e945cd801900821f0c43d866b174e00045b4857d00d900065cd800116a20fec0618b9f07e61c0443d833309d219ac5d3851910a600540698a3d15d61184019819b01060144551853b0dd22e7c1f98bee80a301445374041830a00f60308b9a80332e6c3358ba71732287406080a7012100065cd87c3012619ac5d380710afa03045b48a1911fa02bc0168b9f07e602a45cc8c5502fa004c47685bb0612032c5a88019134a18bc05c83fb000205ec1848b9f07e600f406a808d025601041e5822b07ca0f7c00d40b9973e020c4a2839d0a020f32054cb51165218a435740938cd62e9c038857d16d202a2038c7c30cd62e9c016829b0e76061c21184e10d2a004c43d88ed143201c40668093019a320a049cb9f07e60a2405c878912aa253456c8a791132033c19b8092819f1c0464e859914de107c5978b3506121d1c1ae40cd91da28645a880af165218a44d240919732198c048404197b201040bd40a98e021f0c47e887b16721b44057891713d21c1c30680a9039d03063e188a5019902e629e88768137026c0cb40a98ff61fca019c7c30c46209401940a78cae00b43c487c318950286040817c81330b244074051883e11d4028408b813202a202bc73300ad014e512805280df0c14047806480bb376c05c403390321e140604017806602840458a2f01a1004e61186290f62004c5cf80b48027033c51b818f147a308c5d386290dae06645d284df150e29fc51c87570026292c5288b9b174a0ccc48e8bdb1106228c0538b14802728dc0c78ba7147a308c31486d703321d5c5d28b9b002e004c31184df150e2a0c51d8a7f147231e4199891d03ce2f6c2fd85d10856220c4518197122e0d8403784070f2e2d8c5af87f70f46270c15c805d0699033e6118a37174e18a436b8199062e2f62063ce2700c9008e01180a1011628bc04740b981b2378c04580cf1b92023a04bcb9b1b8e0c1405c407f9c922f1a012c0251c3d00ce019807e806f00cc01b4023804601fa04ac0970129007e3eb87d5003d011e3e5804680fb2d9403e4015802a2e92052c0a5018d0366011803681af2b7400f40d58a862e7c466409582fa1bd404a40219732287401040758cae01d2069c4e90186)) (q (ReplayFast.packedGroup 3 0x181c441802b00362f9c4c780110a9602d40348b9f1e4a150c144851b00622d4c0078ba50085003e1af80231f2e22c40078add0076017a008c3c71db6000455e8ba51eae3bbc05a87ff173e3c9428d802f021226742f6800f004e010a007c4170065001e0018ba5005a014414d4003805a000c5d28015066610145cd8042800700b43a0802916a2004c4518a1915ba007c01d80070006178a000cb9b0002006401e8b691aaa394c0068e1300423134441801b11461da43eb87d518ae2e7c002c02d174a108c14d8695030e009a000c0010ed600b2000c019060a00dc0008dc71bb6003c0148e2680032e7c00c8d551732) (ReplayFast.packedGroup 2 0xc0010006001c00284468003000419a40078002058a002c001041d000e093800180022e64331804500032e6c0618001174a000c1fd8179173e010c0024001801a384c012800b1a7e3cd40018001174a0f1c76d8f57000e06140c381811ca62e6c04b89610cae))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 4, ReplayFast.get4 done.1 0] = [0x4a008848000084080002000000000000000044020000020100000000000, 0x4a008848000088080002000000000000000044020000020100000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4a008848000084080002000000000000000044020000020100000000000, 0x4a008848000088080002000000000000000044020000020100000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 4
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a008848000084080002000000000000000044020000020100000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4a008848000084080002000000000000000044020000020100000000000 (by simp)
  refine peel_all [44, 53, 77, 86, 90, 157, 175, 182, 187, 207, 210, 215, 219, 229, 231, 234] 0x4a008848000084080002000000000000000044020000020100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a008848000088080002000000000000000044020000020100000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4a008848000088080002000000000000000044020000020100000000000 (by simp)
  refine peel_all [44, 53, 77, 86, 90, 157, 175, 183, 187, 207, 210, 215, 219, 229, 231, 234] 0x4a008848000088080002000000000000000044020000020100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
