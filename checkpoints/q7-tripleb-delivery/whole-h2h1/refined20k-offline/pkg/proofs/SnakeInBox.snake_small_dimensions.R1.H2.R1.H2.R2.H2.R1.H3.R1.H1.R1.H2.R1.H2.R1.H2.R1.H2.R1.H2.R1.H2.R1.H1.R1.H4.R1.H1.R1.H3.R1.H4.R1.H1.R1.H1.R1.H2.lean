import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11b806))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b826))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1181c7)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4d897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b454831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x20220438861) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2cc4b837) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1021842c851) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1d439863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x79072)) (.fork (leaf 0x1da2f4568a5) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d636c668cb)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c48821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1d6394718c3)) (.fork (leaf 0x104a07) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1722dc5a899) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437851) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x107147) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021e434839) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1d239434865)) (.fork (leaf 0x1762d4598a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e29c4782f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3b472865)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd619431843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12620c09803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2d452895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21d42a835) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc56831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc35867) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10ea1b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2444688b) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb355f2bc)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c2781f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e43b869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0x120890))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16626c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0xde19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xea1cc32855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1b42682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb155b2b4)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842f859) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239464869)) (.fork (leaf 0x14224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c434831) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x5d03a)) (.fork (leaf 0x1d62ec5582b) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1d432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea39462865)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be36c678cb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe61ac33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646b859)) (.fork (leaf 0xee1cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x17e2c45788f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da374688cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13583a))) (.fork (.fork (leaf 0x101153) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c678af)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1822c457891) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x107145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c53867)) (.fork (leaf 0x15e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x109159) (leaf 0xb5563234)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e460881)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b232463889)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e25c4781f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1dc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c456891) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1161a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a472865)) (.fork (leaf 0x20220430841) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2dc53897) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f45682d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1d63346588b)) (.fork (leaf 0x10a169) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f43d86d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62dc598a3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x122894))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1422644a889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1942682d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10815f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23a472869)) (.fork (leaf 0x16224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c436851) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10c147) (leaf 0x5602c)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0x121812))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da39462865)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619431843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc31853) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61b43582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2d452835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1942a835) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x102145) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb4561234)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x101147) (leaf 0x7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e43b839) (leaf 0x133836))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca19431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xba1540e815)) (.fork (leaf 0x1de2fc578a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x128820))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xce19431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d638c6586b)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61b43584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2cc52835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc56891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722c454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb255d2b8)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1021842f821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16228448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x6a054)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a432829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce39471863)) (.fork (leaf 0x102a03) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac2682d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1922a444809) (leaf 0x118629450))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1d239c728e3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023045f8bd)) (.fork (leaf 0xd619c31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x10e195) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61dc39833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba13425845) (leaf 0x19222424809)) (.fork (leaf 0x17e2c45782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ca38c62865)) (.fork (leaf 0x2022043e879) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x108153) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc48831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc35867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb6565234)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1742a81d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232463889)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646a859)) (.fork (leaf 0xf61cc29833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xda1341680d)) (.fork (leaf 0x1de2c45782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61ec35863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x20220438841) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1021842c821) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac658ab)) (.fork (leaf 0x12e25449883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1d439853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2b45282d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b63346588b)) (.fork (leaf 0x104169) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1d6394718a3)) (.fork (leaf 0x10817b) (leaf 0x134838))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc59833) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca35462845)) (.fork (leaf 0xd219c23827) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b42682d) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19623445883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x10415f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10a131) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14224447889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021c437831) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x109147) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021e42c839) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x1762d459893) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1da394628a5)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xc4581300))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa25449815) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e31c61847)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac678af)) (.fork (leaf 0x17627c4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1722d41c835)) (.fork (leaf 0x1822c4578a9) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2b44688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x11a804)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2781f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0x1021e43b859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda1ac32863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca1b432863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2bc5388f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x16e29c4b837) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xce19431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61d439863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3d877) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62ec59893) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32835) (leaf 0x105603262))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x1da1b42682d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19626c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb1d5c2b6)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842f851) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239454869)) (.fork (leaf 0x16224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c428831) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6704e)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a432849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e638c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x10d197) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea39452865)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x118a2f)) (.fork (leaf 0xd619c31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc588af) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea39471865)) (.fork (leaf 0x2022043f879) (leaf 0x1358ba))) (.fork (.fork (leaf 0x103153) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19426845)) (.fork (leaf 0x1822c457831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb5d64234)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ba1742681d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x20238460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b448831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac31843) (leaf 0x120810))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1de33c6584f)) (.fork (leaf 0xf61ac2582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xd619c32863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16625c49883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61d439853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b633c658c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c629c51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62dc59893) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xde19c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x131832))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0x1da1b43284d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1622a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23a472869)) (.fork (leaf 0x1a224447889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c434851) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5588b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d459833) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x121892))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea394628a5)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe619431823) (leaf 0x11f80e))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2644a815) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12222408809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61bc35863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ea2f45a835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae31c61847)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1622bc54831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235462855)) (.fork (leaf 0xfe1bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x103145) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2444788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x104159) (leaf 0xb4d62234)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0x10d18f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c43786d) (leaf 0x12c828))) (.fork (.fork (leaf 0x104147) (leaf 0x87)) (.fork (leaf 0x1762bc5582b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e434859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1a432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xea1541a815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac32863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61dc39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61b43582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d639c71863)) (.fork (leaf 0x1021fc3d85f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ea1d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x10716d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2444688b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb2d5e2ba)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10e1bd)) (.fork (leaf 0x1021842e859) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c63897)) (.fork (leaf 0xf61dc3a873) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x73066)) (.fork (leaf 0x17a2c45682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d6334658c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e63ac728e3)) (.fork (leaf 0x10317b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762dc59893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xea1941a825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1171a7) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023045e8b1)) (.fork (leaf 0x1c61ac33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x115195) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc31853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043c861) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x109153) (leaf 0x17e2ec578ab)) (.fork (leaf 0x16e2cc53837) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c457831) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb6d66234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x387c43d8e20857b022c58842959b460a546d242bb98e6195c63a42b59cda3a047418e731cea399c5c28e5c855b292c51c420f841e2caa155c3b1074e03ca154c03500760902153ca35178228f2152c55516410a7e589882d0d11077658d81a701e601340ee42999342268c07742858e562c52141c70316310a0655b856f164109fe40c829f162909f626984d9165509ee5a7824483932c540c88b1502a207b40e4427984de054412342758892111c076426996360e141c48b4713122c4a133c1a706b909964838b1c84c709c407942618122037a12fc2a3100109767a98a111ea9096e4a2894901e909661208b4b0489016602c860b1635095e3cf879d04ab22740774253927e24ec07a4251935a26ac077424f87062c6a126cd571ad9092e6d182751b49046608c8b128493243c58e423b92562e9c49442398d6a1aaa11acf89020a3e2a08dc11b162508ce74a8eaa84633c2c0818f0c84533eac114422f970e155a116c50d062108ae58d85010705041e0838fb48453041c7d942279416282459641e38852078a110c55916de153a10dc68f173a1a42109cb1b0a020e12108c56d043215520f1cb210b02078a0fdcae103f5080e3b5876f165907f608281fc83ff3d4c2438f5483fb134423f84f10a39041e7d781071f6107ee36b87ce83ef1be451f414d829a07a643e8b1e819f033c07a41e7962a1ca45dc872683c72c8410c856b0aad0786416880283bb2c6c0ee8b7d070507761c38b1a83b7041c2ca41d78aa62c82050c65701410756198832d01d906d619a81b481af248c06b8926839f24a45e98926839b25b44ba8b2c837f24c40df41cb92ce258459641bf926a03d20dac33301d906ce08e811f01e506b658883ff010e037a0d5c3b5076603b20d4c40d12b1069e1c6839301e506967e88fe0826b04d470541a3826a38220d0c1351c0d067e09a8e04833b04d4701410d821a346a0c9c10d1a3106260868d16830f043468a4185821a344a094c1291a19060e0948d0a830304a4684417f8252341a0bec1291a0904be0978cee82f704bc6764179825e33aa0bbc12f19d105d60978ce68287050c646416b8286322a0b1c1431911057e0a18c86826704cc63541398272316a0aec13918b104ee09d8c4c825b04ec6254127987a049c0968c2e82b7049c615414d961a0c220a5cb0905e5028658680a0828f25545ec8958827b25cc4a94115822a2c4a09bce1f10fa388209acdff00023802097cce301fa3392094cd011a061b62087ccf116ba33ca086cd0f02023442005cc93001604fc0a18cc9021a31f46468c9f0016332c6538cb0821b32e465b8c7316a631d2005c1470296050c647813f190204f4638813918c204dc0878129025e04d4086800b1fbe3f745f8400b80162ffa086c10d181904d609a8c16825f04bc6124129825230d2087c10f188904de09b8c528297328c6494147994e32d2093c127183203dc60d4127824e30720a1cc8301fe321209fc133027a31ba099c13f028604cc0968127187e310461c8c2d185e30a460e80c71835050e09d8c4e827f04e462e413d827a04ec09b8c50827b04e462f413b988e000c624413998aa03ec62b4137821e04cc621410f8252043c6194129825e04a4611412f826a04bc60a4135826a04dc7ee8fdb17dd04de0058bfc826b04346054133821e04b4618410f8252043c6104129825e04a4609412f825e04cc7ed8fd917d904ce0058bfa825f0434604412d821e049c60f410f8252043c6084129825204b47ec8fd717d504b60058bf8825304346034127821e303c09381291faa3f4c5f3412980162fd2093c10d1805043e08781271fae3f545f4412780162fda087cc05021b2c34600400b96122fca004c0091732002a085c009172e002a083c009172a002a082c0091726002a081c0091712002a003c00916ee002a002c005167a001a080c0051676001a07fc0051672001a001c005166e001a000c001166a000a07ec0011666000a07dc0011662000a07bc001165e000a07acb0f16162ca2079cb0d16122c9a077cb0b161e2c92076cb09161a2c8a075cb010015036e57b800a81b3263400540d7910a001a06ac84b0005034e423800281a31b8c00340cf8cd6001a066c61b000d032e30a80068193184c00340c78bbe000a062c0070bba001205ec0070bb6001205dc0070bb2001205cc0070bae001205bc0070baa001205ac0070ba60012059c0030b9e0002058c0030b960002057c0030b920002056c0030b8e0002055c0090b8a002a053c5b3001102962d5800881471694004409f8b1a002204cc589001102562878008811b0ca4002407d864e001203dc325000901e6191800480ef0c840024075863e0012039c31d000901be18d800480db0c5c002406b85ae0002034c2d30001019e167800080cb061c002406383020012030c17f0009017e0bc800480bb05dc002405b817a001202ac0b90009012e05b8004809302d400240478166001201dc0af000900d60558004806301f4000402f80f20002016c075000100ae0378004805300c40004027805e0002012c02d0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x34ca019c00f001a03dc02981d500650b0e3bb8205061502a616180a8858b143427741a58b420c3a0adc59d05e9049e0938cbd02b60b1c66a417d824e05f40d28cbe846b08d416243dd87ba0b1220bcf511ec910567a78f6488273d447b144119e9e3d8a207cf271e7510367938f38880f3ba415d44039d7e3b5a1fdcec11da90fe675f8ed487ef3a5475643f59cde3a121f9ce711d090fbe7388e8687db067c72c41359b9604d21f5cdcd02690f9e6d08db487c336846db41939aea3622005c00b1ac9060e0058d62824f060c0938c988307325465641439f72050a0bdcfb91f7904e609c8d4c82bb04e46a5400b8272002c6a7413b82ba34d209cc3e102f6064c0c1813b027233f21f0c15d1a710f7e0ae8d3682873eec0a141079f5a041a162cf9b05890c8e7cb8322846b3dcc11a43dd9ee208d2160cf6f05810b267b682c085773bec15d41a39df2068a118cef704620b24782423184623c4a1edce8b07b339dc184ce61059f04dc725419f9c36067a0c4ce190311061e70b81868597384c0c04137833a0b2c1678e11026e388a167c2cf1c610b2e1658e3e826b377c09a417f9bb605fa0bbcdd902ed0b466ea815e833b0f5c0ce82d11ba60c246f342d185a237d21ebcdbd07ab369c1e9cd9107a335ec1e7cd6b05a7355415fcd41030b05d4697417d99a6056a0bac2c7057e06140be8cf519a205d215fc2bf1a410b1e65d81a5992a32a2096cc29025905ae613812c828706940a1816b1f8d050e0a18fce834b0694163816b1f890b1e0a18fcc846b08d47c382c71ef908d611a8f9085830b047c282c71ef50b0611a8f8e85770aec1648f08857708c478b41a383460b2478341a384623c520d0c1a105923c0a0d0c2311e21067e0cf81a1026e38aa0d0c2cf1c71067e1658e46831306240cf81371c51067e1678e3683130b2c7224187830e062409b8e2683130b3c71a41878596390a0c0c181030e04dc7124187859e38ca0c0c2cb1c8104d609a8181061237ba0c0c2d11bf905fe0d1817f061237b20bfc2d11bf505de0d08177061237aa0bbc2d11bf1057e0cf815f061237a20afc2d11bed05760ae8189027633e40c0415d857e34920adc15b030e05fc0bb8cf682b70afc691412d82be0aec160815d025a056c16943cd808a2c421e5ceef1dda0f2c77684011ddd0f2e4b48b1c82db2624589840d130a2c6a0a0c0fd033205b40a043c781f618cc315407f81f6021403f43c381f6030404e807e84f709bc0a8827b04f108e607e8238838f291452e8a38838b2c540e28b5b038d02fe07f80be8783155c59043bf8a9e2c821ddc55916410ec62388b1e875f1cc458a43ad87b62c721d5c00110990ea64fd8b1e8217042c2d440e381c62c421d3c80516310e964008b188747242458e42df80020b7a1d0c0fd02810e7e1ec8b1c873b0f7458e439987be2c72081c10308490e5e07d807e81bb037458840e781ce2c4206fc0df162103860708b1081cb0394588439581ee00ca195c00506550e262398b1e870f11ec58f438588f22c7a1c1c477163d062e080818a820b041428e4381838a2c52038c00300e107060e08b14859b03f43554007800e0b321bfc38116350dee3968b1486f31c9c58a43778e5e2c521bac72916290dce0858af886e30e2458d436f86fe2c6a004c00916050db654e8b2086cf201c58c434f95422c82089c113162504460888b12869b154459043498d1e2c4a1a2c0fb0c550cf63448b128673200c58c41798ffe2c620b1c0090b7104ee0bc816319ae33646678ccd194e2c440928cb7197a32ac09d8c9282c7058c6538cab0276324a129cec304a63b120e1c1c316290cde19c833b01d90ca64a98bd512b10c9e6a887711aa50c9621980ec822f045c58942d385a630ea162c2c51f490c8e1628fa282c7058c66142c18582319a15dc2bb18ed00ae020802b06b90c7e7bf8f81063e142458f432184862d7c123431f9efe29b47c0431d9ce60e5473a431b9b461f946d243199d8624dc76243179b461f9c6d2431392ee2c4a188c35b00ea0d72185c77d041a03d400280f28613379416c8de2860b36c46d18da516e90bfe73988e31ce90bee58880df16aa037217cc36316820d7a179c933125e2cb2171cb1101ce2d0407142dd8a02064426742db8dfa1c1407742d990622c62110c22116410b5e36b875c85ab0fac49b8b1c82b30e1458d413f8e2a1c5c077413388ea2c7a097c0f70bd904a6388870901dd043e0ac86c11629043673983a11ce9002e08782d5021a04a409c8cff025e002c64981331936329c657400b994e04fc6588cc70016338216ac2bf1a51043e69e8d3b05aa34ac0878d2c85ab04e467d8183032605ee15f8d26827305ec16a8163198e04e409f8cb285ab33740b18cc1196e32e466d8ccf16b233320b1c139194e32ba09dc127192d04e609381331939049e0b182d505ae04e409d82d3024d0b5e1608c6885ab0aec63c42d385a62c4c61c8609186d0b4e61b805918710b466f880071be50b3e71680051c5d0b2e71d88b51c790b2677f89791df90b1e1638f7514b63dda163cb151eea13ac7bb42c59f420a047cf416b9f82042c7e141439f9200247e5413f826632840a182bb027e31f2099c16b058a0b0409942c5857631ea160cc631622024c63242bf9a3a2c6438c8d1e826f0afc7108e1f026e0c1c58f42bf9636) (ReplayFast.packedGroup 6 0x2c4229dc53b163115164bb89528a77150c293853b162a14dc38084f086e72afc1b944f1963209fc1d8c33917920e92183c54509e20c1c43a83b08a8b21d458f430790e60c1a1d8c3b1123a247c36c87d087570a642a083ab163a0bc41ff839e8a830a6442b83aa883339cc5c28e74834310640d0453d95c22c7a29dc2bd0a86149c11f829b162114e658c8339074a2f2212ac8a304a914de11f80490489129e6c6831b1b2e36b20becb11194e05f215ac2b5094d118e0d9846284c709bc131451b896a146a29acb1100860a6c06e4385876201cc1c242f394c229c4179453391622552296c65106890c5e6d18da5062e1fb4596449b87660b94196849a894300e41ad43059b660c146c68d968437086c5894489891211bc07a41e18546078458c41e9894207a2295c35f16f20d72294c93703b5149626a82668a47081c1058b2a8a43030406180ec8a3f0ff4595402b862200ac079451d89a23cd228dc4d304fa137c1fe8409020514665bc839888f305c423c44fb963e13ec1c24517892a284458f451582222d5408944578332115a289c0570455144620089548127024c588450f8252000c079450d92b2051c134450b93c22ebc4f345038f422b5c5534267865e099a27ec03f01c113de02b8b1289eb0524277c29b047d070e1ff81c289d30a8c11f44859032037401f8b10883f2c64413841e88bb05140b083a082a7054c242845c841b397458d8e7d1cfe0bfc72483d4840b35446a98205041a03ca0e1c2ef09aa0d6a030c1c300c20e02031c23f00c6090a273c2eb06c5137e0908123165505960a281650741113e58a86bf14960dd21ddcb2107761124227827487772c842b683c1077608740d5444f8356113a250c87b060f0c1c58d417d824e05f40298cb6880f0d645c0836087bf15b41d643cb880205b44ae431f8796101a0d0c4a107960682118c3cb04610b4e18f83de8597119c165418788ce061a096c31f025a0b4c6e2418988ce06221f6c46707d9057618f815c82770c7c09d4175825a0c7c0ba4139863e04e20cec12d08ce0c7c0ce8eb282bf0c7c233812d02bd04de096831f08ce04da163c31f025a0b1a0c0c12d063e119c0c08e8c861304b418f830885eb0c7c09682f487bb04b418f82d31b7d0afe18f812d057d061618f812d030905f618f812d02f9049e18f812d024d064e005819282d705ac1ee423582d608d2160c16b05810b260b582c8881f1284207440d894210320d1c3cb03450aee1e58eeb0575135e2508f2289a3128479244cd9622047c01e80e6898f12d40818b2a850b2c541d78baf050910fe58a8043053610fa262cda305263692261ca6b163d0db659087a115b20db2260cf5302523d5225dcf531eaa285450b81cc897304b418f8185064e093225ac38f07222caa259c1a706020dc2257c09101260992072c8a312ca2552070cb1101c22d2c07244ad811609c412342619622010c1ff8260894f2c6c18e8e80894b041c1918229093d125e3e88bc30f9d0e565088497163d060e0488b1080170c7c0c184a51a7e128c1ca800a894b057400544a383ea34aa250cf19088a3c6a18fccf1021e33ca0b5c31f163629cc7c0412d825a0f340b5449f9f7e050a1cac13b02710cf61938d2c8253286c50c80f4824b03bc0948603025d014e6678125199900de02980370729031e063833c81930d24064833c89370c0c16f4493873603ca247c76901e912367a38f5a8913368c3f48da4824f329c09344879ca2399a23dcd510f02354a0facd5103ea354a23ccb1f02662df41c244779e623d1a23acd510efa354a239cd791b0111c60ab823e88df368c3f58da484b73b0c12d8ec481a31f5406887ce88c7026c05f42d78902118a065c6d714d60b5c065876288d7333c666812b825604c407944699d763b42040c081072d119e70682f11c1d118e23f8b2a81af36046cb40cf9626194c49380d7019e0d22230c56d06990bc643182f11639117e26e804306b510b6077842d025d116e58a831103da0e021d3c17917760e9a0cacb1509ba055c0ca81970385065658a84dd02ae0b9c0ca81c2885b1c2c38380ee832b0654076442b885a10ac076444593722c8422289af163d11660a4845782de0e8222ac35d16f60d82229c6fb0471108658e8861084110c63808a4b147d0c96218832484c32c4414d8260889f2c842b6821f054908461088b20889b2c4414d808501bd0ba617482de888f110c22080ec887f2c54272815703822d9c0e141ed83da07c4079443b81220eb2219c2ef09ca0d6a213cb15053605240e144258072066c1ca440192d2100458e442392d2259458884dd00860d7206ac0d301aa0ea2210cb1d12ca099220fcb190dea20441b3441d9e5a3d2220dcf2d1e85068678f8ef3034110667648edc87b73a7c75c43d99d3e3aca1ebce791d1904de09b8e6287ab393473142d19c9a39a2165c2d105950f4e6d48dbe87a336a46e243cf9afa364a187cd7d1b310afe15f8d6c82eb05d46a4430b9a623522184c1751a850b3e6988d42833b06741ed8ea0833b06041ec8e8e8303057c1848e7a82bf04dc1678e64826f04dc0af8181033a385209bc1371c9d057e17a815f07ae375a17ac2d307aa3702169c2c707a636aa163c2c707a23652163c2c7079e35fa163c2bf05a635ba15fc185057e35620c2c175030a35120bac17d02ea))) (q (ReplayFast.packedGroup 6 0xd8c5a1836085eb0bd416541299ea604a47aa448d8a3a3a8c7a58eb71ebe3b3424684a4886f1da435d837a866b1b5421b405180a2030c19a45db85620452019c039006510164b988ab12b90a86150840502150f5e2d98178826f04dc18e83d68af315e42ecc5610781175e1ea83d68a2b145458945d5829e0e822e9c9950861174669f8309049a0cf413f440f9d6e068c766851d04623d2c7988f5f1e8e103c25245b78eee1df407a45b59b460a3c6d244b9826e0f5a1d4cb1f075203ba0c0c181163d0c8e47480f484530c8c114427f8b6a324c13f449f8b6e127a233c5b5192612e21ebce8907ad04b664985b502590fde74483f684673a241194175992605d20cece89192616d4233819c826f324c2da8136858f324c2da82c68613324c18442f5992616d417a43dd992616d41ee418599260612093cc93024d09362da824c832716d40c9400b8b6a002c6ba8d8a820f16dc08342298b6e08a22e7ce891d2117362da8d728b9716d46b845c99d123a4a1d4c2510daa0ea22a0c1bf0475044e04d811283032b842a0415f8b6a3a24649815f07ae16e40c044a58b6e08d425245c7849636322e2c82902f104a61ca80ff0251170e17882f88b8336bc6bc83ce8b7f292c3808a3485170a2c59543d187a205da2dec4eb1469145e0a785168b4b21842d245bb89ca0d622dcce5d0832397a2dbcfa715ca3ea2289cd9d06090a4e2898b1a851f0a4c14780f28b6b359c6b485b396321e8a2d8c04104cd16be28e8f4a8b5b229c45680ee89430ffc250436587fe0d921e9c3d305951496079803f0a491236160823109190d9601f83648b57324c5898cb900a606122d4cb1b0a020cbc1b74141829e05020bec17d1925169e24d8e6a8513069c14484b48b4b2c744b282488b43024c04883a28b3f043c0ab89de855739cc1558e748aeb05dc6d68dc282ef119c0bb42cb88ce0b2a0bfc46702fd0fae23383ea826b119c09a415f88ce057a09bc467026d06062338180864b0c9426a84ce84af228c12b447392ee254a15ace6d05690c6e6d88305063611ca28bc575047d0e5628b839501e5164e5708651124516462c98bdd0b2116766a887871aa5165673988eb1ce9143e1ca850e8217159c085459391f223d44ee459191f223d44ef441f8f12107a249ce731cea0434249458f901e205c596445f8802259422f4547800a03d2287c5170a1d0d2e0458546868f0d2c1a3858d823a022c06e458b9636069c109458984e609b4595458796360dc45a38158891b3cc424645859636141c02b836e80972c4408e804a8a3f101428f42cd8daa0b322c1c463095228ea2bdc8ab027913ae2758a4b1629119e6e882a31b9d04e623381390ae6351a09cc1391abd15ce6a88d5316d634fa2b8c69b0d4203d2227cb151022113a2b7c8a1132a29ac5248a3e88c32c840d58460832f065c01b41f396220ffc02182fa83df07cc0f78b2a8267004c0078b1f088e16040b881328ad303cc131808f0acb011c02a8035017d158e51e8bbd1465157e75d8f4b0abb3b440d1851c8ab734b41858b151ab635740fa8d3f059d1566118855586323b321bbcb150ed21aec1bb40598c1201645894541963e1b5c53583a889a3024411f440f9eb60b021f3cda3051e36921f0c82902f10c7e1f383e11b4636946cd8b751b190aee18f840e830f0aec207417782ee061a0aec15d1abd119e09c8d60881f1344207419f89a23cda0c4c18908ce067c72d45098312395a24dc1891ca9118e2318a6b163d118e2848a8116350a8e1518b1088b302cc2a044578042118a21ac0b3086910ee58e8575087500de0618036884b063422c4335866a1092220c441093510f621e8456874f0e9c58c414b85e2052a185c2d306150fc63c683f08a9722cc45880ee8a7f2b641a741a39dca068a29dc0ef01a624aa263c64f039d0ba617480ec886f1adc1664435816221d42a0440d886a10dc07643f18c6214b208bcb13022e2d1408c43ab85320a9a183c31f08190006000895511620afe58c882711661c342ab42bd84ba2c7a13fc185057e09340fa8d3e8003150c293853b00022c545ad804708020af429a41bd87e20c6458e403b9626045c5a3811a806b00d401d824280972c4404582e280032c642aa81bd02f20eac2aa81bd02f22c64263894b04fe2c642a1852f0aaa039c588853b0aba149c2a5840110320bec1e6855b037a05e43ce879f04860a2414882930002012c087853f14960dec4b985590b32165c26484bd060d156651a8a3705321cfc09744c78ab2254a1d5c55912a90c1e0b68b1b096a131c1278059025e10b418383aa8aa326545348430893f3ca420e8f61046a041c24f822906460b047ad8f5d04ba3cfc20d44d79d9a08c626b8ee1046106f658c882681cf2c6419c83a5179100062a1853b0aba09fc293814916b606f40238b1105f6039c200852112aa000445985508abb022c588455b80420064131824301162c4213fc55516262c6441481790ab225dc4a9404b809609fa2acc8b3116215322abc54d02f115563808b188aa728547aa40558096016c1214047808e0154121448f8eda123a2a8cb190a9a209c1d3454f8ca214b447881ce8a9b1e7c3ce80ee84ff2c6402d827e8a972c6402a827f848609fc29c454991fe240c4ef45478042007c00c826308c50fc676183f11d8911ae010801f08d6) (q (ReplayFast.packedGroup 6 0x16040b9826304d513660ac857a89932594450895c89232c4415086471626102c0b680a7079201a431b8075067e052c0ad83b9076e03ec10f80310bfa11f458f860d0a96254a23ec4390ab1109624885da8243087421240a7814e1324090445d83f204121a0c641094617da090c64716262c4402880a7171e015c280857b0c720d040b684f706de0cfc1a180670e0213c417d80850122022c076814b034e066410e82f702ca04821a0c5010c8e2c4c2bd83410c1a015c4ac895308020f1c32285930a950a565898369052a069a1e3c3430e0213c445888b30a960bec2a68651078d10f607881b30cb603b40cc821d08b90ea62bb8169092211f21a0c0a7057e14043238b130c722c7c5888b8f00ae254c4aa816d09ee10041b78343059a019c3808b550a4213c406e8199043a05942f641038246040a166cb1f1622165c5c78599067e0d0c2fe80e10aee06cc0b4849109f508de0b4838284432b841d44121834a0532053c6471626029c21c8b1100a209d407d8b1f05e204844b0860d088a1c04525854b147e299c32684d917920e92090cb1f0c1a152c4aa40a7865e2c443238b130c6e015c2808635046e133c2bd8199014e148403385a902da254c15f40a78a0218dc3238b13162218d411b84cf03321c04200805104422b9405380670cba03b427b8085068613c406f40a79622191c58985010c6e18d42bd87010802014411080570b0e16a41a1839102da029c07089530bb204841a685b30ca213c430d42378af62c44280834109ee0d5420082a104422b9402b86390456084c20481e900ce24ac479814b05ee06940a68577059a198414b852105f6087421e8237069918d62bd86348aa7154c7a946358c8e2c4c58880570a0218d43318341099e06640d486648c6b191c5898b1100a218dc02b85010cce0d04267819912aa06a4090836f01f618d2333c50109ee2562332c52100ce0dba331c50109ee2562330c3410c3e029c115465f91de277a32ec1e900ce248c07686570cb7087c03f45fd96220d0c1c885fc8c3f2c441aa84d30bf90b362be857704f9048658882a1149608841788701145a22ac2a580fd0d6a277c30f85b3043e0b340768b1f00ce15f42bb8587096a0cfc1a1812101c10c360a6814b02b60c322b2c08b0ac9089e4b388ef044d196632289228cab193c491455191561542113c2270a151936380860d074e0ce43cf84d88c8f1c04323464b8546037a323c97712a6175c3ce879f0a9519160f4887902b1190e2c681a689b3205c4078227149626542a58a3f0a16297455d858e85bb137416e42a189b20a82320c30b064e17da31fc6b513bd18f615180dc8c6f1c0431b4115962618ec08a416f833208740b785d48c7701b403a838a8c6309bc318463980da01d42c346378f42209c0bc463580ce03b2192c2e7064a18ce0cc80ec8c63055412c462f9b5a05fa147c7e90a8e0a3a316c4eb132a28f2312c17d0c4918ae5888ca70b5518a674083f685ff0bfc7244627862e0f4a312c30b0bed180e23784c50585050e58d8e5f063a180a004c97515be20dc0044107820e050a08dc1b30235188e2848e6a878700f40e2422384460f0a2ecc5670bb10fc655983f08c43397c58d8e531cce0c742f8461f85022acc1a6461d88be2c4230dc3c701bd15c66678571199918665c6834c8c2f049c16746159d021732309ceaf07b118462b68091048517662b084de8ab315dc2ec450387b615621f8c9970a05035658f8ae107e203540774601809a01c22e4cd791b020c3c30045c59d7a3b42104cd510412354a2aecebd0ab90b2e6bc82c707a6171c165429581361452144c97712b1080615780078402001a143c289050e12d2145cda31b4a0a5414542c385863542287cf530a1e3d522dbcd510b6e354a1f5c5b30b8906261f58188826b04d40c443ed87d60fb20bdc13507d9041e083817a87ef17241fb460f8b923aa22e6c5c91d4d05760ae85cc827304e42e6417f9b9205fa2e5cd5d0b95146e26c851a87c30f8458c43d78e020f5a092c54b0249175e2eb8b18886f10dc58a45798af22c8227bc973163605b44bb84f7049d0afe45882be88b302c422c4457803e115a19ac99b066900ce06180328b0713ac2c1441f883e2c62306c79d13361b5422945db9626137c2ed8b2a8c171c3430541fb8f3e194441381fa87bb02141e142fd85fa0b7a08ac1b30229020e04b808285970f74165460b904e1e240bc45699b5a0f420bbceaf1d6d04b6096817684f709ec2b6856888e315ac2384609849a0c3a303c3cf01fe093221ac8b10869156e2ad85ca8b9f39fc2e74605915617ca2ebc8290ffd16560cf8f4a866b1e2c19a44199c922c6c72f831d0bad0c8e7398e750b2a0c8a106c5cf08320832301ce670be11806253824b1b5917fe4b288a112a917f626f80e08bf7371c0bf43959ea60e547aa45f79ab6172a2f9ca3717be28ca273c38d09cd0b0e1618d528be339f42e745ed8116069a288c51106b517ae167824c8bd3087410f80ec86570e3419545e784822d6c12145e5849a360a2f1c24d079d17867298e668b8339f42e78ea2873739cc1cd8e74891316d4002848881ff35446a9820501fe16da253cd831b1a129c6cb85c08bbf3adc26b45dd9b8605da1cbc0f3034e0caa14ec24d1b06365a041c083072d0106020839306bd042e14e810a894b) (ReplayFast.packedGroup 6 0x126c0218e6b1a563a0423385cd0b923aec2ee8ed11ca2068c0a1848c80eb0e341c9807481a7209c0bc40a98e02034c589850108721c042788051060617a41c9838f0722015c3d081230182148401880a9068e133a069c82702f1020e4a98a2d12b2254c3808a4b0282020c47888b11166152c2a6852c8107140458f843914961c044ac814112a608ec06981e912c222cc2a5854d0ca20d141d28179124e23f4480882b15ca2b342858083070d050635a879d02f2114c3e287c7124e23b432f412396260a8423e85db0afa0ae40b1411b821a25dc4a98829074e1e742a5410d9052043208cc79f07c1033e768840e819303240674117832207b40f54115832e03b2086c79f074d01d603a8286820b17c4310839b021a16d41e940f18afe102c0b140e18eda0dea06ac58f075d02a60b2830101e5029e131856501e5028659087a10a7d02661378098813f013c127409984e21492041ca150b1d01fe5958589052e090a016c02d16422b643d08ab3069d01a613b84b480cf16b409e403b92ee0ca2018c19b0c6500b6197802d085e191c589805716220b9c02887010bd200c401d8521033217540b0857b09e208ac19f83430c8500ee3238b1300d200c401682e7162201442f48501085e1c0417685970b3215ac02b863700ce00c4016864716262c4402885010e0201a402b852f15ca00ec009808500fe0cfc1a182fb09e101fe1c584f70cb9019e0eb807f010a00bc088811905b2047c0d9815501062c4419f834300ce192c03a83670f120962041c29309ee22ac4a9407f85ce2c4c5888051085e03b401d816f0a79019e19f85fc80770b9c5898b1100a217a4176842f00ae14040768199028217540a7803b00ce15ac2178b1300ae14040b785d5029a1b640b08315022a06cc05482d9022e195c0508497055100ee0b0838b0366027a018c02d05ce191c5898b1100a217a4280842f0e020bb417780690ad6015c31b816d00fe075c01d80310a4206a44a983b701fa05bc20083bd078e15ec116814d02b100ee016842f0c6e191c58980690a021c0403f856b05ce2c4402885e903ae05b402b803b0cae00bc07880ed013e05bc58f8ae10cb100ee016842f0132191c2b580690b32165c1738b13162201442f485010e0201fc31b81d7081205b417682ef00ae029c45888ab145228b4459854d01aa03ec2a5808302b207a4070803b04422c7a070c4530db21b5427d40d5962201442f4842f076e03b41de816f0baa08b40b0814d04be012c2c540a782da254a01dc47f090200ea04cc4cb00d1020e1738b1100a217a417685970b3215ac19f8393059a027c2fe8ae1036601d40aa849d04b20cd4294853a80ff05b417682e71622165c2cc856b085e14c42978ae500fe14840d4832912a603f40cc816f0baa053c20086d902c2149451488b309e2035429b407f82da2c4402882ed05ce10bc02b8501087a027c03f80fd02de2c7c32285930a96254a03fc42f05ce2c441768051087a027c04c840902da015c28080ed0cba0214041807f05c6195c14b8923042619144618b1f07960b5c11b8524813f0cfc1a180e081330d4c1ab80e080eb0a4414680f280d31404016842f16f6133c0cd83250c6e15ac10f834d005e00c41e082ed0c8e2c4c02b8b11054201a458882a10a0200b42178b7b099e18dc2b5819b064a087c1a683c1005e00c407d82ed0c8e05b403a8b130812102c02b857700760e440fe81d103f2046a03acb1f0c1a152c4a940698a2a046415c82b103be074409181b302aa01a42ed84b509320412034c099013e062a01dcb1309be2cac158803a805b0cbc05383c900d2191c58980570a0201d431d814b05ee06941b485010c8e2c4c02b80750c762c4405383c900d2052c0ad83b90c6e0bdc0d2827d076e00c401781190366048c297802d0b2e2e3c2cc816905ba0c3427d4369829a16a42bd430d8aa21c043238b1300ae08ac19f834305f613c216ec48b084909f62808b1300ae18ec034830d16220a8458980570a020edc10f8031005e11f428a811905720ac409181b30bb612d413e82dc861b2c7c0a685510b510b76245845c80eb01d458f8647162605b405383c900d214042a886390296056c1dc860d076e03ec2a5895280eb14043238b13014e0f2416e8b8f0b2e01d42a18ed91972049c169813900162c440298ca702ea0d046c3831f1b720c7418c8eaf1d3201a479480570c6e3e5438084b1061a2594200842309b239241ae8d2b00da0df40bd83cd08ce052c72f83f5089e360c2e4815b0466367418285dd07720fe42fd8e510a120edc1838143056a00bc751860f0aba105a186cb13035101d62058b1100d201d419f834306d2052c0ad83b9076e00c42fe80e1075206ca16ec6471626029c1e4806900ae1404248830d09222c44150864716263b64205816d1972049c16981390016014c65381750682361c18f8db9063a0c6475780a707923a640348f2900ae18dc7ca850108721c0416e8d2b08ce360c6ce83050bf606242648e4909360fcc11983f9060e127c20084d900da0df40a58e5f02b639ac1dc8e81076e173410f802f1d7611f476881a30a3a105c018861f06b9127e0b68958861b2c7c2a88639061a084a20bce491e520f3401f844f0b6a35e42e485dd1ca2050c7518eb71d9a08c47988f4d082e127c0d083d908320f4c1e78d8d0566)))) (q (q (ReplayFast.packedGroup 6 0x265415642cd859a0dea1a9cb190a9a175a1a7c29b04f10d2621c830c868f397c58d831d07e909660a8825885ef0ffc17b4345807a03a21a1cd3f064e0c921a0c1630bf50a961528b8f03ad081610283ce867f1c3419dca6b147d0cde386856e866b2c7c1808483047d0486221812086670fbc1f985b91cd50b3e0be82ce864b351c2fb42df888a28d451f84390985049619982de81bf2c74124896901bd031e0588b13106a04944bb80c6864329cc30241578532055a109c8a104250c6e45a832f0be50c5627584dd14750c0e58d83030b090346414865301a10c462a58952826304c406e430d964216041174305888a12ac2de409f9636069c283809f054d02fe58e8055011e012405f42d7871a0b5a17bcb1d012215b411b42e79636397c24983f485cb1c345358a3285bb0ffc021843285b3135428084ce85af0bac1b042cd97760de2165c8270aad09361268b14858f00840118b1b065e069c18084f90b0d0ac658c87890561096610c825885731c040c542b59626194c4bb882906910ac658c87010bad0aa626e80430621037e1d1809301bd0a9e25980f285430d5417d42978c263b3a063c653018d0a56590861905490a463868168851f1be40b4428d88561752102c17d040909fe233827f16290a1e5888521009502ee05e80bb00a615c4589415d82ba354409c813b1a5a34ac5b48d5285072c5452d84ec84fb0dac14a4105820a2c6a0c1c8110305048e1978122821b043458c427789ba18b2138c60b163109be2d28b1c845f2c8411783be810f0ed4043408181820202088c16d022109ae1d88b1884bf1fac1474217842e0f720cbc33b032d095e00e8019029d0956011801f029d09360218426848b011406f4237846e2c72102c5d1040908fe58f838716ca0e0a11dcb1d05de10ea11bc2e5075908b626e852a845708642c482448317062c51b42279496010c58a4223933e16fa110cb150dea0dda050cb2101422f841b64087810e088a109ca49054d081669f8b151a560c9c2f542038e022c520fecb1f0b0211e20b4c99502d107e658d8639071a0be20f9c0911621060e1518183047d07ae58883ff00720bea0efc0f3034e0c042c3405b811e016c2f341db89ba006400d85b083a3024427a811482e70f0c07941678536134208bc173056609aa024c04900b5045619b8114812f059c08b4081812e02020d4c04505f5069658c87a116321c3458c8179104d066e14d8263014e054412c412d94ae04b2041c0831641062e5f18a3482df22cc2a582990c7d05a65358a3a82b711142b18bc102ad016e58e805b0a32056a0b1cd811b3a0c6a0adc05b00920e720abca4b146900be042802e82ab2c4c65c80530611035658a86f5040603520a7c205064e2c520a6cb1101220a6c0f9414b994e2c445898cb900a60b2a096c96706e504660be82d31a8e17dc167824d0b9235e4163812d0b8e0f42069c5f5050900b6197802c810716040eb402d805a2c8455980a080d718c4053402f82ae13ba016cb1101a6020c016802f0f221e4c03580d3005e1e4c3c8825512ca2552035c4d50e02152c0a58511079a113a017c0830ad600bc06985b3085e00b4280806b01a6259412b895480d713540678701099e166403584f080cf053c12c402f81a61e240aa80d3050600b4041814d023215ac06783b10f3e1e74589805709aa06642d98501054601ac03382b9081600ba08cc28301a625dc4a9879d0232152a0aac14d005a020c14180d30f12055415183b082ab033c2b584d50b6610bc03585990f420d320a6c96501a6255412b40d38e02034a088c1e911960dba035c2f900ea096419081550bd900be1b7802f00d61482017c11106de00bc03580308297152c30e89548107020c5908ab30141050611983f88107020c588412389a6046e1c882f8819f165c15040a982da254a041c083019e1834054879f0a95033e41383a68153046c58980830282140427b8393071a16d402b897302da16a40f48e5f12da25d41f88f9515c2097465c812705a604e40058db900a60c64757831d1e5200b40548f3d1db225544b2845f1c92329c69584670c82360c6c38d9d060a0c7c2fd83ed09360fd47358e8107ee0fe41838411024639246dc82d905660e9c6c684a70f1217746bc8e51079e050c1e9860f08323aec75280ce8247145432b892511da26543268821044d02a608d8b130106050402b897302da16a40f4896d12ea2b844aa80a90cae249447688270c9902a6794811b028205b4589808300ae25cc2d4850109ee02a476c83191d5e25544b28e491972049c1698139005a117c69586411b0e014c65384671b063674182812302fe126c6dc85dd1ca20ad40a1860f1d763b440d1851d1cbe0c74005831f07da0fd41fb83f9060e165c2cc807500a20c0c2f4846d08ca10e41c683f11f2a145415884b50ac2076c0eb83c51d321c0425884170a210506041860d12a625640a0879f0a950506306854f0a95048e20f85c881072c7c79f811b1626015c757831d005a1404041816d12e613dc2d48303015216642cb80750e022c4c02885e912e632e409382d31b72014c18c8f2909e2034c3d0879f0f3a1e245e48f950672205c4078ca7097605d41a086111d323b6472f812705a604e46bc8d851b023674182800b063e17ec0c483f504660fe418384110bfe12c42a58e490a22) (q (ReplayFast.packedGroup 6 0x3fe07f82f4846f106c187408f80a62c4202dc08f00b608dc2f44381879208c611883a9070111e606283ef0b690b961728b1887870f0c75b430d88d205dc18c830c881b068c0c382bc85d310340ea81ab05d10bfe72e8b1b07720fe417f848688cf0f3418f846688db10440d185af08cf05ac2218465817e041a229c3d1046a0e741838e9b08220c6422943db841a0f6a1d0c3190741050e72e8142873b0f442e0839d02ee0b22186ce9b0b81084610c858104220ed4186445f853208e222ecf5b05810e76757839c8473153411c44138c5e180c0bf42c9860e068c20942bd8b2a10540b58107017e110c15e82c888a711a40b581a308a6041a0c9cd7903260612209c5af079a113c221841288a716bc22180be88370b4c20d834281b33d8406c42c99ec20b22160cf610581113e7af80d888873d7c164441d9e663d1a1fdcf31083905ae7b3816a846b18a411a439d873a08d2119c23304690fe631483f887730e741fc43a1873a0fea185c30b0a250dce2f2851286c70dcc1d0432386e63a92122c5f11d49057e1228b10826f04dc0af419383260c8a04cc36301310c361868b20867f265419f4205877208120c9c175032500265388008887b22c40ab415382a603ca11cc23901dd083e6a88d530412083a21dc627083105d60ba8342883f208c59642bd857a107a11cc6d104710cfe524833e88670c2c6cb442983ea2c521d8c9a307610c36223830c851b0af4794417782ee0a321f0c4c507c10fb6235827e877f3cfc2d741df83be2c6a0c2cd791a5605f46c08b1504fe06142ba84c51af20efc2ba83e188de0f821cdc657037d0d8e26a832f05da0e341b141059af20b4c09c834302c636346c08d97162a34fc69682cf07da397c2d383bd1ca2399c082839a8437192410d41e383c62c82213c07106b10b9615f82e4877b35e41a18d811a7e2c5469682cf084d041608285f1018a02f4303417f8c5e0ef40bf414382863a8a1e1c3c31d450fb631784c50c5e05fc23782c30bc50f7679983ec83ef292c0fb4323884e10a41ee833d04fd057e72e8b1b0646057a215c3cd082a097479f42bd83fe0af2214c231084f36346cb85750c060efa1a1c2d306850d961c98364884b2c4c65c805304fd0a3e525828e8837106c0be42c99ece0b2220fcf2908ed106e2518324882702fc08340b79d6e02dc2e04175824e128c0ba431f9e620c7a201c41b1eb9067e0cf841287db067c7a643cd8a3a104a18fc51d1e990a3675e8ed2846b3aec20142299d763b4a005c00b063d05ae7ca816a81b33e5411a40bf9f2a08a2023c95301b2255201ac035008e02fa10ec3cd1639031e05680af018d003e007828c828b08740a2427f861609fa1bbc37707d90c2e0be830a82eb05d42fb441794d61c3451d440f84660fea1fbcca702a901a603481a687c311ec2ce83e0878f0c6c1ae439b87360f1c1d043f38e1a29cc2f943ed9cba2c6c31183ec87e3069c02780f28287394c733814286470bfc25c40c58046008415540b7816a02dc19140bd817a031419143ef8032006c15543ed8c2a0bfc1c543e18a8e053a1b5cb1d043a06ac1b543df831e00ca16ec04307fe0bbc16e8b7f0b750f76304823087b70dcc7514097812e03ca1eace9b0c290f462f883a086ef188c1bb438b9ca20e2a1e4c5e50c110e2e1c583c880d715ac03543cf82c6107c6bc4377863a18520b0c3270bca0c9c6dc8161083d08c6125857482c335e41df40f582c208c2069cb1514b20ddc24780d301e90f3604883de87631c5451a41f1916a05b44a94071916a10044aa404f83e2013c03843879ca20e1a1c4c05907610b466dc8b15064e34ac0a5841e841b394c168416182c208321c1cb1f07122e341c143cb9ea6285c7aa432386460c7458d434382fa0d0c69643a79a7e0e9a1e4c61507460f1e2dc8e66878717c42b4848686fb0e341be43c187fa148a1afc4b506bd05f60be85f70b9615cc16743bf8c1215d41c083bd84960ea21dcc5e309460dd21dbcb1f09f208fa1d8c0570eb90de60d58378837f06fc49243798b0208641bc43af92e6254a1d4cd8d0bc5049e09385f70b9615cc30b43a78562351c2e583431a5a185a1d2cb151a560c9c3124193861617941938d2c826b064c09a4175856205d21d1ce830b990e86741860e873b3a0c1fb439b9d02183a1c5c5091cd90cce24d8332870f126c736417f9b5e05fa1c0cdaf0bb905760ae8d84861f05746c3413982723612005c139001509fe13f830e86eb09fc1e7430b84fe360a0bec17d06150b4e0be82d2824f049c18542a7854e2c6a165c2cb16310a36009828c828b06640a242a5854a2c821a0c9770ca90c8646088bf06e904d618f834102690b6638683208563049c169417b9b7205ec1c0800b05b20c7c6c28d79070e05f4158855a870f32e4093841f0ab50e0609c817d05a50df617682f885b3002c6c3831e81d306cc07442cd859a2c520f7c1ef070100c6197803105b10dee048856d0693087427a402f85de1282006c015001a17a4017434582ce0a6c0a880f303660d120b0c3db0aa905160a2816108920e8214bc3491641083674d83db052d050e0a1820d0be1020e590856b0852086404143798ada0a940d243738be2173c2dc83d486db024403142f785ee2c7211dcb1d07fe08ea1b5cb1d05ee17a21b4c0b3015a2c6438682ca855b) (ReplayFast.packedGroup 6 0x940508b1b07fe09c4048856d116a228416b84e7013600e40218355012a2c543808583088a01ec1f181ab012e11444ca8b1f042214140518283058a168c2cd409d88c6254c2ff897701362c4c2f9814d0405025e222899503f901ee048856d04320f941f483c5064a075c05280a300fd00960508b1b07fe02442b682a107660ed4175839f00f6023416a806f004a05b40f8895306520d842528039162a03b407e81330a96073c3278b130b0e026c147402581420ffc13880910ada0bac1cf806f011a01ec15083b5076600940508b1b07fe02442b682eb073e01bc046807b05420ed41d98097116a22841b084e7013600e427580ed0e1a05a4099409788c6028458d83ff012215b415083b50766254c4bb809d1626118c05082710ada2c6c10c870d012e074427c8b1505ee2c7a04ec09b0e1a17ca012c37f06e222d401280ed069204cc58a8a6b0ba5026e25484bf09cd025e5248a36810722ac4b98952805700ac0668eaf00562c7c4ca8083066e2c4c3868a6b0af6397c1268ed9063a3cf4050827104320a6c13d819b062a01ac58e8e990ac2159c794831902820c1c04d82b300ae0274078802d0a02072406c80970366102408940cd963e29ac4ca8b1503ee0afa04ecb1f05c9026e19b8e491b7209c46bc8cb9056204e41d3816304ba104458e83191e523a647578b1300a617ec2d3861508d2068c19e83990b82121c6538192810715ec58d402b8e1a028413880831e52039c58e80a104e2098c14682bf01aa25542008eaf01de397c76c8d7919720ac409c8b1300a608644a9831912ca39241268ca7063a05d40b181170cae026c04e80f3020213c43088e9902820c1c6dc85fb0b4e185423481a3079a036c27c832f019a00b401540cd8326209c1b4848702f217043df879d0f860e64066833d02223cfc5358388822f2c4c050858104e2086413181171a7e35e465c82b10272014c15f8955194e05d40b1828d12ca0c740778e5f049a392418c80d51d5e3b646dc8539032617ec1518623056e121c308830707a23a6423485c103460e641e6831f067a10a41e18f3f01e2033c19783fb05ee068458a8d2d07b2066c21184190ac20e3c107814a810708642b581e3010618c40df40e784c60864278861081b70c6475782711af20ac409c817502c617ec2d3861508d2068c1e685f302d629ac1df844281ab255420080a1162609c410c83cb0aa60e5404580e70546036c30884ad05f62c74087804512a62584021897501a901ae10c806a81df22ac077428d963622ac07741bf800203ca077c97312a503363868459037e03bc2fc80cd085904b62c7812d083e0ce20d4c0ad035210b208ccb131972014c08c426796360c041c6837e8323010c14d8191065e137422d421d8086137413383c101e504f658d88ab027907be09580dc811325a41444049963a15b400080488103087c04080c1011215b41508344817f10741e180bf051a100c16040d9962a0a6c0c8804309ba07ba00bc38d059100460088017043902fe05f80d882d702fc0b5435b92d225941ac8b7f06b506960d28452873b06941ce405b80b62c7216dc2db08bd08e637a823882e705cc58a433b80360cea17fc8b1084d096612c8b10856f0fb417f410b8b2e042a078c2b701e10af60d282bc861f08640d28578838b09c40e24143861e050a1f0cd7907c110c609a8346832734fc1848192820f10440b58443017f041c0d280be867b069419e43a9834a0ea213fc1a504fd0f0e0d283c28453069411442c3834a0b0a206c1a5081903660d280d882d706940b54211834a0842214c1a508cd078e0d281e28447088c5904297834a0a5a041c1a501050a960d282a4852b069414a422f834a08ba1ddc1a508c10d360d283ba864b06941a641d7834a075a176c13b064a035c76c8eaf06320b3c17643999d5e0c642ef40e98a4203a21a8c1eb0a2e03b219dc019003a0772150c4290731029e10c8393071a029a10dc3510541085658989770435019e10a806684b3047c27e40a784c60a6c12c80a685ef265419d410b89b6042a0b9c29b032207240b9402b962a00ac021858c843b2c740d582f680ef2c742b68091043a0e6403b8055029d10a603b821c884f268421841c59af207121decabb1266168205dcd3f1a5a185c1d38d79077a092c05d433b8dea292c19d43e187920182126ce49063a05ec1fa41c580c210a40bf413188de16da030cd790c5e0f840bf402b962a0644015403d807a04c2015cb150536010c26e824d00c200ac0e2441b9626014c2d58cb9032609c205dcd2d01762c52115cb190e1a0b2a006c56b001906de0db822a867b16bc19e440f863a0f421f6c31d07f103c62cc84ff01e10cf6227847706790f0e227833d88ba0cf213fcf2904ba09fa1d4c40f0b8a0c1c0d184110b5e05ac221833d817e041a106c2d104190c3e2f0831d0b81033606687648237138408d42ed89ae178c1e141c3808a070c79442c9808613941be82ed084d09fe23b844f08ba119205dc57507da15d41c080bb04fd0b0e76c83f506ee08cc23482c2836b047c0da42c3860e11b20dac03f07261802015c1b50055096e16381dc84533a641c580b704660b2205bce990716121c74c8b1d08d208a405b825a81c3038458a429d868634fc184829c817702ec161429d88660cf414e40e18bea038217ac3190b89))) (q (q (ReplayFast.packedGroup 6 0xe640cf816b088616541ee8f3f0342265415681c714ce10ec1ec40179b1a000c2bd8e5f1c9201fc18e83191d5e09c46bc8ed916222c54696843f020a0b7400b8d3f08d23a642da814f14d6068c1768f3f05760af2041c575030a005c2da4081812211042f48350807f000c5888953007e0c4a037c00312ca2552011cb111626014c65c8d3f061209c46bc8b151a5a109403780231b7202ea037cd790825008e2438b1104e22c5414d8d2d00060c647578d791db20ccc2d38023056e0c1c08385af034611a41e8806f018a02f423c8d8d01fd01fe58c82d91635008e1998387090e0d8c1dc8022801f04f40f8800f0e1a0c6a01fc03f116a254c09e88b5065e1c342f9813d00e205b4007403f827a17fc1c9803f08aa10044aa8533116608aa039c04f057d016e4558b1b116a047c01f88a107262c740018091045a28c458a848504d5013e0278b1b007e0cbc02d816d12a5016e00e801b00322c6c0ee807f01022c7a027c8ab12e6254a007c04d0726118c04a803f00fe095c1978a7314c229c402d811f007e01fc19780030726329c169831914e6397c757870d065a0cc40408f3f163e06d41f78271009e074c0ec87591af22c5469583a504b204e4111816312a636e429085e9067225dc2fd81350836003c2428817101e3ca404884bb0105016e69f8343046e016c03980030e1a06d401f811f037606e406e8955008e0d6c09682f1077901ce69682cf06e600fc03f8003194e0c6472f8eaf1db2020479f825704e2254c2ff8db912ee3924126814d0bf6106c0a585a71d320adc1c5808c80b700fc03f80031a7e08dc1a183191cbe3abc76c80811e7e095c58a8d2b04e20b3c6bc8db9079e0f240bf83810862188c15b89530bfe25dc7248073041a016a04aca73049d023620c83db08d2140c20640839d320b0a02dc419081e0c8c234805a810329ac1c985d3162a09dc386833f078d01fe0268393003a006c00c88b5114222ac127835d03ba13ac2548291163d004e009802a80f7022c08e807b057d01f620082fa80f72554200853480ef121c0d240739a7e0b42037c21907460f4474c80c507de09ea02dc399081900f61e8830c80730fe411a831907a900de74d8eaf0465008e18380228007000c0508b1880072c7458c8003006e2c4c01ac2710ada2c440488b150e02292c1b48827057e09ac27883ab07ae17cc1d884e9016200d408782fb0352011439f82cc806f000c58c8b15005100d61ff8b1080531c042eb8977021a1e741884003963a000c01d814d1625009e58e837b0356020407640238abe041a001c00301422c62001c271163a15b4588829b0122009c0318b1104e22c741bd8011053602441ff80430046000c01080e916260afc2a24003963609c45888b1d06f6000c01483b50356075401b8b1312ee254c15f4029962209c458e837b002215b414d809107fe010c15080e901e62c4458e83ff01220a6c01e8b190569009e58c814d0e1a0fac589402385b22c62001cb19162209c458e803506f600442b68d79004634fc0ae871305360244724817b07fe010c74d8027116a00a401281ab06d603b402d82ab04760a8403b816701023ca407981b1196e0fcc2f980031a5a0e9c72f82e714d6185c0b18f3f079205fc76c85a71b720e04243839d00de1302013cb1104e22c7401a837b0ada0a6c1ff804305b22c6c1308027004a06ac1b5805b007101be0f782148073059c0d381af0a5500d658c80a0804b2c74048856d06d6018a011cb19031e06345888b1d014206ac1b58b1104e22c74048829b1632028400883ff0ada0a84021806301d200d409e83f102560ad2009c083002622cc458870d059500566dc85748027004c0128b1d002a2c6c1c68039162a0084011895302da0bdc58f84f9054d00e62118954802b0054231870d0be5005600980150e1a17ca00acb1b002a0c045358b1e802b00540b68952802b2c6c1c6837080272c6c45a832f0026118c38685f28027028458d8025163a0cbc45a83191d32397c00988b516360cbc3868a6b0be5004e0388039002600542ff8e49049a254c76c8977194e2c4c65c85211d5e1c340a0806f05be056c113844d162901be0298b1f06020cbc45a80c5047e0cd424a8f291eaa0c1c6dc80da80730cc458f8447014a0752012cb1b014209c42b6809107fe009404a806f00e6023403c807d07c60ed42ff870d01362c5401c88b5065e07540ad828f014900e605085ff16360b5c134858702b200e44a98b1300b206ac07e854b0c9e0a7a037c02501422c6c1ff8271012215b410c85ff071a0bac386809b162a01bc0918407065e033c01c84e7095612c403d8297069a0c3c1dd832b163e2b942bf80fd03d20bdc03f854b068202ac28d8b1280df02841388b1b00460ffc01280950bfe0e34175870d01362c54010806f014222d4198832d12a625dc589808701da025c2df406f85ae139c01c84eb013a028c05083ff0ada0244175830100de2c7c1f181ab012e105a051c39704d2161c58980cd01461114275841681472c7c22380fb0145033616a88b309d60bac1c68271047e01ec08d84c70a96094428686b50a91029658f858102e20e12051c4eb0a1a240c47f844b02dd0276275830503162c7c180823e81370bac1c680910ada0dec02184a506b222d419884e3060a06ac03d83e2812b009458d83ff013a) (ReplayFast.packedGroup 6 0xe44053807500860a6c2b085d900fa12d404582af000e03ca00ccb1100062c4c07884dd065e033c021801900360074025807504da098c52482f906ba01b428f84f30a1900660018b13032e03c41388219002600642b0830f04e609d404285e6809709c410c8b1300560d3c19784dd003a006c5c7829b0086033c07885e700de149c0a48217022a012c17882e1049203cc49b845680970bf402e804b01e50176589832f05f20d7c09282af04f900ae19784dd003a0a6c02180cf01e2024c04584af08420bc409182f906be137c0d380690401007613882190ac209cc05385e7012612bc21085c2803703c426e832f04e2086400c856104e6179c04984af084200aa00cc1b50416081c1c9801d003600640678523043a147c204826f126e040a02ccd3f026d015e1ee83371e7e005a025c457126e09ba01acdb91a5632e40938b15064e09c46bc862b070100ae1788040802b35e406b80150702368c6d2825708ea097a014c0ad01660b2a011cb1503da05ca010c32f019e13cc25b830f096a147c1ae401f86fa01aa00bc415017d003e1ee8f2904ba10ac1fd83c280070afc0018952801315b41b64003814209c40b6802b0012012c58f801f05b2003c01082a707ce09541ca80171e523cfc6bc8d3f02ba2c6c18e8e5f00062c4476c80231d5e0d0c23985ff02c6329c0aa8e49049a0f241f0801500ed008e050816d005600240258b1f003e0b640078021054e0e543868d3f104e397c58d8b151a5a0d0c01182711af205740b18ed904aa012c58f80171e523cfc18e800316220c6423982cf018e17fc653814d02320f240bf8e49049a017a011c0230f3e05e2011cb1502da012c58f8021054e0544588804309e2000c1d584eb00ba0704032838303d21164165400f80120b6458d870d063629c45308ed9116a02840258b1f002e3ca479f82711af234fc0ae831d1cbe007c0018b111d5e0d0c0b18ca708e62c4c65c815500a600a44b6800f12aa17fc1ca801312ce39241268d8d062e05ec14e80150046018403b4029916a254a004c009057e018a004c2d916362c4c0258b1f00520284588807f00060b640258b1f162602841388d7919720ac409c8eaf1636015c5888053002e3ca479f802b0052397c00f83270012075400781f102423b642ff839504ce34ac724824d194e18ac07985b5024e109418583e10202005401a8228801301c441380a107ae0b640258b1f162600240018b1b00ae1c340158029003e2c4407b88b3088e17cc054875b14c20dbc04f8303025e07a408080ed0bde059402c81e512da04b428a8acd073501c61b4807080ff2c5409083df03aa03b418182bf015101c6386843d05b5018e4bb895280b302a42c2809f03d204042a0402b904e1c3423185f3116222cc2a68178805303ec0148b15005622c44598299047100ae05082711af200a4695813b027201c465c812702c6000c16c8b1b01f62c540158b1f16262c4475780c1002e3ca479f87011db2021410f831d1cbe007c0ab85f301ca118c653862b09e202a44aa8e49049a109403082e312d2169c08f815f00720e54097830700b2041c13385af036616d40d1810100c600542b680b680e301c40148b1501f622c44598299047101c64bb89528057292c306854b057100a60148b13005622c44bb8952805700a458980fb0056152c4bb8952805703ec09f8b13015e0d4a014cb1100860a6c042807d01f6255429988b3053208e405082711af22c44021829b010a01f41448cb9056204e40298ca702ea058c00f80c1099a0e54005821f08e23ca416c8e5f1a5a18ac21280291622329c05082710006010c14d808500fa0a246bc8d2d084a18ac65c82b10272014c0ba8163003e03042668395035a3a6400583191d5e087c2388f2905b22c6c18e8e5f03ea07140c4804b1e7e0b0c6dc82308053012c10984131e7e39240c48022801f22d4588807112a6003c189402182da25dc19d8b12803f022400f8d2b02762c541388d790272000c0418ca702fa058c58889651c9205ec18e80811db2131403f8f2908d6008400c8db9005217ec2bd8cb900560d1c72f81851b1a169c243837507a20e841e9830708320c8c17a81a3073210a2044cb1b115625cc4a94083857e2552040c5530796007c58a8701000609ac40b880f0102007c58a8a4b0e0220ac0bc879f0f3a152c51b80eb12a502060e581cd12b101fe050801700962c7a037c23d16de091a00fc01f00de2c4a03bc62300ed007e010801f00062c44021808901160a6c03781ef056901be03d8b1080bf3a6402f40399d5e00e202fc4870b820ddc1d4405d80ba017c0e0404b932a0b92023c9370696069a01fcd3f029604c41e94017857e01fc18e800306323abc1388d791db22c440378e4902f62c646dc870d194e0b4c09c803f002e15ec4a98e5f12ee0fd45898cb90026014c06080c302ea36340b184f101ae17ec2d3803901023a6430a84690106121c2e08399081a3cfc4ca82e4802f09c458c803f1af2000c65382d302722c4438685f31b7201bc724817b00fe0c7418c8eaf1db207fc2bd8955008e254c72f896712ee0fd45898cb90026014c0ba8d8d02c613c413585fb0096169c01c80170b7e203c4dd89bd011a000c03f8b1105ba010c17980de811b34ac0c28375090e0f4423481a30576023401a8e98811b000c18c8eaf0b82)) (q (ReplayFast.packedGroup 6 0x15b4001800500a20dac008861100aa0a1c024839f0892066410d84ce80032c4400180051632003458a802d163a003c1ff827101220cbc38680510002078401281a7052604240094001801600047248b1100062c640068b15001e397c2438271063a35e4695813b02720c9c386817b1d5e3b6465c862b024e329c1b983e1070e001c01e81a3030e005c4588a2d116600da00bc003000a2c640068b15005a2c74007800107fe004474d8501065e292c695870d00a2014c02782f7163e00ac0ef841907ce0514018805e802b003c58d401381f2038a007c8ab075d0036001800516320004028801500f6003c280800c801f2c6c2bd400d89ba00b4011819100661004202400786660e1c01c4005962200144bb8008800b36e400289731156254a002cd3f003a0004724800b04e235e40ae8cb9074e058c2fd838702f60ccc0018ed91636397c18e848707a2009c00b8b19029a3a642e081770346061c0068419000a34b419386f5104e003c193800300022c6c1978271019e35e40ed8393009a06d410583fd000e36342f183d3051613fc205824e801f003c1e985e31b1a004a007c5b509120b1c0658b1e800b34fc0008e49001609c46bc815d19720e9c0b185fb070e2c6c18e8e5f090e0f440bd8333004e005c0a68ed91d3217040bb81a3030e003420c814b0412010c00184dd003a329c029807b029e0014019803f097a13fc10280211b1900360008b1b063a002c7248e5f090e3a642e08b1d0632000c26e832f1db203d4014800d04e2000c58c8b1d06323a6414d800109ba0cbc76c8995086a0bdc459803500320ff40038eaf07b2068400f800e8033000402182710536000c26e832f0552076c1ae806b0031003600680410036003c0d08eaf07b1003612e819f04e2000c000807b00860a6c26e832f1db23abc1ec81a107ba003c05f856b085e00341be819502a63cf2014ced900022c6c18e800b1c92397c24385c101ea3cfc2ca8415017e068475783d88037010c138829b000600340ca400780062c7400380f104e20a6c067801b036a082c14081b6802f002c0008e491cbe121c58d831d04e23b6458a8d2b064e052c20c824502ee068c0c38a4b0df200ec58a8d2b00020c9c138814b0832002c7248e5f090e2c6c18e82451db20c6400b8cb9162a34ac000832704e2052c20c800b1c92397c2438b1b063a09146538ed9005e0e640228f3f16322c5421a82f711661be401482da808b2c6c0008003058e0ffc1388319162a0c9c695831d1cbe32e40298e491af23b642ca8415017e068458c80730b6a3abc0ce8d8d002500be00083ff04e215b418c832700062c6c197831d1cbe014c7248d791db22c7c79e825d132a10440178ed9073100be2ca827f017e13541be82ef005e06841b285b51d5e06740c08d8d03d2021c04c806705d1005e74c80f51632005c37c8f3f132a10d417b88b3006d005e2ca801703423abc1ec403b963a3a6c008802b163226545358b1d07fe0bdc17f88b300b600d4009402b9db2002c0008e491cbe121c58d831d048a03d41ff80910ada2c54001832f163e3cfc1638595082a2c647578017009601141ec81a11d863b140de8253127e1db4287802b03860cf201bc029047100d60fd823880630de46c64027874200da00ac271163a00441ff8026801709c46bc800b006234b400a824b1b7215d45888ca7084900560058cb9006234b409382711b1a36e4315801480672c6c19781f88063002c01a8b1900162c4c0018031029a2c740168b1b0af500c60058cb91a7e0e9c0b0801d87ee2c42005c97700130afc4a9400380062c62000cb1900020cdc58f4001800217fc58e814d00762c4a000c5ff163a2c540f98009000216cc10c8827162200440258b1312ee194c06880c8800317fc58e8271000610e42b6801d001608bc152805d16360cbc27c8b1107fe2284265804f006606ac0b281df0001002e0058897075d002e2ff8b1d0ada007458a81f30dea002c2978b1107fe0eb41ab82fb09e1002e2ff8b1d1636110418e8003003a0b1c72f85811b1a09c46bc8d2b007632e409380d7027604e40b1856d008e10e4757800b162a07cc52c86f5064e3a6c76c8295076a15bc4508b111e7e023c653862b07fe0dd41f08045009e06242da83470ad2188c1bb803904a604a423481a3030e104402f81431d6e135c02b833d03423ca41ec80311b72016202fc2711af20dd46dc83d2808f02d4023401d80762c4a004c05f00ba17fc58e8271162a07cc52c86f50ada2c6c22080610bfe2c7458d844103e600740018ae50bfe2c7421c822f162a15b415286f516220022030c04b04860904151810f0642079c45b895480bf00ec589405d912e0eba015cb15059a00ac142404b8dea16cc2f4882706ce0a8c0f5400996360cbc1388329000213c40b6800904b5011658a86f5020210dc11081b3008a18f2023cb1514b21bd405c80e101a600ae0878182803b17a411281ea80332c4c58c800704e20a6c10c838d0726029c13d8281003200ac137834f008d00660018b13000e006413880f109ba0cbc10c8b11019e010c14d802b05f60ff4025838d05f20bc403680790492099400e82470b1213cc0fc81468097000c5898007005609c410c829b04f2006c03d80f2803b043c2cf8591088a0eda003c0f1065e09c44b489650846042c0ed8b11071a) (ReplayFast.packedGroup 1 0xb190142000458989770011000600a8b11001a2c54001800516320cbc280802d0002001c38684f0800f2c741ff82710122)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008840000008080001400000000000000044020000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008840000008080001400000000000000044020000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008840000008080001400000000000000044020000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 86, 90, 154, 156, 175, 183, 210, 215, 219, 229, 235, 250] 0x400082008840000008080001400000000000000044020000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
