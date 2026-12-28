import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x19231c44849)) (.fork (leaf 0xd618c2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x110a1f)) (.fork (leaf 0x10f19b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14624c42883) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ca38c32863)) (.fork (leaf 0x1822c456831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1f23846c8d7)) (.fork (leaf 0xfe1dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f418821) (leaf 0x60040)) (.fork (leaf 0x1622a453829) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbd5732e4)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1e234464851)) (.fork (leaf 0xe21b434831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x15229451885) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d638c658ab)) (.fork (leaf 0x1922a444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb2d5e2ba)) (.fork (leaf 0x17e2dc53837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1a624c29813)) (.fork (leaf 0x1762ac5182b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ae2644b817) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xca58d240)) (leaf 0x400608be1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 100 [99, 68, 36] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14e23c44887) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1a2334648c5)) (.fork (leaf 0x1762cc51893) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f236464859)) (.fork (leaf 0x1f21e434859) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xca12422805) (leaf 0x10a20c02803)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15369f53c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xc357f2fc)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea354698c5)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023fc788e1)) (.fork (leaf 0x15229c51887) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1fa3b45686d)) (.fork (leaf 0x19a27446885) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf216424819) (leaf 0xb8569236)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x400708de1b836068060)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd219424829) (leaf 0xd159b244)) (leaf 0x3883906a0cc18a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 9 4 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1da1f43886d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3105209411822042804) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x15a29446885)) (.fork (leaf 0x1762d459893) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1b235464899)) (.fork (leaf 0xf21dc3a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7c078)) (.fork (leaf 0x1622a444829) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc057923a)) (leaf 0x1822fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ae35469853)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x19626c4788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb55632c4)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x820f41081d)) (.fork (leaf 0x1da2b45588d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1f23d46c879)) (.fork (leaf 0x13225c4a819) (leaf 0x124641274))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xcdd94242)) (leaf 0x19a32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 4 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1c2344678c9)) (.fork (leaf 0x108a0f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a454869)) (.fork (leaf 0x15226444885) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1847012aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45588b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a885) (leaf 0x11d633270))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xc6d8630a)) (leaf 0x1fe2fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1be35c698c7)) (.fork (leaf 0x10a175) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e4788e1)) (.fork (leaf 0x1ce2a453887) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1622444788d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbad6e238)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf21a42c849)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x123896)) (leaf 0x1ae32463887))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 60 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 3 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1d234464849)) (.fork (leaf 0xfa1b43584d) (leaf 0x124898))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023f47d8ed)) (.fork (leaf 0x13a26c4681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1de39c718c7)) (.fork (leaf 0x12a22442883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1766e52a2))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1f23646b899)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x6604c)) (.fork (leaf 0x1d22c4548a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a626c49883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbe57523a)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x10e1d1)) (.fork (leaf 0x1e21c428831) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x15a2a452885) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13623c4688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xb3d60234)) (.fork (leaf 0x16e29c4b837) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1c237c4f85f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13225c0c817)) (.fork (leaf 0x1622b45588d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc74879)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x121812)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1c43782f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1c629c528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23c4748a9)) (.fork (leaf 0x15222443885) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023fc708df)) (.fork (leaf 0x1ea2d459835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6989b)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x9a11406805)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2744a885) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc4581300)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ea1f43a835) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023f47c8c1)) (.fork (leaf 0x15e2a453827) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15a2744680d) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb9d6c2d6)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1dc3785f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xa213424845)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1762744d893) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xd259d338)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 2 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762dc59833) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1f23846c899)) (.fork (leaf 0x1f21e43b859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16a2744a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x11e88c)) (leaf 0x1822fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ae34c49853)) (.fork (leaf 0xfa1e43a855) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1ca2b452885) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a24446885) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11b806)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b22644a889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21c434865) (leaf 0x122814)) (leaf 0x19231442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1c234466891)) (.fork (leaf 0xe21bc34831) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15226448889) (leaf 0x108609264))) (.fork (.fork (leaf 0xea15429845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a2ac4582b) (leaf 0x15a6ad558)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x112a23)) (.fork (leaf 0x16e27c4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea19431825) (leaf 0x120810)) (leaf 0x1171bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x42004)) (.fork (leaf 0x15229c52889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e23b468871)) (.fork (leaf 0x340580a012223044010) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbbd702de)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622b454891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x17626c4981b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd4da2246)) (leaf 0x19231c43847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1a232462889)) (.fork (leaf 0xfa1c43686b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1161fb)) (.fork (leaf 0x11519b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1d239c718a7)) (.fork (leaf 0x14621c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1d638c35863)) (.fork (leaf 0x1e2304588a9) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xc3)) (.fork (leaf 0x15229c44829) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1a625c49883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e238468851)) (.fork (leaf 0xe21a428831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x15a29451885) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x111189) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11a804)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1322540c815)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e25c49817) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xcb58f240)) (leaf 0x400608be1782e050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [67, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(bitC h 3 1 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x1a233c6388f)) (.fork (leaf 0x1de1c437867) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d2394648a9)) (.fork (leaf 0x14e25c47887) (leaf 0x105603404))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x10d1b3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1be36c698cb)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x9211404805)) (.fork (leaf 0x15e2b4558a3) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2644a885) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1ea35469895)) (.fork (leaf 0xfa1d432835) (leaf 0x128820))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x2023f47c8f1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23bc7586f)) (.fork (leaf 0x15a2344280d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb8d6a2d2)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1622bc5588f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b627c4e89b) (leaf 0x128649490))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xd1d9c336)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 2 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1b43284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023f47a87d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1c236464899)) (.fork (leaf 0xf21dc34859) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d22a444829) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x16a2644a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xc157b2f4)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1aa34c49853)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16a2b452885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xb65652c8)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x2023846f8d1)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x15229c14827)) (.fork (leaf 0x1da2b45288d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023e46c879)) (.fork (leaf 0x13225c44819) (leaf 0x124e42482))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xced96242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 1 6 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc36831) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1c62cc558a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1922a444885) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x119882)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xae12423807) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x10d1f7)) (.fork (leaf 0x10e195) (leaf 0x11de34466))) (.fork (.fork (leaf 0xda19431825) (leaf 0xc7d8830e)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1e43b857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e4708c1)) (.fork (leaf 0x1ce2a453827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1e23bc68871)) (.fork (leaf 0x1a224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbb56f2dc)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe21b42884d)) (.fork (leaf 0x1622bc568a9) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62744d81b) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xd45a1246)) (leaf 0x1ce32463887))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 3 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x18a25446885) (leaf 0x130830))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x19231444885)) (.fork (leaf 0x16e2d459833) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f23846c8d5)) (.fork (leaf 0x10c177) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x73)) (.fork (leaf 0x1d22a452829) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xbf57723a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1121d1)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15a2a452825) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb45612c0)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1151df)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13a844))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xccd92242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 1 2 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 8 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1de37c6788f)) (.fork (leaf 0x1de1fc3786b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1c629451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1922a444887) (leaf 0x106605408))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023f47c8f5)) (.fork (leaf 0x16a2944a835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1f636c6989b)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x11e21c07807)) (.fork (leaf 0x15a2ac5188b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a25442815) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc5d84306)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x15e27c4780f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11c808)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x19231c24847)) (.fork (leaf 0x1de2bc5588f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1762744d88b) (leaf 0x12964b494))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xd2d9e33a)) (leaf 0x19e32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1a23346588d)) (.fork (leaf 0x1de1c43786b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e27c4d88f) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1f23c4748e5)) (.fork (leaf 0x11e22443883) (leaf 0x131832))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x16e2cc51833) (leaf 0x17d6f32a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23644c859)) (.fork (leaf 0x1f21e43a869) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13a2644a885) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10815f) (leaf 0xc257d23c)) (leaf 0x1fe3045f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb215424819) (leaf 0xb7567236)) (.fork (leaf 0x17e2ec5989b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x16e2cc1b833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644a819) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xd0599244)) (leaf 0x1aa33462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 5 2 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 27, 89, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1c234464891)) (.fork (leaf 0xe21bc28831) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1922a44c889) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ee2dc59897) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1181f7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc958b240)) (leaf 0x2023045f841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc2b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x5b036)) (.fork (leaf 0x1622a453889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1e234458871)) (.fork (leaf 0x1a626c4a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbc5712e0)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23643c859)) (.fork (leaf 0x1622b454831) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xd55a3246)) (leaf 0x1a232463849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 2 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [99, 104, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1d2344648c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1141fb)) (.fork (leaf 0x11419b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239c718c7)) (.fork (leaf 0x14621441803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ce38c33863)) (.fork (leaf 0x1e22c456831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x43)) (.fork (leaf 0x1d22a453889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1a626c4b893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbdd742e6)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1e238468891)) (.fork (leaf 0x1e21c436831) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb355f2bc)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6785f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0x420740c815)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23dc7a879)) (.fork (leaf 0x16e25c49887) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xcad8e240)) (leaf 0x400608be1782c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18e23c44887) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1c2364688c9)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b23244c859)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x3205404805)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2644a885) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc3d8023c)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1d432855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023fc708c1)) (.fork (leaf 0x15229c51827) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x19a2b446885) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xb85692d0)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x820fc1e83b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xd1d9c244)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 5 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 2 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1da1c43684d) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3105209411821441004) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213424811) (leaf 0x1d232454889)) (.fork (leaf 0x1762d459833) (leaf 0x179eec2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1f21e43b875) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x7f07e)) (.fork (leaf 0x1d22c454829) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13225449885) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1b635469853)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x15229442825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x15a2744688b) (leaf 0x10be10266))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb5d642c6)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2023846f8d9)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1c628c31823)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023e474879)) (.fork (leaf 0x1b22644b889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xce595242)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1e2384688cf)) (.fork (leaf 0xe21bc36851) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19226444885) (leaf 0x107607262))) (.fork (.fork (leaf 0xba15429845) (leaf 0x119802)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1fe3846f8db)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc758730c)) (leaf 0x37c3f85f8ba16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1e43b867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023e4788c1)) (.fork (leaf 0x15229c43827) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x114a27)) (.fork (leaf 0x1a22444788d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbb56f238)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1d2394718c5)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x19a32c2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1762744d81b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xd3da0246)) (leaf 0x1ae32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 3 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 2 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1a232444849)) (.fork (leaf 0xfa1c436865) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023f47d87d)) (.fork (leaf 0x13a2544681d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de39c718a7)) (.fork (leaf 0x12a23444885) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x15229444885)) (.fork (leaf 0x16e2d459893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x108177) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x70060)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a62cc4d893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbed7623a)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1101d1)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15623c4688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb4561234)) (.fork (leaf 0x1ee2dc53837) (leaf 0x158900))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x16e25c1b817)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e47a879)) (.fork (leaf 0x16e25c43817) (leaf 0x12363f272))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x121892)) (leaf 0x400608be1782e0580a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 100 [104, 68, 36] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 4 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1be33c6388f)) (.fork (leaf 0x1de1fc3886f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15226444887) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023e4788e9)) (.fork (leaf 0x1ea2d452895) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b634c6589b)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x6a0940a805)) (.fork (leaf 0x1762b4558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2744a885) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc4d82302)) (leaf 0x1fe2fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b235c698c7)) (.fork (leaf 0xea1942a835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f4788e1)) (.fork (leaf 0x16e2a453887) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x13e2444780f) (leaf 0x10f617268))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xba56d2d8)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc3783f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc5588f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x13a26c4981b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xd2d9e244)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 2 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 9 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x19a32c4584b)) (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1d239c648a9)) (.fork (leaf 0x3105209411822042882) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x16e2cc51893) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23846c859)) (.fork (leaf 0xf21d434859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16a25449885) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xc1d7c23c)) (leaf 0x1fe3045f8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1b634c49853)) (.fork (leaf 0xfa1e43a835) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a29442825) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b886)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x13225444819) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x122894)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 5 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1e2384688c9)) (.fork (leaf 0x1e21c437869) (leaf 0x12681c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1922a448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb155b2b4)) (.fork (leaf 0x16e2cc53837) (leaf 0x188709610))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x15e23c1780f)) (.fork (leaf 0x1d62b45582b) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1141f7)) (.fork (leaf 0x16e2644b887) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x120890)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee35c69897)) (.fork (leaf 0xf21dc33837) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x4e01c)) (.fork (leaf 0x1d22a4538a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1e23a468871)) (.fork (leaf 0x1a625c4a893) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xbc571238)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1ea394718a5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1b634c2d853)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x17626c4581b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xd4da2342)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 3 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43584d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023f47d8f5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x11a22442883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf21d434865)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1b235c64899)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x12a824))) (.fork (.fork (leaf 0x18210418821) (leaf 0x64048)) (.fork (leaf 0x1d22a453829) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1a62cc4b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x1e21c434831) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x113189) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11a884)) (.fork (leaf 0x1ee2dc53897) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3846f85f)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13a2540e815)) (.fork (leaf 0x1131ab) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16e27c4b817) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xcbd90240)) (leaf 0x400608be1782e058040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1c43784f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3185309611021c41006) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023e4708d9)) (.fork (leaf 0x16a2cc4a835) (leaf 0x180efa2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13422805) (leaf 0x11221404805)) (.fork (leaf 0x1762bc568ab) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc458123c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d42a835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xb956b2d4)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1622bc5388f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x13a26c4988b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xd259d244)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 2 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 9 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1c43786b) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f47687d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1622b4548a5)) (.fork (leaf 0x1762dc59893) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c236464859)) (.fork (leaf 0x1f21e43b869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1161f5)) (.fork (leaf 0x13a25449885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11e80c)) (leaf 0x1fe3045f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1e43a865) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x10c611420))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb6d662ca)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xfa1d43685d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe21a418829)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23a46c879)) (.fork (leaf 0x1b22644b819) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xcf597242)) (leaf 0x1aa32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1e2384688cd)) (.fork (leaf 0x1e21c43786d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15222442809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb0559232)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf35df258))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x12223c0880f)) (.fork (leaf 0x1d62b45588b) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1111f7)) (.fork (leaf 0x16e2644b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea19431845) (leaf 0xc8589310)) (leaf 0x1121bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1e43b837) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x2023c4708c1)) (.fork (leaf 0x1ce2dc53887) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c476871)) (.fork (leaf 0x1a22c44888f) (leaf 0x13583a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xbbd70238)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1822c4568a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xd45a1340)) (leaf 0x1ce32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 3 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 10 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfa1c43684d) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18a2944a885) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x13a25446885)) (.fork (leaf 0x1762d4598a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc3a869) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf3)) (.fork (leaf 0x1d22c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x115623444))) (.fork (.fork (leaf 0x10915d) (leaf 0xbfd7823a)) (leaf 0x1fe3045f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1131d1)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16a2a452885) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15626c4788b) (leaf 0x133836))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb4d622c2)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x116a2b)) (.fork (leaf 0xfa1ec3685d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23d474879)) (.fork (leaf 0x13225c4a889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xcd593242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 4 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1fc37867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a464869)) (.fork (leaf 0x15224444885) (leaf 0x106e06262))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1ea2d452835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x107145) (leaf 0xb21240c809)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc6585308)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1b235c69897)) (.fork (leaf 0x108175) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f4708c1)) (.fork (leaf 0x16e2a453827) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fe3bc738af)) (.fork (leaf 0x12223c46889) (leaf 0x110619268))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11c888)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe21a428849)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x123816)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1c437867) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12e23c44887) (leaf 0x1318b2))) (.fork (.fork (leaf 0x107151) (leaf 0x2023fc608bf)) (.fork (leaf 0x16e2cc49833) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1f236464899)) (.fork (leaf 0x1f21e43a859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16a2744c895) (leaf 0x13783e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1b235469895)) (.fork (leaf 0xf21d42a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1fa3b46686d)) (.fork (leaf 0x15a27446885) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb7d68236)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfa1d41e835)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b226444819) (leaf 0x13b846))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xd0d9a244)) (leaf 0x19a31442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1c234464851)) (.fork (leaf 0x1e21c437831) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x15226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xb255d2b8)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xa212423845) (leaf 0x3205c0a813)) (.fork (leaf 0x1762ac5188b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16e2644b817) (leaf 0x139842))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc9d8c240)) (leaf 0x400608bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x5d03a)) (.fork (leaf 0x1d22c4548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a625449883) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbcd722e2)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1de3a4738e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1e2304588ad) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10f1fb)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xd55a3344)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 7 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 10 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8065ec8201958e2f6a00ac1df002b00545f441df83be08060fa8bd283bf077c100c1db1785077e0ea81df84022eca007c125001d075609281d583be2e82092c12503ab067c5c6412583aa04960e9812583a204965bb812596f204965b6812596de04965af8125969604965a28125954e2d1a007c00f024b077c092c201024b0054092c1f5024b076c092cc39024b0374092cc19024b30dc092cc23024b3084092cba1024b2ecc092cbc3024b2f4c092cbe9024b300c092cbe3024b2f94092cbd9024b2f6c092cbd1024b2f04092cbb1024b2e7c092cb97024b2e64092c1250407181c53d40dd802a03760ea80dd833e03760ef80dd840203760ed80dd83ea037601380dd81ba080e070820397ce080e5bb82039802080e5c682039836080e5d0820397fa080e5d9820397c6080e5e18bd2802b0054101c1f517a9005600a820383b62f1200ac201002b00545da420183be08061008ba483bf077c101c19f171d077e0ea81df83be2df20eac1d303ab07545b041d396b2074e0ce8b5a81c30384604400f801e074e0fa81d383b6074e00a81d38402074e0cf81d383be074e60e81d3983e074e60481d3804e074e60081d381ba074e5f381d397aa074e5e281d3976a074e5d281d3971e074e5bd80e196da03865588b6e81bb302406ecbd901bb2b145ed40279812009e5f7802795922fc2007c027001f0804007c015001f07d4007c1db001f067c007c1d5001f3014007cc07001f2fbc007cbf1001f0374007cb8f001f2e94007cbb5001f2f14007cbd5001f2f9c007cbe9001f2f64007cbd3001f2f0c007cbb3001f2e84007cb8d001f003c070cb6101c32ddc070c0e116d9003e5ac800f801e2d6a06ec1df01bb075406ecb7b01bb2df406ecb6f01bb2d8406ec0dd16b5009e0e9802783ea009e0ed8027802a009e1008027833e009e0ef802783aa009e0e8802797d6009e5f6802797b2009e5ea8027978a009e5da80279746009e5d28027972e009e5c7802796f6009e5be802796da009e5b18027804e080e5a28b4a8403067c100c2011721067e5c2819f833e2e1a0e9c1f503a7074c5eb41f5979207d60018bca83a7076c0e9c1d3178d076e5dc81db83422eea0e9c01503a7074c5db4015841600561008015974e00565d48015972e00565c88015970a005600a8b8683a7074c0edc20b1755074e0ed81d383a62e520edc1f503b7076c5c141f5840607d60fa8b6a8407083c101c20316ad083e7ad820f9eb22d0a105c1d3041708045c941d383b6074e0e98b8083b707d40edc1db16d107d610181f583ea2d52101cf5904073d5c5a0420183a608060ef8b7e83a7076c0e9c1d316cd076e0fa81db83b62d4a0facf5703eb3d5459f41df83a6077e0ea8b6483a7076c0e9c1d316a1076e7aa81db9ea62cf20eac1d303ab07445a741d39ea6074e7a88b3a83a33d440e8cf4f167107260e48f0c839f072478541cb9e1207265468f068017002c6e541c7801637220e1c00b1b8d07060058dc4837f002c6e141b79b82002e5418dbe80130024005cb05001506c600481b19606002a003c009000f2c040054005800a001e57d8006835f00140d7caf9000d06a600281a995ee001a0d3c009034f2b4c0054003800a000e560800680030004001cabd0005069600081a59576000a0d1c00103472ae400141a18002068655b8002833f00040cfcab300050676000819d955a000a0cdca8f03372a1454f4199951a06665418a9c832f2a140cbca8f1535064e5418193951a2a620c8c9410015063e49f800a831b24dc0054189926a002a0c2c9090015060e482800a8303240c00541779202002a0b9c8f9001505c6479800a82df002c0b7c8eb0011056e005815b91d200220acc00b02b3239c00441578016055e472800882ab002c0aac8e30011054e454800682a3229c003414f90f6001a0a6c879000d052e43b8006829321d4003414390e6001a09fc86f000d04f6436800682772194003413990c6001a099c861000d04be003812f90b60012096c007025b21640024129800e04a642b8004824f001c093c8550009048e003812390a60012090c00702432144002411f9056000a08ec62f0015046e316800a822f187c00141158b1a001a089c589000d04462c38006821b160c003410b8b02001a082c57f000d03be2be800681cb15ec00340df8a96000a06ec51f0005036e1fe800881b30fe400440d787ee0022065c3f1001103261e48008818f0f1400440bf8782002205dc3bf001102e61da800881570ebc004409d801202761d5800a8137002404dc3a70015026600480998746002a04bc379000902561bb800481270dd4002409186e60012047c371000902361b7800481170db4002408986d60012043c369000902161a8800481070d2c00240818692001203dc345000901de1a1800480eb0cfc0024071865e0012037c32d000901b6002806d8656001a035c00500d70ca40034069800a01a6193800680cf0014033c325000d019600280658646001a031c00500c70c84003405f8602000202ec1a30001016e0ad800880b30554004404d82a60022022c1510011010e0a6800880830524004403f8136001201ec099000900ee04b800480730254002402d81260012015c091000900a60478004804b0234002402381160012010c00100430204001401580ce0002007c0450001) (q (ReplayFast.packedGroup 6 0x37841e8c7f907a31fb454b400d806a0036009800d801a2a521aec35d07a10f6e323869687a31bdc54043cd8ea629f21e5c6f707150f260028196878f3c641e3c4791e350f167a18f44878711dc25543c19e320f061598f1a877f00f40c943bd817a0cf21ddcc9d077719bc64f43b98cd62a5a1dbc3e7076f0fac1dbca91076f24bc54343b58a2229e21d9c19f04150aee6e682bb8fbe373a158cddf05633784158c2b105770aec54a43b18b6e0ec62de8196875f04ac06bc0b714f102ee22780bb889602ee06b80bb8176066217eca8905fb0bdc17ecaa905f90a7e207829f88220a7e14f86d684e709cc1d7c0d101fd0e9605081f8855f0f8c157c2af150d09ce1cf827381fa09ce55f83a484d309a4139c273075f2a041d7c79914f9027e061809f813e041a1d6c7e9075b1fc41b943a1910e0e86448819683170e840c5c9af14f9061e0c3818b83160ef20bfc17f03310eae30b8a7a87530d7c0c943a7813e0e96058819287470bd45444025804a0e8e552803687430acc1d0c47f1521009653c8025804a0e8601d8030826b04d453d439f81fe0e7e5518102843b087453e438f89520e3e58384a4871b1294548438b8c8e1b5a1bec5310d2d0dee445837b90fe065a1bcca7b06f3184c1bccb0f0c2104ae0958a7a86eb05bc1bac15506eb10ac1bac37515250dde53e83778e0e0dde3d28754858b0b14543437592da0dd64b8819a81bf29fc06fca7b01bf17b406fc61101bf037c3be43738bc60dce2f68a9686e329ec1b8c31306e3065c1b8c5e90c250ae632f82b886df045c1b7c8b9152d0db62a9836d8ab62a5a1b5c56706d3257436b436790760d9e41f844a86cb2a2c1b2cb2911bd0d760da835d8dee0a221abc31108950b060d682c086ab29f41aaca7f06ab1c1c1aac28306ab1acc3c1435184d20d4618a83518e0e29fa0afc15f06a305a4190434f95160d3e417834f9172237a141ca7d05070a0c3aa434d9522299a10cc21914f90d2e332834b8dea1a7a1a4ca7906932aa4019c03314f10cde19b8e70868f0cdc7374335866a3b321a2c3351d9d0d0e19b8e7286830cdc73a433f866a3b4219dca7b067317c430843379cd60cde0d78e6c866b3b2419ac1b11d950cce53e833384c20862171c6b305c50c9e53e832784c20c9a198c261066329f4198c261066309a4198ca7f06631c1c3a9430186023a22197c3011d0d0cb61808e8a86570c0474643299de20ca62158ef2864f11dc10c432594f60c961898325832e0c962f4860e8647001c1de4321883e0c8620b8198862b1e0453f43138b320c4e2d78196861706a4185c45906790c2636b83098dc20c260c682e285ff2a4c17fc4f505ff0bfc184c41f03310c1e2f98a7e860b1b5c182c6e1060b0634182c95b03350c0e1ae830386aa064a0bec66f02fb05f453e43019d060c060028e8485ff13d417fc0d709f10bee20782f285d722fc0cb42e38d56066a03cc07905c701cc54a40c981920662167c561103d015602a82cf8a6e29e2166c95f059b104c54442cb88a20b2e57a844c82930524164c0e5032d0b1e0a48196858306d4160c6470d3d0a0e14182b98cda066a15bc0a914f50ad641f8a8a8567269c159c99f056729f4159c48715250abe1f282af87ce0ab629e8696853f159c544429d8cae0a76321819a852f02bc07e42958c960a5631e819a852712dc149c9f915250a4653f829193e20a462fe8780850f13ec549428589f22a4a141ca7d0507197c141c7090ea909fe7a68f5c80030004722427d8002390a13bc0011c8109d60008e3e84e3000471e40dd81ba342a137c0dd1a1109b606e8d0684d70374682425f81ba340a12ec0dd1a01003e0078c9a84030804641425b8402320212cc20118fd095e1008c7c84ab080463d41a383463182125c1a318bd09260d18c5c848f068c62d42458346316200ac015189d090e00a8c4c83bf077c618424183be30ba0eac1d517f508fe0ea8bf8816702cc5ef423d81662f720fac1f5179d08ee0fa8bcc83b7076c5df423983b62ef2092c125175d082e1058b9c846f082c5cd419f833e2e2a11ac19f1711074e0e98b5e8467074c5ae41d183a22d32118c1d1169508be7a78b36845b2a3c4ca4037806e29e210fc21f14f908ae41d8a8a84532a04114c24d0519089e53f82278be2089e4f8877c844b2a14112ca79044b2a24112c2ab0fc1088633182218cea066a10dca87043720dc10dc84504372a2410bc2990589084e20e8213884a0662000ce390003000471d40dd99fa03760d28cfe802b077c00acc35002b005406e420f81a6083e06a820f94fa083e0c9820f8b9a083e0d4819683bf07540efc1df041d00560ef8015802a300a0eac0b303ab07545f041df83aa077e0ef8be481672f64059cbdb015b02b4059ca7b016716b4059c0b314f1083e5ff820f982a083e60b820f804e2fe20eac1d5041f07d45e841d583aa083e0ed8bc083ab04940eac1d5176104961058125824a2e7a105cb9704172e6403fc07f041715a453d407f80fe082e2b28a78801f0804007c00f1909080663b8201834e31e2007c00f0403319c63a400f8346003e0078c62834731540d1c1a318ad003e007820183be080600a820198a2080662982019876080661e82018402082e5f1820b9806082e06e820b9866080e6108203959e308a06ec0dd1831080661e82019876) (ReplayFast.packedGroup 6 0x8ca1f7cceb024b049466843eb99aa04960928cb6878f32ec092c12519410f066528125824a322a1d9c125191d096e638825a84b331bc12c42578766095a0facc6b04ad049609281f487670494636424b9896092a1a3cc49049509266238248868b31141244247868a091a0edcc41048d04960ed8124868b310c0edc1db184907560ed8c2881c30754070423f847e03820edc1db18150d0e60781db83b62fca1a0c1db17ed068e0d183b284ff3d2413f422f966608ba19fcb35045d07260e48424839f073c24641cb83960f020e4c1c90859073e0e784928397072c1e34337866e10fa19ac335092d0cbe19783ea866f0cdc2214335866a1262197c32f07dd0cde1a0833e866b0cdc1a2432f865e0cd21a0cebd08910cde75d849c865f3ae41f8432b86561152196c32d08ad0c0618084a084df09bc24f432b86820caa196c34306590c0619b830084df09bc197434186823a021a1c3431cfd0cde19b8e7c84df09bc73d434187ee0d021a1c3f506850cde1f9833684df09bc1a343f79cba11621face5b08c50fce72c83f284df395c25241b79b6206da136c46d086d09ae237846884bf11c4235425d896a12a212ac4b707e9091625382459af612b211ecd530975037606e843a847709bc243423984da122211bc26b098108d612f84c284670fdc119cce704b907d66348254824b30fc12240b3824a02ca0edc1db0479049609281f483b708cc11d4125824a076a119c23904672eb4119c23704672dc411a422f846608be1178b488a57104c54344d586be135653e84d589a213561ac84d5832613560dd84d5892a0872208cf4708233d2413f43bd8a7a13521d7c1a907790e3e2b383ae830f14f42084007800e061a1c5c1b50715086e41d821a86930e3c548419d869200da023c19d008d100e004840289eb13d454945298f0a29fa0d2c1a50de5149e3be8a7e8a4b1dfc53f42f985f22a22251c4a31521148e5238a928a43184c53d4031806229e228fc74f14f914763c18a7e8a371d3453e45198eae29f228bc75514f914563a88a7c8a27183c53d451191be2a2a287c005115d1426001858e841f031410745078362244a282c1af10f9140e4088a8689ef13dc54944fd89fa2a4a280c817150d13ee00388fc85170a2c540428f851e2a02255c4ab15210a261448a80851b0a3454044f98c2229ea279c60d14f504c60988a7a85ef0bdc544433d83520cf201ac03514f100be0178a78834306842bc44ef902a2a1a273c80f150d13964068a8689c306f4270c71914f902ae055819889b7207c54442f5815e0bce02980fc85270a4c53f41d39512074e17a81d385e6074e18b81d289af249426bc91b0335135602a84d58a6a135604f8a7889a3030c268c0d1032513360d4886689972a1c265c361042f0c4410bc053042d132613084c994fe13264f58a92811f021c047c08f05f9131e54884c79526131e23b84c7850e131e21c84aa898b2a44262c47708290ace15c869e83170acc0c541a383462dca1fbc3f71a21130e1fb8d1289830fdc68a44bf9ad235b225ecd691add12ee6b48d6a896f36446ca44b59b22365a256cd911b250fd61fa8da489530fd46d344a787ea368a1f9c3f31cc912961f98e6289433a3c749449f9d1e3a421f8c3f11d8512761f88ec487df0fbc76b449987de3b621f5c3eb1dc1125e1f58ee2878f0f1c7894493878e3c521e0c3c11e3912361e08f1e87d30fa4798448b87d23cca244c3f71a2d121e1fb8d18890735a46b8447f9ad235ca23ccd691ae911c66c88d9888df36446cd446d9b223672235c3f51b5111a61fa8daa88c70fcc733445987e639a222bce8f1d2911567478e9688930fc4763444387de3b6a21fc3eb1dc910ee1fb8d1a886f0fd46d6442f87d23cd200ac015192d10b61e38f16884b0f04790400f801e32ca211c6ff08471c0422544218d761086357819a82bb0574210c16503311076042841d80ee040a159c47905670acc548441b885a106e21781988833104c20ccb2508330edc200441589522a42209c8971515104629a84118a82104653c8411814e03f2200c4a315210ebe53d83af80fe0ebe2b183ae87ff02b41ffc72d07ff05b40f943fd816a064a1fdc11d03350fe62f8831482230434088c11106290b6632482d98abe1b5a168c14505a302a407e42638bd2098e2f8819684871c1c399423184c608c63d88a7c84172a44105c3ed0945080632682018c8e07ca0e9c2d103a70b6454a41d18d561b7a08cc1190325067e15c875481c30384608400f801e00561008015802a067e6338c7281c303840cfc027033f08fc60940e181c2067e0d1819f96e6067e0cf81d18416074609281d183b607460fa81d1816607460138bf48347074c0d1c1d1034708bc0d1cb3503472ccc0d1c23103472d140d1caa1168d00560d18015802a090e12082439846090e610824384860fe661d83f9959e30f21fbcd0f07ef1bf468643f594fe0fd61fa83f795260fde6d083f78f56367a1facda107eb09a46cf43f39cbe0fce0d48e6087e33afc1f8c0071d810fbe76a83ef876e3b4a1f5cedd07d7002476f43e99e5a0fa679783e793e629fa1e3cf0f078f0f1c1f3ca9107cf118478843c79e1e0f1e4c38f1087833c641e0cf1b07830f040c5c18b15250f061e083c7878e2a421f0c321050d0f766e683dd8fa6373a1e8cddf07a3))) (q (q (ReplayFast.packedGroup 6 0x177e0698bf08bbb383c2eecaf31c19176e25d85db98420c1a2ecca810bb306b414445d582c607ca2e9cdcd0ba71f646e742e19c1e0b8670682e185c2174e16a8a9487af0f5c0cc447d88fa08722e7cc9f0b9f088464e45c39502170e0da82888b830acc2e0c2b90b772c4c35045b9876e1a5a107c5c5041d16b62be85ad8dae16b61b585ad826a16b62d6838e8b6f01f409b45b58f9a136a098c13502632ad409845b38b8a065a2d6c08d077d16961b08a868b2f0e042cbc3870325164e4f78a7e8b1f383c2c7c2df1c1916365f7858d8b8a2fc22c2c76f0e650cce2688332890b29f4242c4d1090b0874242c4850325059e0b3858582c6161653c85858abe16162c283788b1707046eb43a583760e922c4c2210b1300240bf45879502161e0d6828e8b0b1dd436c45838fae13322c0ce990b03231c74d457f8c9215fe2a682008afb01fc36b457b94d62a2a2bcc0d5032515de20381988ae715cc27c457594f615d60568575815e15d627985758abe29e22b9c6d10a4d15c65408571828a08a22b7c9490adf25640cd456d925a2a1a118c23115250f262e683c98792064a16dce0f05b70b6c706456b8fb213922b4c5970ad316ac0cb42978aaa0a5e34c829794f20a5e02a8296857b37b415ece01057b387415ec47f057b394415ec4b5057b122415eceb3057b0c0415ece4f057b11e415ece17057b386415ece0f057b383415ecdfd057b0b6c15ecde7057b064c15ecde1057b0af46ef410d82a604322b2c1930acb13442b2c1bb043915864408561911a098a0dec1bd0a4d106e779841b88363bc22acc1030ab32abc08345578bea155e2f581968aab1a7c2aacb0b0d3115461f78d268a9f37342a7c29b1b9d15360578a78877319941dc454b94f6152e2af854b8b3a13ca210cccf0843108466642c5950e0b1618882c481e703cc0f945499de615261098ef0858f383c163ce0d058f0b1c2a4c819152d05e664f817982f232720bfc17d02fd0ffe27983ff87fe1b5a2a3c0e90439130e36f84c383a2130a163ce0f058f206c706410d821a0b1a2a2c3b10a8b26941e645439296150e35986da819301340644537879e14de1ec8198855b135c15643698ac60da2299c2a7064514be3fa852f8fd62a5a261c6b3033513066f884c19bda130625484c19c0a130670084c19c36130670b84c188fe130623c84c19ca2130672784c1896a130618084c19d66122202bc05714f112fe23e8414897b0d8c25ec89b15210c6e18d8a8684e309c4725446f9bf6385221dcdfb1c2110b66e98de284ab374c6f441b784aa06da122c245036d0ece1d9843a884b34ec21d423d876608f21fbcd3b047908d611a8d22846708cc69143eb9972334a1e3ccb919b107d66468ca283b7323465441a3834607d20dfc1db03e904962378125824a06fe0df825584aa0f0621683b3884a0ece1fb8235846a095e1f58257878e091e1e082478766091e12b81a383aa091a059c1a3016512de0d184b681c3068c07044bb834612f2237c1a308dd04960d18124837f068c0df425583460952216c1a3085910960d1842487ef068c1fb4235834608d21f5c1a307d50f1e0d183c68783068c1e043b383460eca12bc1a304ad091e0d182468683068c1a0434383460d0a0eac1a303a910c60d184ba847f068c11f431f919e1f9a0efc431063d038607081de897b038461544bb81c212f211fc23f097512de11f84b686830d0461343438686309a059c0b3184d12f61a08c2c89770d0c61644b7816630b20eac0b303a910be2178f3e893310bc79e41c99df2072219bc3371ddd12262448eee86570cac24c4487890e126225ac32b1d4d12b62438ea68003388400044839c42120a254ce1f0905129e6fa8e08894b37cc70444599bea382a005c00b1bb909b622c826c88db1164236445788ae11b2250cd351a95127e6998d4a893b34d46a643f59a66353206ecce301b90d1e67183f4801f003c665424b801e3322120c2410495077e0ef834686830d0460640b3816630321a1c0b30685124e7a08f44845f2d1c117433f968e0cfa19ac3351dd90cbe1978eea865b0cb42494499865a3aa2180c32d1d4509be180826e892f0c0474f449386023a92137c26f1d4112361378e9c816702cc5fa40e1816603821a0c0b3068110be795842e89173ca424543e99e4e0fa20e4cf030391073e78081ce83973bfc0e543379d6e0cda244ceb5066d0cae72a832a890f394c19540019c6e0002241ce35000109f6719827c88ff38c413e42779c5e09da23cce2d04ed09d6715827488e338a413a42719c4e09c2237c46f1bc904960928dd488df04946e8400b9b7a002a0e3cdbb038d070e6dc81c2838336dc0e041bf88de06fa0dbcdb3037d049609281b688df04946da426d9b1e09b2236cd8d04d909ae6c5826a88d73624135425f9b0e097a234cd8504bd09766c1825c88c7360412e425588c60952122cd7d04a90496092824488c704946bf44599ace11e222bcd6508f111566b1847e8893358423f44439abe120a21fcd5d090510ee6ad84bc886f356425e442d885a12fa11ecd55097d0496092823c885b355c092c1251a71109669e8125824a34821fbc1251a49037667c80dc87eb33ec06e423b99ee08ea1f9ccf5047508e6679823887e333c411c423799de08da1f7cced046d08d61f78234846733a411a4125824a) (ReplayFast.packedGroup 6 0xa34373c1d70989161e130858788ee161e0d6858787ca161e2c386e785161b9e25586e783ae151a372c69f0dcb1a6c372c1b50dcb14f4372c357150d1b8e2d081968dbb0d9454946c795221b1e5338a8a8d8b1a64362cb170d351b0e3fb8dde8bff224c54545f58372087a2b4ca7b0ad315a42fa454f8bfe153e2a78a78814b02940c946c19d6612220a1c10d0287098c0a1c1430a3d104e20986c191260e322c3c2610b0d1afe66786bf999a1af635a8a7e8d77070c35dcdd9091909060d682408d732a4c35cc261098d1ade1e786af88f612aa339c8350ce51ab613086ad94ae2a4a354c3e509451a9677e86a586520722351c9250d47264427d46959bc21a563f98dde87f71a5c1fdc6df07f724941fdc91b07f7063c1fd468f851e1a3e568828a8d1b1a84346c69b0d1b06d4346c3b706cd1a2e0da868b835a1a5a344ca7f0d131c1c1484685943a1a16367851c8cef15ac312467585721a6a339c40f1511194e05686538c9a194e39681f28bb702b42edc59f03f1174e2ea8a788a8311342a0c44b0a83103419044c18676130653d84c18ad213ca25bc05304e50426057810880c301842ed44b58ba612d632984c0891b194c246c5d309690af632982bd8ba60af2196c653065909be329826e8783194c24641258a820496030812484af150412bc0610781091e03082478a82095a06ec54101bb0184123400f801e03721a3c00f068d02ce03080b28687018425b434180c20d0212dc0610685075603081d4847f018411f41db8a82076a0d1c06103450386070825a8977018425d44878ca6121a1d9c541076701841d9432b8ca60caa19bc5d3066d07d62a081f48913174c24443358ba60cd2197c5d3065d12b632984ac8603194c18044978ca6125a11ec541047b018411e41b780c206de2a081b6846b018411ac541046919c62a08c908cd315046494015802a32c21b1c015195d0c361b1852a85db261c176c46115210ba60a28574801b29e4006c30d001b0ba4006c2ed0019199e1f184008cc706d436f4629950e18a63e886288cc30154330c0510d311976118865d86ee197628c865d862a19760a782628caf29ec32bc2630a4119565458655906a14422b5c6b10ad71a9c54b4527950e149e29a856a89c329fc270c52509c32c64293441f8faa13ea1e9c41f07a70f4c228435b87620d6e0cb835b934a0cc21a9c47106a709d4125c5dd087509061f2844a84172a44105c20b04830d6c1a9420389c229fa007c015001f092c007ccb5001f003c101cc9d04072b5464f40e180c203860708203987a080e61d8203840609022eece230bbb177471246539cee194e3298655950e195673c8655897a2a2a329ce770ca7104c73c45d39dd2174e1668ee6802b00542a0cc870a831934644406196de01860308541950e15062a08b6c80c32dbc030c06116d9003e657800e848312ec120454f8a9e174e2e98a868b871bdc2e1464386c20e3208ec949023b15bc08ec295023919061af864188be13121dac535076918fe57884aa818706ec061453f82c207fa1a9c3530325035e32480d781ae0802151cdcd05470a8c6e742a185420b160b5832281b303640cc41e1950e078629f81e18a62078616281e1853229e20eec1e103b918ee1b084a28c73193431cc64703f9077622e81dd83c607760ee863987ce18e60fe863994fe18e64f5861a8187030c10e45a5952216961db85a5923616962d284a28c6f03f431bc1070c6f01ec31bc0390325047608e86e087c30f84549443187d608ca16bca8905af064c16bc59705af0b5c17b423f847e10c601384308b17162c6f3463594f218ce14c802e8c6313ac1c64115913a045644a8115894604561f18a868227044c08ac115062918be270862f8e0e07f2315c62b14fd18b6548862d883a18b61ac838c8c570b8c28e4269862209a654382698b7609a648d8294846309a411846298a6a139214dc29b150d189e0b08627837207da312c6d90c4b2c5c36d462386c2082a310c1430661059e0b38a7a87af0f7c1eb461f9526187e23b861f850e187e263861f88ba187e30d861f864218760b081fc8b7716ec34f461b9526186e23b861b83720f8230cc2870c3310e41c6461789e6185e07784f88c2b29ec30ac55f0c2b0de430ac4f30c2b054c2b4461385b229ea2b2ca7b0acb157c2b2c5a909e50e5653e8395872a15961c985648c231c1c14143d587aa1846239838c86af0f8c1ab44b59be212d670284b59c3612d623f84b5890612d672884b5896a18462608611891218466eb86119d6618460e086118602184623186119c9e184621b861188f2184669f86119c2e184669386119c0218461f786119bd6184666b86119bc218466ef86118fee1082307c2db0c1f0b84060c0c10325183632385c08c130edc304c92d080118167248605856a391a265ca8709970f8c265460393221702300cde10c032bb46ef45ff9b9a17fe1558dce8bf302842fcc1fd0bf300e408145f584c6144a2a6c0550a9b14d42a6c54d01f917ce54085ef84c20a322f5cd1d0bd7138468f458b88c6162a2edc4bb0bb7308c2ed4589984616262f98c2085bb118c16eccd705bb0b7421b4551993e15462c48c9c85bb154469f42d385ba0b4e1698a948bcf0b5c20145e59d32179674d85e1872a17861c981928b7307cc2dcc4a30b7319342dc45df97de)) (q (ReplayFast.packedGroup 6 0x1094330cd510cc3118c330c3f70cc30704330c2450cc3375c330c2550cc337b4330ce030cc337f4330ce1d0cc33864330c47f0cc311e4330ce4f0cc31aec330ce990cc30e5474d42c194fe0b060a282c194f60b062c582c189c20b062f482c18be20b062a782c19a6e0b062f582c1996a0b062e782c198ce0b0661d82c18b120b0625d82c1868a0b0612c82c18ce20b0665382c1997a0b0660482c18bbe0b0605982c1837e0b060fa82c1878e0b061f782c19a4e0b0669f82c1822e0b061f582c184660b0621282c188c60b060e082c19bae0b061b182c181c20b0633482c199560b0666382c199820b0667082c199ba0b0611d82c19a5e0b0611c82c19a560b066a482c19a860b0622a82c188d60b060e382c19bb60b061a382c1893a0b0623682c180160b0622182c188d20b060e182c19bb20b066f882c188b20b0617482c19d560b0602a82c18c0a0b0629682c18a760b0616086618942198624186619c3a198623f866186f6198606f86619bce19866fe86619c32198623c86619c9e198635d86619d32198674d8661917e1986461866187261986131866186e619860d486618dea19861a586618f3e198626886618bca19863268661852a19860d28661820219860dd866183ee19860fe866186ea198624d866185021142321c3e30c85162e367858b8d961a7a08bcccf022f1ad466640df8a76037e53f80df9bc2037e34580df8ff6037e0cd80df852a037e17180df8a22037e38a80df8696037e27080df822e037e06f83d089433814250ce07094337dc250cdeb094320046f042c194f60b0665a82c18a9e0b0616084a18d3e12861a584a1836a128636984a186ae128627c84a19bee12862f184a18bda128670084a187a237aa160c6cf05830a54160cccf05831a2c160c3eb058337ac160c2330583380c160c4250b150a5e4a4829792b20a5e2e7829786c60a5e545829798ce0a5e07082978cd20a5e6558297998e0a5e65a829799820a5e6708297868e0a5e076829780aa0a5e4a9829794ae0a5e5498297942e0a5e79b82978d8e0a5e13f8297878a0a5e53382979e4a0a5e24c82978d4a0a5e53782979b5e0a5e604829792ba0a5e4b0829794120a5e54482978a9e0a5e7128297852e0b061b082c186be0b061ac82c1950e0b066fb82c19d560b0630282c18a5a0b0629d82c18a6a0b0653c82c1815e0b0608382c18cc20b060da82c1858212862dd84a199ca128669b84a18c9a128636784a1852a12861f984a189421b060ce86c1999e1b0601686c199b61b062f286c183261b061f886c185b61b0669886c19a8e1b0634586c194fe1b066bb86c18bd61b0669586c19a861b0623686c188aa1b0600586c188d61b0625286c1838e1b0625486c19bb61b066f786c19c0a1b0670d86c188fe1b0635d86c19c9e1b0623c86c19c2e1b0670086c19bd61b066ec86c183861b0623486c1887e1b0622186c19a9e1b0669f86c18bbe1b0613086c19a4e1b061a186c184521b061f786c198761b0666b86c1868a1b0665e86c184b21b063388ca68d77394435dc32b0d770c04360468b8d863782330c1070cc30d8c330cc670cc30384330c6690cc332ac330ccc70cc332d4330ccc10cc33384330c3470cc336bc330c54f0cc30a2c330c2890cc308c4330c2610cc30934330ca7d0cc3353c330ca7f0cc335dc330ca7b0cc330ec330cce50cc317ac330c0610cc30fcc330c3450cc334bc330c2590cc31274330c6710cc3115c330cca70cc3002c330ccbd0cc33374330c3f10cc334ac330cd490cc31124330c46b0cc3071c330cddb0cc3129c330c5250cc31934330c6470cc30674330cd370cc300b4330cd430cc31794330c1930cc310fc330c2db0cc311a435d45259aee149653f85258d3e14961a585258d96149666785258a3a1496292866199ae198638386618bc619862f6866186e619861f786619a6e19861e886619a4e19866a186619bde198669f8661887e19867028661886e19862348661890619862318661838619860e086619bb219866eb86619bd619866f386619c0219866fe86619c3a198670c866188fe198623c86619ca2198672786618656198624486619d66198618086619d3219864618e9a852f153414bc2970cc32a1c330c1b506ad03b64ae80ed8d8e03b654480ed8b0e03b60768a8a8b0f14c42c3c53d0363132c53c40ed94ae03b654980ed94de03b653380ed92a603b64ae80ed929203b64ac80ed92c203b636380ed951203b607681b18c9206c634581b18b0e06c637281b18a9606c60a281b1849a1762076c0ed03631a2c0d8c1b10cc31a6c2c3c2b90b0f08842c3ca7d0b0f0c9c2c3c2610b0f03a414541b186ae06c653c81b1899606c644a81b187ca06c602881b186ce06c622881b189ca06c60af81b1855606c60ca800794f2001e0af800780a2001e0578007833a001e02c8007800e0c82076ca7901db132c076c89501db1934076cb1701db0a54076c1b101db02bc076c0ed0b0f29f42c3c2b90b0f19842c3c6990b0f06742c3c1ad0b0f0f942c3c3570b0f11442c3c1950b0f0d9c2c3c4170b0f01642c3c4e50b0f06642c3c2ab000f117400340ed88ee03b613080ed81da161e15c85878d32161e0d6858787ca161e145858781f20e32076c26101db11dc076c58701db1a64076c22101db0c9c076c21f01db03a4076c0ed0dcf) (ReplayFast.packedGroup 6 0x1e06f80078d8a001e0d6800787ca001e120800787a6001e1ab800788a2001e75580078632001e18b8007950e001e6fb8007882e001e21480079c92001e0ae800781da001e1908007834e001e2b780078d16001e003801f8bb2007e145801f849a007e130801f84ce007e278801f89d6007e53f801f9aee007e53d801f9876007e672801f9a9e007e74c801f871a007e209801f8956007e2f5801f822e007e007801f80c2007e1af801f86b2007e273801f83da007e66f801f868a007e3fb801f9a6e007e1f9801f84b2007e24f801f9a5e007e338801f88ae007e6a3801f994e007e005801f8892007e661801f894a007e235801f99b6007e0e3801f87e2007e6ed801f9a56007e6f7801f9a86007e702801f887e007e241801f88d2007e0e1801f9bb2007e6f5801f9c02007e70e801f88fe007e35d801f9c9e007e23c801f9c2e007e16d801f85c2007e307801f8326007e025801f803e011e0ba8046800f2a1c003c3e5000f06b4003c145000f057c003c4e7000f1444003c139000f1fbc003c615000f001c0c2ca79030b01440ca415f94f6057e1f2815f9116057e209815f90fe057e23b815f94fa057e53f815f84c6057e27c815f8da2138209cc4e50273149c08fc2ab14f103b61f280ed88ba03b635480ed864603b618680ed8552139206fca8b01bf295c06fca9301bf254c06fc95d01bf258406fc6c701bf2a2406fc05501bf037c076c1ad01db0f94076c3d301db0d5c076c45101db2a1c076c41701db14d4076ca7901db02bc076c15f01db0674076c19501db0164076c19901db0a9c00340df9aee037e54580df852e037e17480df92a6037e4a480df92c2037e4ae80df9512037e36380df92b2037e53380df94ae037e54980df8856037e6fb80df8aaa037e29d80df8a5a037e30280df8b16037e0a280df9876037e53d80df9d56037e2e780df86c6037e63380df81c2037e33480df9956037e66380df996a037e66080df99c2037e1a380df942e037e79b80df84fe037e1e280df9e4a037e24c80df8d4a037e53780df9b5e037e50480df8a9e037e71280df94fe037e2f580df8b12037e25d80df868a037e12c80df8ce2037e65380df997a037e66e80df8476037e69780df893a037e08b80df99ae037e06f80ed847203b611880ed84c203b613c80ed9a5603b628e80ed94fa03b66a780ed9a9203b638a80ed8c5e03b622b80ed889203b62b780ed8c9a03b600580ed88d603b667280ed8d1603b60e380ed894a03b66ed852481bf32d406fc94901bf256406fc5cf01bf2a2c06fcc6701bf03b406fc29701bf051406fcc3b01bf29ec06fca7f01bf162406fc4bb01bf0d1406fc25901bf19c406fcca701bf32f406fc11701bf335c06fc36301bf038406fc66901bf32ac06fccc701bf330406fcce101bf337406fc23b01bf0d1c06fc5eb01bf34bc06fc49d01bf0ba406fc95301bf258406fc95d01bf2a2406fc6c701bf284c06fca6701bf295c06fca9301bf10ac06fcdf701bf155406fc53b01bf14b406fc60501bf162c06fceab01bf285c06fcf3701bf09fc06fc3c501bf3c9406fc49901bf1a9406fca6f01bf36bc06fca0901bf153c06fce2501bf339406fc2c101bf0fc406fc3ef01bf29f406fcd4f01bf34ac06fcd2701bf138406fc45701bf352406fcd4501bf17c406fc5e901bf17b406fc00b01bf112406fc43f01bf11ac06fc46901bf071c06fc1c301bf376c06fcdd901bf37c406fc45901bf0dec06fc4a101bf0dd406fc0df023f120c08fc8d5023f37ac08fce01023f387408fc47f023f061408fc6f5023f1b4c08fc373023f0dbc08fc4f3023f047c09cc263027304e4280418594f606162f481858be206161bd81859bee06162c581858b76061630681858daa061614a81859a6e061627981859a7e061621b818588c606160e081859bae06166f381859bfa061670c818588f2061672781858d76061674c8185917e0616461818584c606161b98185827206163cf81858a0206160c281a488571554215c31108570f8c215c35708572004215c6430857114c215c1b50857062c215c42b0a0f16ec283c507052915565438555899615561ab855594f215560da855486eb29fc1bac4e106eb17a41bac5f106eb14b41bac53b06eb0dec1bac51106eb0c641bac83106eb0dcc1bac6f506eb0d2c1bac79f06eb19341bac29506eb1a141bac1a506eb18bc1bac3750cc30a0422742c194fe0b060a282c194f60b0623b82c18c860b066fb82c1950e0b0629682c18a760b0632082c18582198632386618d3e198637a86618da6198630b866186761986279866189f219861bd8661862619862f6866186e619861b7866190621442160ccb50583173c160c145058330ec160cc67058329ec160ca7f05831624160cc090583177c160c0b3058306fc160c1f50583045c160c3eb058317ac160c233058312ec160c34505830964160c6710583329c160ccbd05830f1c160c2370583349c160c6050583153c160c36305830384160c669058332ac160ccc705833304160cce105833374160c23b05830d1c160cd2f05831274160c239058334ac160cd49058311b4160c00b058311dc160ceab058334dc160cd4305831154160c46b0583071c160cddb0583129c160cd3f0583110c160c4690583070c160cdd9058337c4160ce050583120c160c2c10cc3)))) (q (q (ReplayFast.packedGroup 6 0x141e00a8cc481c30384334420f97de083e5f8820f8bbe083e1078a7c862f22e418bc8bd152d05b632d816d82da29e2006c3170019045644c8114808f011c54844b98ca21a8a254c53d0a991286054857487ab0f5454844138c462a4219ec651082502d605a833c81db1034076449d8d1e2a02230c3d30af904c60988a7a889712e426f443193d60c521bacdfd06eb37fc1bac3751bf110ae296842b8cd61a6a211c61114f9104e4ab84138f9e1a8a1fdcdeb07f7379c1fdce0107f737f41fdce1d02310bae45b82ea87bb153c1eec3dd151106d622581b5884606d21e9c701036b06d454042fb95120bee1c282fa875f34741d7c2031a3d01ee07e807b80f6041a19ec35f067b117c19e42c9829e0b26164851886eb37dc1bac6010859046670c811984fa046619b811886df140c1b7cb2109cd0d8e15c86c482331a9408cc6050233393c35d410f821e04621a3c27d068f1aec1a3ce4f066f11e419bc277066f1774709433594fe0cd64f5851c861b2a44186c30d09450b3e54482cf8fa20b3a195c6a915210c9e01581928647190c548431995220c661b08666829f145c0a7c14f0a3103fe02a80fe80ef128c03bc07709550c1e29e82e987f616ea162c02d00690b0623082c1930a12aa154c2ff055302441f0401f9526007e23b801f8376007e0dc801f803e0aa60c982a980ea0bfa153c311054f0f8c229429789520a5e70d829788fe0a5e72882979c2e0a5e23c82979c9e0a5e19582979c260a5e23882979c9a0a5e1968297866e0a5e7558eb284d3023c0c94259854a0eba0f0c58914fd06960cc81a5879e069623984aa8303118c0c0c25d030335e40c0c3f70303045c2184177984605de1838c2082eb073c0b2ceb102bf0cd477b401b94f2006e117801b80360cfa062cbef018b03145f8414384b219c2076c3d901db11740c240df828a13e2025c63108a5001e003804b9526012e52b8a8a800f1b1c003c0070097274c025c95300972574025c94900972564025c96100972a24025c04b01bf088406fc0df01db03b40a1c45d02870c840a1c1a7028715bc0a1c4d702872a1c0a1c14302bf190c0afc47702bf057c53e414392a6050e4b0814392ba050e54481438d8e050e4a48143800e050e4ac81438096050e110814381be050e076814388ba050e1908143834e050e26b81438c92050e2658a7881db2524076c6c701db001c076c9d301db03b40a1c5a5052903b636380ed800e03b61db80ed92a603b64ae80ed929203b64ac80ed92c203b64e980ed895603b623b80ed94fa03b654480ed809603b611080ed81be03b627580ed831603b6076814394f2050e0c281438642050e0d381438ade050e26b81438302050a076ca7d01db2a24076c1a501db06b4076c69301db0d5c076ca8b01db2a1c076ca6f01db246c076c68f01db29ec076ca7f01db157c184404b8d8e012e003804b93a6012e1db804b92a6012e4ae804b9292012e4ac804b92c2012e544804b809603b615c80ed81be03b6076816582ea0596190816588ba0596255816589460596275816582ee05960c2816594f205960d28165835a05960b281e1832a078654581e194de078607b828a834b06940f0c57103c329bc54541a5876e06964e981a58946069618681a5895606960c581a58572069653d81a58abe06962d281a586c206960cd81a5950e069654581a59626069634681a586f2069627981a58a22069653f81a58b56069608681a58e2a14520c2c2a7058905de32681778c9205de1918177854e29e20bac0ed02eb254c0bac94902eb25840bac95d02eb2a240bac6c702eb001c0bac95902eb012c0bac2b902eb069c0bac56f02eb135c0bac15f02eb19240bac4cb14f1057e0c0815f82ee057e1db81439512050e543814386ae050e0da81438622050e12081438d42050e0a1815f8b0e057e1b0815f80aa057e07f815f85d204020a1ca8902872a1c0a1c357028706d40a1c311028709040a1c6a102870d840a1c1e10287132c0a1c055028729e40a1c2d1028729ec0a1c55f02871b840a1c3790287050c0afc4f302bf16ac0afca7f02bf0cec0afc56902bf1d840afc76b02bf04fc3ac414394f6050e2af81438dc2050e279814394f6050e2d5814394fe050e1bc81438676050e2b481438ec2050e0a1815f8b9a1412076c95301db2524076c96101db2574076ca8901db1b1c076c00701db2564076c04b01db0ae4076c0df01db274c076c3b701db11dc076c38d01db12ac076c45d01db0c84076c1a701db135c076c361150d037e1db80df88a2037e22980df836a037e0d682688097274c025c3b7009729f4025c327009711dc025c26100970e34025c4ab0097087c025c071009701ec025c45d009706ec025c1930097007c025ca571515001e4a4800792b2001e36380079516001e533800794ae001e5498007800e012e15c804b8442012e53e804b864e012e23b804b84c2012e10f804b8c82012e268804b803e011e1ec804788ba12aa00fc1b9003f2a4c00fc477003f186c00fc09105fd001e4a4800792b2001e2e7800786c6001e545800798ce001e07080078cd2001e6558007998e001e4a9800794ae001e5498007942e001e79b80078d8e001e13f8007878a001e53380079e4a001e24c80078d4a001e53780079b5e001e4ae800792c2001e50480079512001e2a780079c4a) (q (ReplayFast.packedGroup 6 0x2a4c52b4115875e0456545811586b6045622d811486b71c0c1adca7d06b713741adc4ad06b71bb41adc70106b70f4c1adc64706b70abc1adca8b06b70ebc1adc25106b7167c1adc5a706b716541adc0ad06b71c141adc28d06b70dd41adc35b0e1304d4384c95d08c10d6e22d835b84620d6e15a835b906a0d6e229835b950e0d6e275835b87fa0d6e344835a8e0b2a2c53747038dda1c0e380870387a61c0e3238703855e1c0e1d7870384a21c0e22d870395161c0e2f9870388ee1c0e2558a7489bb13741d747018dda1c060a28701875e1c06376870184a21c061448701951629ba117c1c1045f1a8c117cded0dfd005e25a81c8802329e4008c33f002308bc008c011002f005c54a46ff84aa1bfe70186ff85461bce70e86f2803b007453c454594fa15162a281968dfb1a8c37eccbd0dfb0b740e046f380020d1a0baceb302e91bc658a86e08ddf0f8c54846ed95021bb65458a6e8dd711c434d46678cce0f12246c469091b1b9c24646e988d21b9e0e186748a0f2a1c283cdf70a0f0f4428342c1930a0b0654882c188ee0b02334ca870cd337dc334c6950cd11b9661186e5821e3082283ce010a0d1b060e086c08dab0fbc35446d388d21b4e23186d383861b4e0e086d38cea1b02367c0b3037d1b2e24884fc804b07bc01246c783821a8a1d7ca8b075f29bc1d7ca81075f09341d7c731075d1b0635184b4875f16541d7c5a7075f1b041d7ca8b075f28741d7c3af0d8f2a1c363ca570d8f2a4c363ca670d8f29bc363ca810d8f15c4363c5a70d8f1324363c64f0d8f29f4363c3b10d8f0cc4363c18b06450ebe54583af94ae0ebe54983af94de0ebe54083af906a0ebe1d786c7828a0a3201dc03b18411b0e1f58232875f193c1d746c195161b0653786c1800e2a02164c2b905911aee23b82c08c8729f4321c3b10c8726c41e644ad951629aa1bac3af06eb14440a9c26102a729f40a9c15306e90ebe54583af832e0ebe1d784ad910614421d7c261075f29f41d7c197075f0ec4310437582a20d4216ec3af05b90a8e15183748287319c0a142978c860a5a0c0c3af030112361d7848d8c86123215ec643057904961d7812598ce0496151812484af0ebc12bcc6704ad091e633824681bb319c06e42718c8609c20d1cc67034506fe63381be885b0a8c21644878c86121a12ac2a304a90ece1d783b398ce0eca24fc643095908f6633823d875e08f20dbc3af036f319c0db400b8546002a11acc67046b0ebc11a4233875e08ca007c00f093f0ebc24f43f5875e0fd600783f48d530ebc69346a38546375a34dc6431c99005600a8cde81c30384656468f802a3382346c3af1a551a161d78d2e8ceb0a8c6ec46598546376a322c6431c9d18fe3218e508bfb038465543fd8c7e105201dcc230bf9009653c8025807600921e5c07f0795028605083fc8c471964311c645033512d632184b59be212d66f684b59c0e12d670d84b588fe12d600084b58d7612d625a86239c9e188e2d286228c6b11dc10f454f97de153e5658bf08a0f379c283cdfd068f190c1a3435388de0d4a1a3ce19068d0f7618483dd962a1b7a0cfc19f14f90aee3de8634801f0054007cce5001d00560708015802a0aee65582bb85760f7653e83dd8a0e0f760bc8cb48577038415dc01505770eec65542a387ba0a8e54382a38a9e0a8e1518a8881c3319c07042a385760a8e1518a788ce313341d846699c0219a66f386699c3a19a66fe866980020462333c6a5093110c653f84318f4610c2330ca7f0cc31c1c330c26306290076117801d803a0cfa32dce990cb70bac74d45fd8bfa29fa328c4d70ce918066f886019c0a180670386019bee18063008dea82cb0c040b2c49702cb3acc0b2464f93e229fa307c0ad0c1d047e3ec811e88171014205c40b03310c6e18d8a7a8c9b0274326c0990c9b124c326c4990c9b15240e446439c92190e15a8e46831b191c0c6c18d056518d6118828a8c6307fc30d4241856a0902307c59f03e5166e327859b8b36183a15bc07f056f157c15bc2b7025518ae05785d48c47379c311c4790c47380c70b461f876e187e4e784a285bb29fc16ecd7705bb045c16e457d863629ea1adc26106b70d6c53e415b94fa056e0ad857c8c37116c30dc34d15150a4e149831480af01fc02bc55f00af015c31a461595162972309ca930c270274308c4b107c10c9e2b38a88831b1b5c0c6c18d0dc1024e049832781060c9a1b3c67306cd183e38887328b6705b42d9c64703f9034e06985b3829a16ce2d98a7c86df0dbc54346058eea18921b4c64906d10c6e2b384f2856b0ad418d4081864202061f08081810213da2f6c5410bdb0c842f6caf508a113be27785ed962614022f5c145051117665458a6a8b4b37e42d2c6011bed162e18c8a8687f329fc1fcc15b07f327bc31540ff84620a3207eca7f01fb27c41fc408d811a03f62a680fd8b1603f603780fc80470154011c0ff00471694011c02301f9029605e80a48b4b01542d2c0ff0b4b03f42d2c08507f9162e2a6807a8b0f11d420a441d883a161e1ac84148afb268c141457594fa15d62e683cc8adb025417b456985c61b621bbc377051915560d6828880f7041c03dc07b064d0c0e02983038ada153204fc09f06051536028854d80aa1a5a197c32f1de912361ee848c8a4f187c548452587a6184a00ac015198d) (ReplayFast.packedGroup 6 0x234295c4d7150d0b9670782e585ca3832125c2770497121c125ceb304970cb411dc6eb0477092c11d44bd897a14aa2e5c1930b9717940ba4501875212ba00fca7d003f2a4c00fc477003f030c00fc415003f011c00fc49f003f007c280c1930a0307dc280c21f0a030104154449f86be127e22f84148913140453c427185da09c61db8271939e12aa137c27104dd0f0613883c0890f121c2444275893e122211dc2750d35005600a823a8b5b1a3c11d43f1802a0fc21f9c68f07e103860708cc283eb038466041db8bfa33020dfc1bf03b5068e0d181f484fb09f431f427784ee191211dc23b0d090fc61f98684847308e4346424987e21a320a1c249028507761e985ac8133197453f40178132005a0ebc1d703b902060408a9282b705540ad45c78bde2a021fcc15707f115562aa8a808b4f1904548431d856a0c721fec3fd1521168e176861e89df13bc543422d85da08b22cac58306890fbe69f83ef997a0fba23fc88308ff223c0cb44799c0a11e63008df8846f08dc354410b9c2e042e23c810b8c8a042e70d810b88fe042e31f810b8652042e77e810a87030e04544419f8406067e103819e8b0711fc31f41c7838e19621a9cdfd0de50cde2c784b482cb0cdc0b2c35302c90d0674c83419d360d06464834191862a5a12dc10f07d5009e1a08027804e096a0e1c1c30cb111f6068847c863f0c7c4cb44839116160a000c483000300042cac5dd1c3505d654481759c4a05d2283c58d0a0f065c238cbef08e317345f843ef99ae1b521a2c255068b0a8c1a2ce03068b38641a2ce13068b0cdc1a2c47102cb19140b2c69b02c90b1e36d82c796221b7a0e1c46b038d070600a81c187e6070634281c19a8e070600781c18892070613681c1801607062fe81c1897607061a281c18286070665381c19986070666d81c187e2070634681c19a86070621f81c188d207060e181c18cea07066f881c188b2070665e81c199ae07061f781c18d52070669f81c1886e070623181c183820b1e35182c79bda0b1e25a82c79c0e0b1e37f82c7848a0b1e1fb82c784660b1e1f582c783ea0b1e0df82c781660b1e5f782c797e20b1e2e382c78b960b1a08ec697023b1a8408ec1830239119623281f2855f06fc157c1c1055f07d4157c6a3055f0fac157cded055d125e71184978112125a280c0530c65030e0618a7c89bb2a2426ece2509bb0b8425a42bd9c4a0af624182bd88360af60e482bd95120af62f282bc895b0d140a1417585b612d2085c2970217384c085c6a5021711c4085c49902171a6c085c41102170f14085c32d02173ce4085c58102e903be077810b821614a224bce0d09690abe15786fe87bb2a1c1eecd7707bb17f41eeccc107bb1a3c1eeca7f07bb045c1eeccdb07bb08ec1eec68507bb351c1eec44907bb11ac1eec1c707bb19641eec34307bb0d141eec14307bb329c1eeccbd07bb335c1eec23907bb1a341eecd4307bb10fc1eec46907bb070c1eec67507bb18041eec00f07bb115c1eec00b07bb37dc1eec4a707bb0b741eec1c107bb1a8c1eecded07bb1bfc1eece0107bb09141eece1d07bb0fdc1eec00107bb08cc1eec3eb07bb07d41eec1bf07bb02cc1eecc2307bb30841eec5fb07bb17dc28342bd802e0af615e819882eb125c0bac17509150f2e36781f4875f118c1d7ccbd075f10dc1d7ccd7075f1b5469f42af855e091206acbef01ab2fc406ac0d5075d0f2654383c989ce0f261e48500805700ac2cb43c9961a0f2608f802e875f2fbc1d7cbf1075f16341d7c0c507910e1e2f283878006196a16ac0990c250a7614e8244855f08cc1fb429d8d860fda098c14302630d14098c249026330f4098c5890165045623c8644821f06fc0fa4025804a043e548810f94ce2a2a012c3af004b0b54012c5a3004b0454012ca89004b167c012c5a7004b1654012c0ad004b2a2c012ca67004b295c012ca93004b0f74012c145004b29fc012c261004b29f4012c707004b29e4012c07d004b0f2c012c007004b08c4012c12b004b04c4012c387004b1a24012c197004b0ec4012c1af004b190c012c331004b165c012c10f004b062c012c351004b164c012c29d004b0a24012c3d3004b06b4012c2af004b0c1c012c4ab004b009454343dd849a0eba1e5ca6f15150ebe54083af94de2a2a185c2a506150b5616a83af828a0ebe16a83af95160ebe53783af849a0a32038c4ab00e301c41c64375997a123200bce25002f2a2400bc09d002f163c00bc41b002d097e12f86e685ab2a0416aca8b14dd091e00782478976091e1a282478286091e07082479982091e347824787e6091e34282479a8e091e23682478016091e6f8824788b2091e0598247837e091e0ed8247997a091e0fa8247878e091e1f782478d52091e69f8247886e091e23182478382091e35182479bda091e25a82479c0e091e70782479c1a091e37f824785aa091e12282478022091e1fb8247848e08ca08ac11506eb2a441baca8b14cd094617183dc822b0ebc08ac6ed022b0454128c1ad04a3191c128ca7f04a30d6c128c6b304a30f4c128c6ab04a30ab4128ca8704a32a2c128c45b04a3299c18c41158dda04560a28115875e0456376811584a2045608a8375815a0dd62cf837582560dd6144837592ba0f2a08ac6ed022b051408a435b87a60d6e3788662822b04541adca8b06b7))) (q (q (ReplayFast.packedGroup 6 0xc61dd8031883a00c60d68031996a00c60ed803199b600c612480319a8600c621f803188d200c637380319be200c622c8031864600c654380318c0200c600080319d5600c66fb8031800e00c60018031856e00c61768031943a00c64f7803188be00c605480318c5a00c63728031897600c62b8803184ce00c60d9803180ba00c613f80319e4a00c679b80318bba00c618e80318c7a00c631c8031852a00c626b80318d1600c66f580319c0200c670e8031806200f6213803d89e200f6008803d9d3200f6013803d868e00f60a1803d9bfa00f6653803d8dfa379a018ca6f006336bc018ca6700632a44018ca810063295c018ca93006335dc018c24d006317cc018cd4f006334dc018ca6b00633394018ca7f0063045c018c3f10063351c018c449006311ac018c1c7006329f4018c3bb0063076c018ccdb00630924018cd43006310fc018c46900631b9c018ca8700631804018cdf7006337ac018ce0100633874018c00f0063115c018c00b006337c4018c45900630004018c38d00633aac018c4bd006329e4018c2ed0063001c018ca1d00630f9c018c4bb0063117c018cf3700633c94018c27f00630f14018c499006313f4018c4530063017c018c2b500630044018c4e50063009c018c1430063329c018ccbd00630b74018c6c70063379c018cdfd00630464018c38700631794018c7cd006300f4018c5b71511000e537800394ce000e54880039502000e52b80039526000e0a2800394fe000e1768003800e000e50e800393e2000e4f7800394d6000e2b880038462000e1268003883a000e0d680038be6000e05480038c5a000e0018031831600c6248803189d600c61688031809600c602a8031856a00c601880d3854e034e02980d39512034e12a8a78806302a4018c103006329f4018ca870063034c018c31d00630dec018c64b00631c5c018c5c500630ae428d400394de000e6d7800394ce000e54880039502000e52b80039526000e0a280039aee000e12680038be6000e6a780039a6e000e535800399ca000e22e800394fe000e08b800387e2000e6a380038892000e2358003838e000e53e80038776000e20e8003835a000e65a800383b6000e66d80038492000e6a18003887e000e1768003800e000e50e800387ce000e22f80038152000e31680038dca000e25d80038ae2000e13380038366000e13f80039e4a000e79b80038bba000e1918003950e000e6fb80039d56000e001803180aa00c629680318a7600c629a803194f200c60188131864204c6278813182c204c674c813183fa04c60ef813183ba04c61c08636806329fc018cce500633024018c4fd006304c4018c8c90063230c018c087006315ac018c637006316cc36f400394ce000e548800394de000e540800394ae000e549800388ba000e0a280039d56000e53580038646000e6fb8003950e000e6d780039aee000e12680038be6000e6a780039a6e000e672800394fe000e08b800387e2000e6a380038892000e2358003838e000e53e80038776000e20e8003835a000e65a800383b6000e66d80038492000e6a18003887e000e1768003800e000e50e800393de000e05480038c5a000e2b8800388be000e13f80039e4a000e79b80038bba000e18e800382da000e32480038c7a000e31c800389ae000e0018031864200c627880319d32077a001ca79000729ac001ca6700072a44001ca6f00072a04001c32300072a1c001ca5700072a4c001c14500070e34001c4bd00070bb4001c00700072874001c3e700070934001c5f3000729f4001c3bb0007117c001c0a9000718b4001c6e5000712ec001c41d000706b4001ccb50007353c001cce5000715c4001c267000706cc001c05d00073024001cdaf000709fc001cf2500073cdc001c5dd000734dc001c4fd0007114c001c13100070e5c001c08700070ad4001c5e1000718dc001c4e50007000c018c03f00630124018c2eb006301e4018c7cd006300c41bac1391511034e05480d38206034e53e80d3950e034e18e80d382da034e32580d38c7a034e31780d38bf2034e15c80d389ae034e2cb80d38a36034e27380d389ca034e54480d38f9a034a18ec697063b074426b41df9a6e077e00781df88ae077e00581df88d2077e37381df9be2077e22c81df8dca077e25d81df835a077e65a81df849a077e32481df8c96077e31c81df803a077e0e281df804e077e0c981df8b2e077e0a181df8112077e71181df994e077e706837482633aac098ce9b026335dc098ca7f0263045c098c3f10263351c098c449026311ac098c1c70263003c098c4570263002c098c1db0263336c098c2490263350c098c43f026311a4098c6e7026337c4098c459026313f4098c4530263017c098c08702630e6c098c57902630e74098c13103bf077c18ecca7063b0c74225ccbd08970bbc225c2e708970b74225ce2508973834360441d8bd62a02204c9250813246c26143bf8812112a1c4c41d15210a76129829d871e0a761c4829c87072a4c1c1c5e10707064c1c1c4b309f90a762b3829d80fe0a76129829d871e0a7609a829d87060efa12ac64904ab158c36b41a38346095614e825489131224544457997de15e65f88579818a15e2217c48b085d0ade32482b7856e1b5a274c2b506c90a8e12a82a2872b13a41cac4f1072917763338a928a57) (ReplayFast.packedGroup 6 0x12e549804b943a012e1f3804b93de012e30c804b89fa012e133804b84c2012e13d804b94fa012e0c3804b80f6012e34b804b85a2012e0b6804b8c92012e054804b8bf2012e53c804b8206012e024804b8106012e049804b8326012e043804b872200f603c81368007299c001ca6f0007295c001ca93000729ac001c003007b12ac01ec035007b0f4c01eca7f007b29bc01eca81007b001c01eca67007b2a4401eca57007b2a4c01ec003007b12ac01ec4a3007b01dc01ec013007b0d8454340139502004e126801381ae004e36f80138d66004e35a8013835a004e23b801394fa004e239801380f6004e18e801380aa004e29a80138152004e0a280138ae2004e1af801394f2004e0f9801383f2004e275801389c6004e0b5801382c2004e31b801383ba004e0cc80138bce2a22001ca6f00072a04001c24d0007000c009c1450b85000e53780039502000e1268003883a000e0098003800600f6176803d807a012e53f804b94ce012e548804b94ae012e549804b88ee012e53e804b94de012e540804b94d6012e0d6804b800e012e50e804b93de012e03d804b950e012e025805d816e017653c805d86d201760a2805d95120176114805d89d60a9a025ca6f00972a04025c007009729ac025c1ad0097299c025ca910097295c025ca93009711dc025ca7d009727bc025c07b00972a1c025c18b00970934025c04b00bb08c402ec27b00bb13ac02ec2a700bb2a2402ec38f00bb1b5c02ec64b00bb067c31c404b94de15c201eca67007b2a4401ec38d007b000c01ec03d00970d84543403d85da00f6537803d950200f6003803d94ce00f6126803d94ae00f6549803d8a7a00f2009ca6f0027295c009ca93002729ac009c05f0027004c01ac49d006b13ac228401394fe004e53380139522004e52b80139526004e02f801388ea004e02e801394de004e5408013828a004e53780139b5e004e53380139522004e52b80139526004e02f801388ee004e6a780139a6e004e53e80138776004e540801394d6004e0d68013996a004e0ed801399ca004e1f980139a8e004e2248013822e004e66d80138492004e6a18013887e004e1358013838e004e007801384da004e0058013800e004e001801385da004e50e801393de004e03d80139bf2004e2538013950e004e0d980138356004e22f801388ea004e37280138976004e248801384fe004e79280139e6e004e2ee80138452004e6bb801384ce004e275801389da004e025801388d2004e15380139d32004e18780138dce004e54480139c46004e75580139be2004e12a80139c0a004e53c80138022004e0008013804e004e0a18013994e004e65e801385ba004e36380139bda004e25a80139c02004e70680139c3a004e0448013868e004e0c980139bfa004e6f380139bbe004e15880138586004e15f801380e6004e009803480f714f4018405f94de017e540805f849a017e20e805f94ce017e1c6805f8006017e02f807b8a7a01ee543807b94ce01ee1b08a9080bf29bc02fca8100bf299c02fc38d00bf000c02fc00700bf0bb402fc24d00bf295c02fc03d1525017605b805d8146017653c805d8b2e01761b48a88806300c418e403d950200f60d6803d81f200f6191803d8be600f6543803d94fe00f653e803d943a00f6183803d93de00c632580318c7a00c615c803189ae1b12001ca6f00072a04001ca6700072a44001c0070007117c001c2ed00070934001ca6b0007295c001ca93000702a4001c14500071074001c571000718b4001c5f3000706b4001c05d000708c4001c267000729fc001ca7d00072874001c9ef000727c4001c00300630adc018ca79006300c401ec18b007b124401ec2d1007b012c01ec103007b0bd401ec055007b012401ec2b5007b2a1c01ec31d007b05b401ec64b007b18f401ec62f007b17e401ec2b9007b135c01ec193007b146c01ec5cd007b171401ec37b007b065c01ec4e5007b1f3401eca89007b01f401ec13903a500c65378031950200c6126803194ce00c6548803188ba00c6003803194ae00c65498031828a00c653f803194d600c60018031856e00c66d780319aee00c62f980319a9e00c669b803199ca00c608b803187e200c66a38031889200c62358031838e00c6007803188ae00c6005803194fa00c61dd8031883a00c60d68031996a00c60ed803199b600c612480319a8600c621f803188d200c637380319be200c622c803185da00c650e803193de00c61f3803188be00c605480318c5a00c63728031897600c62b8803184ce00c60d9803180ba00c613f80319e4a00c679b80318bba00c61918031950e00c66fb80319d5600c63008031800200c6018803d80aa00f6083803d807a017e31c805f852a017e31b805f8072017e345805f8bca017e6f5805f9c02017e70e805f868e017e6fe805f9bce017e363805f85ba017e65e805f994e017e0a1805f804e017e00e805f8022017e190805f872213f201ec0a9007b041c01ec6d7007b118401ec38f007b04dc01ec07b007b025c01ec093007b0bdc01ec43d09f900c653780319b5e00c65338031952200c6540803194ae00c65498031828a00c66bb8031849a00c62f980319a9e00c669b803194d600c6672803194fe00c608b803187e200c66a38031889200c62358031838e00c6007803188ae00c6005803194fa)) (q (ReplayFast.packedGroup 6 0x2fc20a40a3823a1b5a04bc5dd04fd024e085827e8113193413f4087878a09fa041c49304fd000e001808394ae2a4a039c58300bb386402f403599b616b2009cca701c1000e01a80038026000e129800380060176054805d83e601760fc805d81720176021805d80ba01ca03ec3590b0d01ce202802a80bb004c02ec25300bb00d402ec0a900bb07e402ec1f300bb010c02ec00300bb02e402ec57f00bb0b3402eca7500bb297402eca8100bb051402ec40f00bb102c02ec32100bb0d7402eca8900bb095402ec6d700bb29e402ec29d00bb0e3c02ec30300bb120402ec4cf00bb13f402ec08300bb01d40844035802600d626c8002802729bc009ca8100270934009c013083900ae0d28a90802700ac009ca6f00272a04009c24d002709fc009cf37002729ac009ca570027299c009cf2500271774009ca9100272a4c009c013006b32d401ac003006b0b3401ac3d3006b110401ac4ab006b11dc01ac0d7006b29f401ac3bb006b00d402eca8100bb093402ec0a900bb15c402ec31900bb07e402ec23100bb2a1c02ec20300bb29fc02ec3f900f500d65488035950200d6255803588ee00d66a7803594fa00d6239803580ee00d62518035849a00d66d78035859a00d669b8035981200d605480358ae200d61af803583e600d60fc803589da00d675580358dca00d605c8035808600d653f80359aee00d674c80358aee00d2015ca6f00572a04015c24d00571074015ca6f00572a04015c145005500c6018803d93de2872015c03d005700ac02eca7900bb000c02ec3d300bb299c02ec2ed00bb29bc02eca8100bb093402eca5700bb2a4c02ec01300bb0b3402ec22900bb17cc02eca7f00bb08c402eca7d00bb287402ec9ef00bb01ec02eca8700bb29f402eca9100bb132c02ec05300bb0d8402ec32300bb2a2402ec10900bb062c02ec5bf00bb147c02ec3cd00bb19b402ec76d00bb0a541ad403d805600f653c803d94de00f6540803d94ce00f6548803d828a00f601e805d86c20bd201eca6f007b2a0401eca57007b2a4c01ec571007b29fc01ec003007b0b3401ec2ed007b299c01eca91007b051401eca1d007b27bc01ec3e7007b098401eca7d007b110401ec02b007b29e401ec0b7007b18b401ec267007b08c401ec1ab007b10d401ec3d3007b117c01ec24d007b004c01eca87007b00c401ec03d00bb1b2c0c3403d80aa00f6083803d94fa00f653c803d859a00f602e803d812600f6544803d80e600f60b6803d8b6600f633c803d8c5e00f631b803d8a3200f6043803d872200f6067803c80e70f4c039c36b00e7118409a405d94f2017603e805d820e0176049805d826e01762cb805d85e20b1201ace23006b2a2401acce5006b045c01ac3f1006b351c01ac449006b11ac01ac1c7006b0dac01ac6d7006b1b7c01acc3d006b157401ac6a7038100ae001802b94de00ae220802b87a600ae533802b952200ae176802b94ae00ae549802b802600ae166802b806a00ae25e802b871a00ae0c5802b88ee00ae015805d950201762b8805d8bae0176118805d879a017653f805d943a01763b682c680572a04015c64900570f4c015c02b00bb0b4402eca8700bb015402ec69700bb102453f4035800600d6166803587a600d6324803594de00d6220803585da00d652b803594ce00d65498035802600d601a805d80ba01ce01580738a6201ce1be80738d4201ce336807280f327c450e4073950201ce2b88073864601ce118807384c201ce0c5807394fe01ce50e8073858e01ce261807393e201ce3b6807382e201ce1e680738ba219c2015c64900570f4c015c2d900572a04015c24d005702a4015c145005718b4015c55900571184015c36900570adc015c135005700ac544405d94de0176540805d94ae0176549805d94fa01761308570806b000c01ac2cd006b0f4c01ac649006b004c01aca87006b14d401ac697006b249401ac91b006b130c53f401394de004e5408013849a004e0d6841c8007000c009ca571525000e0098003800600d6129803594de1072009c013006b01cc01ac31914cd004e03980138006004e1298013806a004e537801381ae004e1e9801394ce004e5438013942e004e009805d8a7a017634b805d84a6017606b805d924a017648d805d898629fa009ca9100270f4c009c05d002712ac009c4a3002701dc009c01314fd00d6039803594ce00d6537803594d600d65488035950200d61f28035835a00d601a84aa80e7000c039c45b00e7299c548405f88de092a025c94b0097256c15c400394de000e5408003849a000e001804b87a61072001ca6f00072a04001c24d00071074001c04b0007299c001ca910007000c02fc3e300bf2a1c02fc3e500bf0edc02fca6f00bf2a0402fc24d00bf035c02fc00700bf017402fc53d0d2d0176540805d849a0176548805d81ae0176222805d87c60176543805d87ca01761db805d815201760a2805d83e601760fc805d87120176021805d88c2017629b805d8d2e017602a805d830e0176083805d86be017601c805d83ba0b5a025ca6f00972a04025c24d0097012c02ec3d30839012e533804b8006012e537804b9502012e126804b94ae012e20e804b9522012e247804b8936012e22f804b85da012e1f1804b950e012e1f2804b876e012e540804b8872012e003804b94fe012e0d5804b849a) (ReplayFast.packedGroup 6 0x43608681458b9205161b08145950e05162888139907a04e64188372811b2a2c046c139011b2a04046c145011b295c046ca93011b023411440a9815207ca19ec239067b045c66b4333997e0cce1dd810e85232a2c148c83506c908be1e9822f8dee0a2a001c0250007000c117ca7b045f02b4117c59d0ba507461998a7c81c318f40e840dd87e2037625d80dd895a037605980dd837e037607080dd99b6037612480dd9a92037606e822f997e08be66b822f8daa08be6a2822f88aa08be235822f838e08be1fa822f88da08be005822f87d608be119822f9a8208be221822f88d208be373822f9be208be22c822f849608be1b1822f845e095e06e825787d6095e119825787ee095e12b829187763542126ca6f151507560ea824d821e09361f5824d846609361fb833c84331c1c17840c984320326064821c84571324146415b86b2056e23a84ae816b0a9405ac385016904d605285d482570d84115408d84c2023207fca110a39013602681fe814f0094399408d82720236540808d849a023609c808d9502023604680a7828a0a22046c003011b29f4046c08d014f04e4053ca81014f29fc053c3d3014f06b4053c0a701ff252407fc95901ff183407fc2b901ff2a1c07fc14501ff0ddc19140a78272029e54080a7835a029e1e980a78006029e53e80a7811a029e1c080a794fe029e23080a78cc6029e35980a7814e03fe17680ff8c0603fe18c8a86814f0f4c053c139014f2a04053c381014f29fc053c1d1014f1b5c053c1ad014f000c053ca7d014f0234053ca91014f1c1c053c733014f02b4053c025014f182c053c145014f03fc053c12b014f04d4053c291014f029c0adca7902b7142c0adc59b02b716c40adc31d02b7065c0adca8702b70c8c0adc55902b7062c2ba40a7814e14aa046c139011b2a04046c381011b000c046ca7d011b29fc046c707011b2614046c733011b0934046c0ad011b0094046c145011b03fc046c289011b0f4c046c15b011b001c046c4c3011b1b5c046c461011b248c046c4fb011b1434046c60b01190e06323800282fb32740bec17d193d0c7e6f6831e81ff1e2407f437783160dda115c22b150d04462cc8110857b127c548411d84960af2089c11d14f9007e00f8a90815302a408942cf85960b3a088c127022102c60588a7886fb0dfc1df437595220dd61b0840080270eec0094137839204de35f81378b1e04da07ec23101f900962cf8025804a29ea1b4ce1904f9050e25e8a8a826310fc098c44302633544098cd3f02630eec098c1430da9029e053813086c706fc1b1c3ef02110d6e540835b84c20a3a1a9c07907610d1e2af83478c461b62016c02d020103be36480ee867b091419ec1b7067b16246bc40d39bee034e00780d388ae034e00580d383ea034e01a80d39a8e034e22480d388d6034e0e380d3894e034e66d80d38492034e6a180d3887e034e23480d38dce034e12580d38002034e0cd80d38b9e034e06982d6859f1134167c451059f0ad4167c2cd059d0cde54483379c4a0cda19ccc230673155c61040b1854a02c6058802e864f37bc193cde7064f38141a9431f9c060c7e700831f8b4a379a187ca91061f0f5c187c6af03310c1e1bf8496856f0dfc26f41d39522074e1ac84be822729ec089c0ad022702bc15b411194fe044608981118222074e13181d2860b29fc182c589060b045c15742f7881e0c9a179ca7d05e70bdc179c2f3060b299c54542f785ee0c161f28a9086070e140c942f794ce2a2a179c3c315210bc610181fa85af2a1c16bcdf705af1a2c1fd4171897605c6256817183ea05c666d8171849205c66538171997a05c666b81718daa05c66a28171887e05c622181719a9e05c66a08171846605c62ef8170855f35dc157c4bb055f12b4157c1f5055f00d4157ccdb055f0924157cd49055f329c157ccbd055f335c157c6d5055f3514157c455055f11ac157c1c7055f0fd4157c46d055f002c157cd3f055f110c157c469055f1b9c157cdf1055f1164157c24b055f29f4157cd51055f177c157c2dd055f02cc15742518326094605282d682b3150c0acc29502b309440acc15906090b5e0e2861c852f0a5c04b422f848a08be12e822e85a3164437142c9882e0b262028450858b0b1453d42c784060b1e38381f6858b098c27c422d863e08b2161c64b06c50b0655581f8857f028415fc193057f07140fb42b794f20ade2af84f2856329e4158c0af0b650a9e19e8422853b0ce453d41df94fa077e26481de84ff16ac24140e381c6087212dca7b04b7049c12dc12d04b7164432b403d928e00f212ac95d04ab159c36d42538a9e02ca125cdf108f1077e31a8a7c83bb2a440eec3ed0c75074e388850883830f941e141a5870614420cfc1630329061e0e2853e82e30f2c1f541379c2e04de1f58137822a04de1198137890e04de1fb81379d6604de1228137826e0cb202ec2a300b9050e66b8143821e32fa05cc3e9017104e65458a6e826f1bac09bc2a31c2504c61b082f2823b27bc08ec9f10591042e4c2810b9522042e1f282c0821310dc084c42502133544084c23302130eec12d41039c1e123206bcf25012d034e36380d3994e0eba00bca93002f021c00bc387002f005c24c40cf87aa066205fc47d14f9023653c808d826a0236046812a81733cec208400380062a2a05bc4a3016f))))) (q (q (q (ReplayFast.packedGroup 6 0x3aac02f430b95120c2e226830b92ba136a180c36308c50346068830189a20c061d3830186be0c061c2830a85e72a4c179c4770c310ace323836a85572a2c537427580b60672126c3d3089d07ae1f481eb87ae07ae24383b0821b2a1c086c52d021b1fc41b740578896015e53c8057815e015e0b18056808b0114086ca81021b29bc5454045930a011654880458e62011639480458e5e01161768045932601164c8804594260116503804589e60116022810d865604361f2810d95160436255810d94ae04360c5810d9526043623b810d85e6043608681ea808b13e4022c731008b2854022c4f3008b2644022c993008b3cdc022c985008b2a44022cf25008b0bb4022ccb5008b09d4022ca7d008b3544022c31b008b086c022ca89008b3894022ca79008b03b4022c551008b0aac022ca93008b021c022c097008b0984022c4c5008b11dc022c6bb008b0934022c499008b2a2c022ceab008b1354022c2a9008b0114159cccd06010aae52b8a8a84eb285413acf3704eb261413acf2504eb2a2c13aca5704eb021c13ac49904eb13e413ac09704eb2a4c13aca6f04eb3aac13ac73104eb1ca413ac72f04eb13cc13aca0704eb284c13ac99104eb264c13aca9104eb0bb413ac31b04eb2a2413ace2504eb09d4155c2ab05671aec159c4ab0567062c159c10d03d729fc0f5c76106a90436545810d94de043608681eb83d60ace118851c83d7198c147410d8286043610d810d94f2043618d810d951204361e5810d89020436545810d80fe0436279810d83ce04360f5810d94fe043628e810d8cc6043636f810d893604363cf810d857604361d7810d8996043608682b381ee0ace1d682b38cd60ace33f82b382720f22155c14305572a44155c21b055729e4155c3cb05571204155c07f055713cc155c3b705570f8c155c34b05572a1c155c4a105570acc155c5090557353c155c2610557198c155c35b05570a2c155c1e7055729fc155c51d055703dc155c02f0557126c155c74305571d14155c2ab09df0eb4277c50509df235427742b38d920ace159850b8d6629fa13aca1504eb1cc413ac31b04eb2a2413ac4f904eb261413aca9104eb086c13ace2504eb3cdc13acf2504eb2a2c13aca5704eb021c13ac49904eb29bc13acdaf04eb025c13aca9304eb3aac13ac3bb04eb32d413ac4f304eb264c13ac2ed04eb128c13ac4c504eb353c13ac50904eb1af413acce504eb333413a45099522142610d85098776142665a8509999e0c066d7830199ca09d60ed8275806a09d666d8275849209d66a4827587ea09d6224827584da09d6005827587c609d66fb8275950e09d653f82759aee09d62498275893609d61eb827588d609d625d82758d2a09d632d8275838e09d62568275894a09d66f78275994e09d67028275997a09d6000827599ae09d636a82759a8a09d621f827588d209d6373827587f609d66f582758d8e09d6700827588c609d670e8275886e09d62c182759a8209d613a830184660c06759830187d60c061808509821e142608a8509804e142670b8509803a14262c7853689f329ac54543ff889629e21c0ca8b14d50dde17882c184060b020eac38103ab07541bb408d811a0ffa09cc13906ed03761c080dc84af0e0412b44f3811a1482199c38106650d8e1c08362868f0d1c1bb4131870204c207ec0fd06ed0b3e167837685a30b441bb42f785ee0dda13fc27f06ed096e046825a84ab09541bb411182220dda162c08d05890a76046829c82e30e040b844f1811a195a182c381060b0c141bb42af87020aba19cc33906ed04261c08108821f0e0408741bf870206fa256c38109590f761c083dc848f0e04123431b811a0c6a267c66106ed1306307837680af015c1bb44bf811a15f225ec08d09e512d604684f282ef05dc1bb44af811a152a24fc5db06ed07860f08376893b0234260409981320dda24dc08d0cad125e04684f280c301841bb44938b120dda248c08d0ae5123e046861685b30b641bb4167811a059a246c08d0a491226046854a890f15841bb4125870204921d9c381076508f61c0823c836f0e040db4235870208d2241c2d906ed098e1318376875b0eb41bb4379811a0de214fc29f06ed0dc6046837086e70dcc1bb436d86da0dda1b5c36b06ed0cee046833a864b0234192431386260dda240c55b06ed11f62a9837688f302342904227844e0dda230c08d0a2511362b383768897157c1bb44438b420dda213c5af06ed108e2cc8376883b16441bb44118b560dda204c59d06ed10162d4837687df178c1bb43ed8c0e0dda1f4c5f106ed0f5e2f48376875702341d543d5811a13e21e5c08d09e50906756833682570144095c3e5025704ac12043c582860f162ff8414843702342b2412b8256086a1e1c76707871dbc1e643bf84f60efe27582ca8713080c1c443b186f6162a1d7c377075f01fc1d7c5670911067e0d6819e873b196c5454237846e0e7608b83ea873714d41cdc055005d0e5e0dd81f8808b29f4022c0450be90e3e53e838f89a20322181c4df06070adc1814217842e2a1a1c4c70703f10e0e52b8a8a8703023461d4377811a29ea114c46304530fac114c437045308cc6a041a1907206862ae81a18df206820a2c3d3028b191c0a2c1ad0b75043653e810d8e0e043628a810d82860436046810d94f60436545810d84c6) (q (ReplayFast.packedGroup 6 0x9840adca9314ad02fe15580bf950202fe00280bf832602fe05f815b84c2056e5498382817f29fc05fc42b017f0fa405fc9f1017f056c05fc413017f1b4405fc4e1017f06f405f441387d20f520adc2ab02b72a040adc0b502b727c40adc22d02b70bb40adc0cd03a502d653f80b587d202d621580b588b602d615580b5950202d612780b5800a02d621880b5837602d60dc80b5816a056e549815b896e056e23b815b82b6140205ac42b016b116c05aca7f016b0fa405ac2ab016b2a0405ac24f016b0d3405aca89016b10c405ac1bb016b001405ac413016b29e405aca8b016b297405ac0b50997074c0c944b787b212de1e784b7833212de54984b788ee12de130861089230aac248c663150110c60fc843183f610c60568431955610c61ff846088572a44215ca8b14cd104e1f4837887b7112c1a840d79e6e035e53580d794ce035e52b80d686a30fa4230409f80a6027e04f84b6869b075c53f4331996a0d8a0bcccbd02f332fc0bcccb502f305e408742838b4e064a0ebc12903af048c0eb41538c8e054e37b84f28257116c54841139516044e089812b95222972089c02f02271a9c089c6ab02271acc089c1130257191c095c45b02572a2c095c1eb02570d94095ca5d02570c64095ca87025704e4095c4d70855044e01781139516044e202811394f2044e22d811383d6044e1b281138256044e339811394ba044e2098a86805f1c1c017c153005f08c4017c113005f00bc141c26105072a4c141c9eb0629044e3598490805f044c017c707005f054c017c231005f0a0c017c02f0a510a0e0a9828386a20a0e549828394ae2a2a017c647005f10cc017c405005f29e4017c0ad005f1c1c017c153005f08c4017c283005f053c017c0a3005f2644017c431005f2564017c2ab005f2a4c017c4fb005f0a24017ca8b005f0524017c17f005f2a24017c0df005f047c017c07f005f1b24017c54d005f00bc198c16306630f6c198c13f06630d34198c51106632014265413f827e0cc609e8330850710cc141c64f0625044e32381138866044e21381138e0e044e0a981138462044e14181138a12044e17181139356044e549811382260d42219c707086514263838509846214a2248c2310a51054e155828e8293109c0a4c15302930524248c621062506261f6818983121242283c0451a6d08b60038a1c844b29fc112c6b3044b27bc270417382e60896116822489f327c427cc29d09f31b2427044f38d4213ce05183da89b7028c35044a7997a337222cc64708b31c3c219c0450e6500fe01f843380520672210c4590843129c210c5a51bdd0d1e2a6834780aa0d1e03086a086130ae4165c53d0d8906de2c2847880bb05c402ec46900bb1b9c02ec31f00bb0e4c02ec5e500bb083c02ec01b00bb06dc02ec12500b9090e32382438626090a162c44b058b1924162c379058b1dd4370429b8a0e0a6e2ef8a7c841b02b4106c2010dad047e08f829a83bf0c440da41d7889a0b120d8cd51036308346a74191861229fa0acc44d02b1060e60480dc82ff11341ea410385c6040e0cd81038ad2040e1a38103834e040e226810394f2040e54481038596040e2a081038bda040e219818481470184051c4f30147136c051ca9101470edc051ca8b0147040c051c2710147028c0bfc2ab02ff2a04003410389b6040e548810380c2040e53e810388ee040e54981039516295a051ca7d01472a44051ca1d014729bc051ca5701470f9c051ca8101472a4c051c6ad014711dc051c4ab01470a1c051c4170147075c051c047014705fc0ef406189b601865488061855601866d780618d0e018665a8061877601860ed806180c2028e25680a3994e028e65e80a399ba028e2d680a387ea028e0c180a389e6028e32f80a38ade028e33580a38cca028e79b80a39e4a028e33f80a38cf6028e34180a39516028e75580a394ae028e53580a39526028e04b80a38362028e1b080a3950e028e6fb80a3924a028e26b80a38842028e17480a399ae028e50e80a38472028e02280a384e2028e6a480a39a6e028e23b80a39a86028e6a780a388aa028e21f80a384da028e13580a38016028e0e380a3894e028e67280a386d6028e05181038dbe040e26181039c4a040e23e81038902040e0c881039af2040e1a08102836313cc0d8c687036319fc0d8c4db03632a440d8c1830363197c0d8c56f036319ec0d8c6830363168c0d8ca1d03630dac0d8ca8903630b640d8c2e9036109d61b58a8881f707dc07dc0fb04e9033e53c80cf9522033e1d780cf86c2033e0b080ce89e7136c279c4f309f3249427cca9109f32a1c27cc45b063113ce26d84f3952213ce27984f9830613e633f84f98cf613e61db84f988b613e625584f988ee13e653e84f98cbe13e62b784f9898629fa279ca9309e72a2c52b44ef952613be594852287630eec1d844db9516299a26ac70709ab011405344878356121e132828a87c72a2c53340cd80f22cb2060c0cd01810e4e74d83939d320e4e1c983e395160f8e2c08a92879314b434c43b18aa229f211bc3c7046d0d561fb8355804e0d52158c6490561046e6bb811b99ca046e2e7811b94fe046e249811b8166046e087811b822e046e1f5811b8466046e1fb811b848a046e092811b885a046e19f811b8d16046e0cd811b82360c221d5c76b07550d5608786c280bf) (ReplayFast.packedGroup 6 0x3e40c1c1e1030503b638380ed8c8e03b60c680ed81da06260c4860c8507123c1bd41d18252074609181d1802e07460e88a7c8503191c2794273839a1b4a138c16b08c909ae0b0826b837218c20a2c1c1028b028c0a2407d80fa2a4212cc1d304b30e94141424181aa3c920bac39302e908fe23382588443030c0c941c7839a071e1f881c79a8e071e22481c788d6071e0e3822183b6088666d8221849208866a18221887e088623482218dce08861258221801e088622b8221801608862108221847e08862568221994e088665e822199ae088636a82219a7e088621b822188c608863638221863e08866f68221864e088637f82218d2a0886122822186720d520e8ca7f03a31e8c2674179837e05e20e6c2ab1b5d07061558a80837b109c0dec423073905a6166816985ee05a61d586d882b70e743344111825a04420a9c26b038d04be0fa812f87e604be6a3812f889204be22a812f9aa204be6a1812f877604be124812f994e129a085ca8902170adc085c37f0ad9029e32380a681db1a7c076c66d098503565458a6681a30db433b40cd832e03364c780cd8faa1332065ca7f01970fa427c40bf8ade189205ec1c1152102d62ef80b581aa29f2037c1d700df0b44037409f8896127202bc44d00af015c544406f889a12f200bc01700df0aac540401794fe005e00b806f85da01be30d804193e208b200bca7f002f005c020c04100df27c4037c0450459010603780419522010605e804188ee010653f8041813e01062558041869a0106544804184c2010600b80419516010605a804182520106091804189e201060568041882a0106073804181ee01060e98041800a01061af80418326010600c8041896e295a00cca790033073400cc0190083088c020c041033902f654980bd9516295a04fca8b013f29fc04fc3e9013f005c04fc005013f01ac04fc0b5013f29e404fc09f017b2a1c05ec017017b191c05eca7f017b0fa405ec06b017b02d405eca79017b001405ec0bd017f27c405fc0bf01971aac065c6b30197135c065c0cd019708b4065c2ed01972614065c99101972a44065c1d30197032c068ca5701a32a4c068c4c501a30984068c47701a3042c068c35f01a308bc068c60301a31a74068c22103a103365408a6e817f005c05fc647017d032e02a80cb877a032e1d48272817f29bc05fca57017f2a0405fca93017f001c05fc261017f124414540bd80de02f654880bd802e02f653f80bd87d202f603580bd816a02f653c80bd800a02f61a680bd951202f606880bd873e02f61ac80bd86be02f60c980bd877a02f652b80bd802e02f653f80bd816a02f653c80bd87d202f603580bd800a02f61a680bd951202f606880bd873e02f61ac80bd874e02f608380bd80a202f60a980bd950202f654980bd849e171a05ac40507b501be5338a8a80d7009423c403b82d214ca010c4bb004312b4010c1f500430fcc010c3f50043351c010c46d0043002c010ccdb00430924010cd4300431154010c46b0043071c010c421004302cc010c1bf004304c4010c46900431b9c010c0dd00431374010c0210021005e53f8017802e00ee5358a8a802f0f8c00bcf25002f0aac00bcdaf002f34dc00bcce5002f045c00bc3f1002f351c00bc00f002f2a0400bc06f002f02fc00bc1bb002f02d400bc3e9002f27c400bc22d002f0bb400bc431002f35dc00bc46d002f002c00bc03b002f12ec00bc4ad002f01ac00bc0bd002f07dc00bc0cb002f0de400bca79002f058c00bccb5002f07d400bc01b002f009c00bc1bf002f05e400bccdd002f0cf400bcd43002f115400bc46b002f071c00bc421002f04c400bc469002f1b9c00bc331002f118c00bc6c7002f05ac00bc627002f0a0400bc42b002f3cdc00bc34d002f2a2400bc12f002f048c00bc39d002f3bf400bc6b7002f066400bc407002f0d5c00bca87002f033400bc477002f0c8400bc3c5002f113c00bca8b002f3aac00bc4e9002d033679b80cd9526033604480cd94ae0902065c2ab01972a04065c0b5019703b4065c0cb019b033400340ed94d62a2a065ceab01970d34065c06f019702fc065c1bb01970aac065ca81019702d4065c9f1019708b4065c2ed019701ac065c0bd019707dc065c3e901970de4065ca79019705ac065c627019710ac065c6b701970664065cefd01973c94065cdaf019735dc065cd3701973394065c11701970fc4065cd47019700ec065c4bb019712b4065c163019732d4065c1f50197006c065c027019706fc065c17901973374065c33d0197350c065c455019711ac065c1c7019704c4065c46901971b9c065c3310197118c065c6c70197003c065c46d0197002c065c421019705b4065cf37019704bc065c12301970e74065c33701970224065c47701970984065c27101970ff4065c22f01972a1c065c3bd0d2d02f600280bd815a02f605280bd87fe0d42037c06f017b29e405ec44b017b0a7453f406f94fe01be19d806f869a01be544806f885601be545806f816a01be155806f950201be22f806f94fe01be4f8806f81da01be1f4806f817a01be313806f854a01be091806f825e01be03f806f82b601be0de806f952601be23b806f85fe01be1f0806f85d601be287806f80de032e066800680df2a24037c02b00df1314037c0cb00df0b7c037c06f074506f65458a5682b7))) (q (q (ReplayFast.packedGroup 6 0xee127803b898200ee0b0803b805200ee1ea803b8ec200ee3ba803b80ca00ee543803b8d6600ee353803b8d5600ee19d803b85a200ee20e803b88fe00ee01d806280cb0ff4032c6ef00cb0c44032c18b00cb114c032c32100cb084c27740638006018e06a8063849e018e32980638a7a018e26b869680770f4c01dc6f9007700ec031ca8700c714f4031c3ad00c7135c031c4e700c70ad4031c44f00c70c84031c14b152500ee37781de800704fc001c0d5000701bc001c0030077019401dc0670077082c01dca870077018c01dc029007712bc01dc497007729e401dc6c9007704d401dc13d079d000e09f8003897e000e5448003800600ea079ca8901e70adc079c10b01e712cc079c2b50db900ee257803b94f200ee0b1803b805200ee030803b81aa00ee01d80f381e603fe03581fa81e729f4079c1bb01e5000e06a8003827e000e0148003800603fe25780ff892e03fe25080ff94f203fe36680ff89aa1752079c13f01e729f4079c1b901e70c3c079c37d01e7064c079c35700ed035609580d59516299a01dc36d007500a609580298052035601280d581fe035606a80f3835a03ce32380f3863203ce24880f3950e03ce22c80f392920ab2014c0d5005300a4079c16d01e71b7c0034029805203ce14680f3825603ca014c0ff005308c4014c12b00530184014c16900531304014c1f3005307ec014c2f1005300a40ebc51d03af0c6c0ebc33503af0f9c0ebca8903af2a4c0ebc30303af0dfc0ebc3a303af01dc0ebc07503af10e427e4169825605a607f816982da05a62488169942205a624481698a3a05a61608a7881ff0ebc07fc23101ff05a407fc12b01ff075c07fc0ff0433122410cca7d043329e410cc26104332aac10cca93043307e410cc9eb0433080c28e40ff82da03fe06a80ff891203fe53c80ff955603fe36f80ff871203fa0ebc16903af04ac0ebc3af03af08c40ebc2f103af1474505416982d2075e54381d782560c620b4c0d502d30a2409ec53d027b03e409ec3a70501035609e80d58256035209eca0b027b0f4c09ec489027b29e409ec13d02d32a4c0a5ca8b14ad04f61d7813d846204f61ad813d8a3a04f653e813d871204f65558218814f29fc053c6a7014f1e9c28e408d8b6a2a22037c24f0005018626c8061827e0186030806f94fa01be037808d87a6023617b808d86b60236549808d892e0236260808d893e0236021808d8816023630a834280df0b34037c48300df29e4037c13f00df1364037c2f7011901ae022806b814e01ae3b5806a80c30184037c40f1511018609f806189b201862bf806180c201be226806f827e01be26c806f853e01be1e9806f875e01be103806f893e0f2a030ca7f00c3075c030c13f00c31364030c57f00c30a7c030c3d300c30ebc030c06f00c308c4030c12d00c30484030c5bd00c305a4030c14f00c31514030c3cd00c3018409ec04b027b062c09ec14b027b04f4116c3fd06dd05a609f816989b205a61018169893e05a20e6c3bd010d070611681c0808301040e041498292070202ec1cd00b900860e68020871708b40e042ab845a0702089c113038100be01781c0852f0e2c0e0424184820a5a08dc1cd02350a2e155828a87bf07041efc2ab090d0a3e155828e833f067c0e043dd8d5a07021dfc3bf038107560e681d484570704115c2ab045503760e680dc81fb03f40e040d3839a034a1adc2ab06b50c160e68304855f073415740978482025a1edc1cd0d8d024e120809287b307341ee4247839a091a044c24101110aee15d81c0879f0aac2aa4007800e07021e4c6b90381037e06f81c0849f093c0e04231846207021e2c4c9038104960e68124877b090424c41a3839a068a122c1cd04890ed61c581c084cb09940e041b3836607020d5c1ab0381051e0a381c0828305040e0427b84f60702133c267038109e613c81c084c309840e043af85560a3a144c2ab05110a36155828c835b06b40e0404b889a012e02583af8cfa0ebe33c86d68757136c34b429195160a461bd82908753050c1d4c35107530a44543437586ea0ea625183a9950e0ea60a18290874f04ac19543a386fe10521cfc45f15210e4622e8a90870b11ec548438388e62a421bfc47515210d661ac8a9086f31254548436d87be2a421b0c47715210d7e1e78a9086af0f94548435586be2a421a8c36115210d361ec8a9081a3034453e42f385e62a42183c393060d0d1e028834684e304fc138426b827e09aa1a1c6b7152108fe1c2823e82e704cc0b94339827e18c2198c44b075d068629c81a08173090405cc48b017109b6120842e80170734005c26d00150bfe0e682ff88da002a0e5c1cd0397115c00540b9848202e60e580b885d70d0c25642df897612b20a9c1cd02a5070e0e681c284bf073412f4293839a1ba209fc24f038104de0e68137883604de09b81988133070404cc261013308c404cc70701330f9c04cc4e301330a4c04cc099027f133c09fc3fd027f19ac09fc665027f04fc16fca8705bf04e428842a58cd60f22045c08f01170bf4045c08b09fd05365458a5681a32a1c068c6f501a31be4068c68101a31a44068c69301a3053c068c51501a31e84068c5c901a30534068c4e701a320c406841c7889a15a20c6c44b076906261c884f6830707340c1c3bb0307071c0c1cd4f0307153c0c1c4c50307) (ReplayFast.packedGroup 6 0x15c026ca87009b29fc026c013009b0f9c026c9eb009b27bc026c3c5009b2a4c026c361009b011c026c3e1009b069c026c1b9009b135c026c04d00a3151c028c0e900a30b2c028c66f0445013653f804d93d601361e2804d87ce0136549804d86c20136023804d87c20136257804d94f2013602b804d950e013604e804d850e0136142804d93de0136009804d845e0136145804d887201361e4804d887a013621a804d80e20136176804d81aa0136003804d811e013603d838e807b05cc2724013802600f61c8803d825600f6176803d951600f61ab803c807f0ac401fc1fd007f1ccc01fc14f062500f6003803d871600f653f803d82ce00f6250803d800e00f6535803d835a00f652b803d952600f653f803d807a00fe53c803f80a200fe0cf803f807e01360558a88807f067401fc0590bd900f6003803d871600f62258062802706b4009c03d002704fc009ca8b00273aac009cce5002729fc009c11700270fc4009c3f50027124c009c2df002735dc009cf3700270774009ca87002737dc009c35700270cac009c4ab002701dc009c35500271764009c04d002709e4009c0f9002703dc009c0f10027039c009cc0900272fbc009c0b3002706fc009c03f0027112c009c09f0027086c009c48f00270484009c695002734dc009c14d00270e74009cd4700272a4c009c0970027007c009c2ff00270d84009c013017b0ccc05ec4a5017b353c05eccdb017b0cf405ec2dd017b112405ecd43017b0f6c05ec1c3017b10fc05ec327017b0a4c18f403f94fe00fe249803f85be00fe0df803f827e00fe0ee803f86ae00fe255803f831600fe03b803f861a00fe672803f822e00fe1f8803f87ea00fe6bb803f9e6e00fe53c803f82c600fe05e803f94fa00fe6a7803f81e600fe009803f858e00fe199803f839600fe3d1803f99b600fe19e803f99ae00fe549803f812e00fe6a4803f8daa00fe224803f9a8a00fe0e1803f887e00fe210803f852600fe068803f9a6e00fe0fb803f85ba00fe1ed803f807e03fe4ae80ff889a03fe0bf80ff8ec2189201fca89007f00fc2e540d1808a034632380d1808203461c580d18e66034600380d18ec6034618980d181a21b7a05ec0bd01ff2a4c52b40f394f203ce0cf80f382c603ce53f80f394fa03ce16380f38cde145a026c28b009b03cc026c04d14f103ce54380f3951603ce16780f389d603ce5498a56809b0a2c026c231009b062c026ca7f009b058c026c0af009b0144026c19f009b0844026ca7d009b0b1c026c66f0a2d00f6545803d835a00f62ec803d86ae00f618c803d851200f6147803d895600f6543803d846200f60c5803d809a00f652b803d952600f6130803d89d600f61df803d94fe00f6167803d951200f653c803d8c5600f6022803d807a0a9a026c5d9009b0c64026ca87009b06b4026c289009b0cac026c0f1009b03dc026c357009b0c34026c28f009b0d9c026c04d01e70d94549404d86ae0136255804d87060136275804d85920136228804d82ba0136205804d809a0652066c2d1019b0e8406640d988c60f6a02bc05701b329ac545405780ae03665338a8a80af0d4402b40d58006035600380d5815629fa02bc057151502ae22680ab943a018e033862480af29fc02bc06300af0bb402bc00300af02ac02bc6ef00af0e3402bc18b00af295c02bca9300af0d8402bca7d00af070402bc00700af0e4402bc40900af29e402bc44300af02b402bc35300af27bc02bc3c300af0f5402bc17f00af2a2402bc31100af015c06ac21701ab033c06ac07b01ab101c0da40ab80c602ae54580ab94ae02ae54980ab896a02ae37780ab897e02ae24480ab872202ae54480ab94f202ae18880ab815e02ae06780ab880e02ae20b845280df097c037c18100df0f6c0ba406b80360372033c77507a90196302846080c7018c032ca8b14cd018e03180658dde128a031c35100c72a2c533406187a6018629e83aa8007000c53f403b867e0372001c00300772a2c5334029894600a605b80aa804b0d84012c2610439000e06a800380c2000e012800380fe000e2258003889a000e53c80039512000e2ec8003827e000e12d80038076000e014800380d6000e001806387fa018e14c80638dde018e15080638622018e17d806380ee018e229806385f2018e1288063818e0362001c00300c72a2c031c0d500c70094031c44d00c704fc031c02900c701ac031c6d100c71b24031c6b300c71a9c031c6ab00c701fc031c25b00c700ec031c44b00c729e4031ca8700c714f4031c4d700c701ec031ca7d00c7005c031c06300cb11e4032c06500cf065c033c1a900cf074c033c0a500cf0e5c0c94065950e019644a8065889a019654480658902019603f806581aa01960d78065875a0196281806589ce019608f8065856a01961d2806585f6064a031c02500c704fc031c02900c71acc031c6c900c71aac031403b951600ee030803b800a00ee23f80f2804b125c012c24f004b0354012c03b004b2a24012c02500cb1bec032c20d12ed00ee545803b892e00ee127803b805200ee359803b8d4e00ee355803b81aa00ee19d803b85a200ee20e803b88fe00ee0bf803b834200ee1a7803b86e600ee01d806586322a1a01dc4d700770c64086402580c2009606a80259516009624b8025804a00ee204803b94f200ee056803b84e2)) (q (ReplayFast.packedGroup 6 0x2fe53c80bf80e602fe6fb80bf9d5602fe77e80bf81ae02fe79b80bf80ee02fe04380bf877a02fe54980bf873e02fe1c880bf83da02fe1c380bf9a6e02fe06e80bf86c602fe00e80bf803602fe23180bd87b60472039c0af00e704fc039c00700e729fc039c31900e70bb4039c1e500e70e2c039c33100c500ee09f803b800e00ee53f803b807601ce18c807385da01ce0f4807383ca01ce1c580738662018a01dceab007704fc01dca8b007729ac01dc0d700773cdc01dc0770077021c01dc3bd00772a4c01dcd770077339401dca7f0077045c01dc3f100770fd401dc013007732d401dc49300770b7c01dc1f50077336c01dc2490077352401dc2ff0077000c01dcc0900772a1c01dcdf7007702f401dc279007700ec039c12d00e704a4039c1af00e71a54039c39d00e70a6c039c4a500e702cc039c1bf00e732f4039ccd700e71b54039cd4500e71154039c1c300e737bc039ce0500e70004039c073017f0eec05fc171017f043c05fc293017f0fac05fc0a5017f0fec05fc233017f353c05fc3db017f350405fc361017f118c05fc047017f109405fc3b3017f34dc05fc507017f086c05fc38b017f007405fc3e707c101ce13c807380ee01ce549807394fe01ce08b8073892601ce6728073800601ce6048073802601ce65a807394fa01ce038807386c201ce0238073855201ce0be8073837201ce1578073843a01ce69b807381ce01ce0f684148077004c01dc0030077302401dc13f007701dc01dca9300773cdc01dc08700770ef401dca8b00773aac01dc0bd007737dc01dca870077035c01dca7f0077045c01dc493007735dc01dcce5007732d401dc2630077027c01dc49b0077037c01dc17f007711f401dce25007701cc01dca7d0077005c01dc5df0077169c01dc19700770c4c01dc3870077041401dcd37007501ce53f8073893601ce37a80738df201ce6bb8073822e01ce1f8807387ea01ce249807385be01ce0fa807399b601ce12480739a9201ce17f8073877601ce065807382e201ce14d807380f601ce0cb8073862601ce1498073816601ce3d08073820a01ce69b807386c601ce1e88073867e01ce097807388c601ce25280739bd601ce12b8073838601ce1ed80739c0201ce1228073849601ce70e8073854601ce2168073800201ca05ec3d3017b29ac05ecd77017b339405eca7f017b045c05eccb5017b124c05ec22f017b0aec05ec261017b29f405ecd4f017b0eec05ec171017b0a4c04840a585be029665380a5997a029666b80a58daa02961f880a587ea02960fa80a599b6029612480a59a92029617f80a5889202960e180a58842029612580a5800202966fb80a5950e029634a80a588e202961fd80a5816602961ed80a5821e08a2048ca7f0123045c048c49301230b7c048cca7012332f4048ccd701231b54048cd7701230fc4048c1f50123336c048c24901233524048c4490123070c048c24b01230fd4048c2ff01231084048c0cb01230a6c048c0b30123043c048c3eb012308cc048cd41012310dc048c46301230f6c048cded012301ec048c12d02b501ee53f807b84c601ee24d807b832e01ee07783d480ef295c54540759516295a038ca7d00e3169c038c361044101860958061827e01860c980618142061a02bc67315150136598838a807b098401eca57152500c60cc8031868600c61c2803185da00c650e803187ce00c65988031878a0f82001c04d000729f4001cd4f00071764001c05700072a1c001c53d000737dc001ca7f0007000c018cf370063004c018ca8b006300f4018c2ed00630e44018c1c10063295c018c007006327bc018ca930063021c018c0ab006300c4030c3bd00c32a24030c3d300c32c5c030c06100e31944038c30900e3069c038c3b70bd900f6545803d809a00f66a7803d94fa00f62ec803d80ae00f66fb803d950e00f653f803d800600f679b803d802600f652b803d952600f6043803d877a00f6003803d80c200f601e8071876e01c648d807185c601c63128071889a01c6544807180e201d603d8075852a01d61e9810280e3000c038c4af00e329e4038c05100e30edc038c4a300e303d4038ca5700e32a4c038ca7f00e30024038c9ef00e300ac038c1c100e30584038c04501f500f6001803d895e00f602b803d950e00f644a803d809a00f653e803d8a7a00f653f803d802600f6165803d8cbe00f6335803d8cda00f6332803d857200f6171803d93de00f6112803d817e00f60e0803d827200f6226803d808a00f2030ca7f00c3096c030ceab00c335dc030cce500c3045c030c3f100c30fd4030ccb500c3124c030c2df00c307d4030ccdb00c30924030cd4900c30bfc030c44900c3070c030c42100c30eec030cca700c332f4030ccd700c31b54030cd4500c310fc030c29300c3092c030c00100c3055c030c64b00c301ec030c4d500c3032c030cd3700c30334030c2dd00c30484030c69500c30f6c030c39d07f5013602680619516295a028c34d00a310340c2404d952601361b0804d808e0136001804d84c20136026805180ae014654380518a7a0146009805183820146257805185da0146022805194f201461a18051898a01462558051876e014607c80518516014621c80518792014627a80518122014603a8051814a01463138051833201460048051803e01461618060809b) (ReplayFast.packedGroup 6 0x34dc020c5070083079c020c64700830acc020c38b00831b5c020ca8900830ba4020c433008301fc020cb1300830e6c020c0ed0083047c25c402380460106020806b9aee01ae672806b94fe01ae08b806b87e201ae1fa806b802601ae65a806b892601ae16f806b83ea01ae66d806b849201ae6a4806b85fe01ae1dd806b994e01ae65e806b99ae01ae36a806b9a8a01ae22a806b838601ae210806b800601ae604806b82e201ae149806b849601ae000806b827e01ae545806b94d601ae003806b807601ae16c806b94f201ae039806b950e01ae070806b9d5601ae06b806b9e6e01ae03b806b810e01ae1de806b952601ae05f806b88c601ae1ed806b9bda01ae334806b85ae01ae131806b82b201ae112806b89ae01ae14a806b8d2e01ae254806b86aa01ae1ac806b816a01ae03585ca80470104011ca8b0047001c011c03b00470b64011ca79004701cc011ca87004701dc011ca93004729fc011c0030047004c011ce9900473a6c011c39300470e74011c3870047230c011c8d300472354011c8c9004722fc011c3d70047123c011c71700470e7c011c2bd00470d54011c5a70047126c011c225004711f4011c4810047062c011c02301631824058c0e501630ee4058c31d0163139c058c51b01630a54058c79f0a5d01066bb804199ca010653f8041822e01061f8804187ea01060098041996a0106249804185be01060fa804199b6010612480419a92010617f8041877601066538041997a010666b80418daa01066a2804188aa01060e18041884201060018041981201060b880418526010612580418002010609f8041951601065358041800e010601d804185b2010653c804180e6010675580419e6e010603b8041810e01061de80419526010602080b18a0e02c605f80b188c602c61ed80b18162032e0bf80cb82b2032e1eb80cb873a0b5a058cd77016329fc058c11701633394058c013016332d4058c00301633024058c49301630eec058c17101630a4c058c3f101630b7c058c1f50163336c058c24901633524058cca7016332f4058ccd701631b54058cd4501631154058c1c30163092c058c0410163141c058c0bf0163118c058c3db01630c7c058ce1d01630bb4058c3f501630bfc058c42101630004058c13f01632a2c058ca6b0163001c058c03b01630b64058ca79016301cc058cdf701632a1c058ceab01633bf4058c0d701633cdc058c0770163021c058c3bd01632a4c058ca8901633894058c0510163032c058c39d01630e1c058c58301631634058c48f01630af4058c5a7016302cc058c0b1019b0e0c066cd4f019b043c066c161026d02fe16f80bf877602fe65380bf997a02fe66b80bf8daa02fe69f80bf886e02fe08480bf84a6353a058c13f01632a2c058ca6b01630104058c2ed0163001c058c03b01630b64058ca7901632a24058c0510163281c058c507016335dc058cce5016329fc058c11701630fc4058c3f50163004c058ccb50163124c058c2df016307d4058ccdb01630924058cd4901630bfc058c3bb0163329c058ccbd0163335c058c6d501633514058c4550163070c058c4210163000c058cc09016305c4058c2930163092c058c001016301cc058cdf701632a1c058c0af01633aac058c0d701633cdc058c0770163021c058c3bd01632a4c058c2c7016302c405fc6cd017f138405fc227017f098c05fc3d7017f0a6c05fc695017f0e7405fc0b3017f0fec05fc36301b102c624080b188fa02c603f80b1951202c667280b1822e02c61f880b187ea02c665a80b1892602c616f80b183ea02c666d80b1849202c66a480b185fe02c61dd80b1994e02c665e80b199ae02c636a80b19a8a02c622a80b1838602c621080b182e202c614980b18dbe02c635380b18d6602c618e80b18a5a02c602a80b1868202c605880bf819602fe05a80bf87b602fe0598300808304fc020c007008300ec020c2d9008329e4020c07300832a1c020c0af008329fc020c0e10083004c020c38b008302ac020c9ef0083018c020ca890083135c020c07f0083010405fcd37017f079c05fc647017f170405fc31d017f13ec05fc11f0735010609f804195160106003804194fe010605580419512010601d804185b2010653c80418776010602080bf853602fe05f80cd80a2033667280cd822e033600980cd996a033624980cd8006033660480cd8166033608780cd87d6033611980cd9c4a03366bb80cd87e203361fa80cd85be03360fa80cd99b6033612480cd9a92033617f80cd994e033665e80cd99ae033636a80cd9a8a033622a80cd8386033621080cd82e2033614980cd8496033600080cd80e603366fb80cd950e033675580cd81ae033603b80cd952603361b180cd88c603361ed80cd863e033670e80cd8b06033606580cd9d32033674d80cd873a03361c380cd917e03362d380cd893603366a780cd820a03361fb80cd867e033612280cd824a033615180cd9c32017a065c18301970cdc065c01d005502fe53f80bf892602fe00180bf981202fe05980bf9aee02fe67280bf822e02fe1f880bf87ea02fe00980bf996a02fe16f80bf83ea02fe66d80bf849202fe6a480bf85fe02fe65380bf997a02fe66b80bf8daa02fe6a280bf88aa02fe0e180bf884202fe0b880bf852602fe09f80bf951602fe53580bf800e02fe01d80bf85b2)))) (q (q (ReplayFast.packedGroup 6 0x1c018c031006f0e2c01bc3e7006f27bc01bceab006f00dc027c5cf009f05c4027cca7009f32f4027ccd7009f1b54027c293009f3514027ca8b009f1154027ca6b009f09fc027c1c3009f29e4027c421009f092c027c0af009f0004027c059009f3544027cd4f009f153c027c361009f0984027c047009f0a14027c3e1009f0a1c027c1a7009f0074027c1b9009f10a4027c19b009f08d4027c68b009f3504027cdeb009f0ecc027ce01009f118c027c3db009f0b5c027cde7009f3a6c027c393009f1794027cdfd009f0e64027c4d1009f02ac027c223009f2a24027ce25009f05ec027c019009f024c027c04f05c101660188059827e0166011805994fe01660358059827e016601880599516016606b80598046016601d8059950e016613f805994d601666bb805994fe016608b805999ca01660098059996a01660018059981201662498059871601664f78059800e016601b80598b9e01660b880598526016616f8059994e016665e80599d5601666fb80598352016609180599e6e016603b8059810e01661de80599526016616e805987b60166039805980ca01661ac805880e705c4039c29300e70fc4039c2df00e707d4039ccdb00e70924039cd4900e7329c039ccbd00e7335c039c6d500e73514039c45500e7070c039c24b00e70c7c039ce1d00e70fd4039c2ff00e71084039c00100e70314039c01b00e70374039c1d500e70174039c2a306d1016609f805980620166545805981ae016653580599aee016653f8059822e016667280598026016665a8059800601666048059892601661c5805993de01660118059807601665438059800e016601b80598b9e01660b880598526016675580598352016679b805980ee01660438059877a0166549805980b201ce1bf806480d70e2c035cd3700d7191c035c427036d01962f280659aee0196672806594fe019608b806587e201961fa80658926019616f806583ea019666d8065849201966a4806585fe01962e78065994e019665e806599ae019636a80659a8a019622a806583860196210806585ba0196069806587b601960b780658c7a01960e385ca80b301dc02cca9300b3008c02cc1a900b3179402ccd7700b3339402cca7f00b3045c02cc3f100b30fd402cc01300b332d402cc49300b30b7c02cc1f500b3336c02cc24900b3352402cc2ff00b304fc02cc03100b30e2c02cc9ef00b300ec02cca8700b3001c02cc03700b3173c02ccca700b332f402cccd700b31b5402ccd4500b3115402cc1c300b3108402cca8b00b329ac02ccefd00b3000c02ccc0900b305c402cc29300b33aac02ccdf700b33cdc02cc08700b30ef402cc41500b30d2402cc1ed00b334dc02cc2dd00b3034c02cc3db00b305bc02cc1a700b318f402cc1c7023900de49280378c96107a018ceab0063008c018c13f006304ec018ca8b006312fc018c0d7006304fc018c03b00632a1c018cd77006329fc018c49300630b7c018cce50063004c018ccb50063141c018c12f0063070c018c1170063000c018cc09006300dc018c3bb006305c4018c0bf0063097c018c24b0063118c018c3db00630c7c018c3f100630fd4018c1f50063336c018c24900633524018c2ff00631084018c023006304ec018c13300630104018c0af006301dc018ca9300630bb4018c07d00630114018c007006337dc018c1a90063048c018c12100632a24018ce25006305d4018c5cb00630144018c20f00633874018c58300632a2c018c11700630fc4018c3f50063124c018c2df006307d4018ccdb00630924018cd4900630bfc018c12f0063070c018c42100630004018cf3700631764018c09f0063006c018c0dd0063095c018c05d00630914018cd4f00630a8c018c6270063024c018c58f0061010653c80418c92063201dc0070077008c01dca7f007704fc01dc31900770bb401dc1e90077079401dc38b00770cc401dc065007701cc01dc41114f100de03b8037952600de176803780fa00de022803794fa00de1b0803784c200de2628037895600de0388037869a00de1548037803e00de0dc80e2804701dc011ca93004729fc011c1170047124c011cce5004704fc011c00300473024011c013004732d4011c00700472a2c011ca6b0047035c011cefd00473aac011c03b00470b64011ca79004701cc011cdf70047008c01bca7d006f169c01bc361006f0e1c01bc047006f00dc020c64b0083191c020c3b1008334dc157403780ee00de549803794fa00de1308037800600de1b08037818600de02380378b4e00de09f803785b200de79b8037810e00de1de803799ca00de6048037802600de65a80378dae00de1b5803780fe00de02080379a6e00de0ec803783da00de01b8059843a016607584c4808335dc020cd51008329fc020c1170083124c020c2df008307d4020ccdb00830924020ca7d0083177c020c0b3008305e4020ccd700831b54020cd45008310fc020c29300830fc4020c3f500833524020c2ff00831124020c1c300831084020c30500830b74020c17d017900de03b8037952600de53e803784c200de1b08037818600de02380378b4e00de53c8037815e00de0f3803783b200de01b8041890a010610f804180b20aa2011c13f0047001c011c03b00470b64011ca79004701cc011ca87004702bc011ca7f0047004c011c0230083) (q (ReplayFast.packedGroup 6 0xa0a025c02300970ebc025c4970097052432a404180a201060018041815e0106011804180fa0106020804b881e012e181804b830e012e015804b8b1e012e0f0804b99ca012e009804b996a012e604804b856e012e01d804b8776012e35f804b82e2012e00b804b818a012e175804b994e012e65e804b8166012e087804b878e012e36a804b806e012e10d804b8036012e11a804b9a82012e21b804b84be012e0ed804b87e6012e66d804b8472012e6a4804b8892012e0a9804b8496012e70d804b87ea012e005804b8842012e000804b847a012e12e804b87b6012e6f6804b863e012e18c804b9bee012e755804b9c2e012e13e804b8652012e77e804b94fe012e6bb804b8866012e122804b884e012e0de804b8546012e08c804b80ea012e043804b84da012e0e7804b868a012e0b2804b9c4a012e216804b889a012e34a804b853a0c92020c0370083008c020c013008315fc020c0410097013c025c07d009712cc025c03b00970eac025c5bb0097012c02dca8900b7014402dc05900b7018402dc355047d013e545804f9526013e530804f9526013e020804f8046013e2bf804f806e013e14f804f80ca013e027805b8046016e057805b83fe016e020805b8afe016e14f805b806e016e009805b8436016e038805b80ee016e0cc805b84d6016e02d807f94fa01fe1a3807f875601fe2dd807f833a01fe0258a8880ef0d7c03bc0b700ef12ac03bc14300ef031c03bc4e908a501c61a6807180a201c61ba8a8880cb0104032c02300cb15fc032c29f00cb2a4c032c16100cb05ac032c06500e300a4038c19900e3050c038c35f00e312ac038c0c700e3114c038c2b506c901960208065804601962bf8065853e019601b804f9526013e1f3804f83a2013e53f804f809e01960938065825a0196211849a809f036c027ca8b009f2a4c027c291009f0dec027c4e9009f134c17e404187ce01060578041806e0106011804187a6010637d8041875e010611880418082013e19c804f82c2013e0b5804f80b2013e549804f8222013a02cc4b10055013e1f3804f9516013e0e8804f8522013e1bd804f9512013e207804f89d202ea020c02300830f4c020c3af008308c4020c6fb00832a2c020c3e7008302bc020c0370083080c020ca7f00831474020c31500831b24020c3e9008307ac020c49700830c4c020c1af00830104027ca93009f0d94027c113009f0ad4027c367009f19cc027ca7d009f0d34027c26b017501062138041951601060118041875e010625980418292010604c803b94fa00ee1308070806f0c645434019810a040200bc019002f0c6400bc017150d006600c8037952600de17680378256013200bc019002f2a4c00bc013002f32d400bcd51002f0eec00bc1db002f000c00bcc09002f353c00bc54f002f0bac00bcca7002f32f400bccdd002f008c00bc1d3002f0d0c00bcce5002f0fcc00bc249002f0fd400bcd49002f005c01bcd37006f0e9401bcd43006f04bc01bc00b006f00dc01dc03b008307e4020c1b1008306e4020ca7f008335dc020c2bd00831054020c4ab0083011c020c4930083045c020c1c300832a2c020ceab0083064c020c3a90083111c020c199008302cc020c131008302fc020c42100831604020ca8900833894020cefd00830b94020c37d008309cc020cf37011100ee011803b802e00ee01b803b87a600ee2bf803b803200ee549803b802600ee056803b815e00ee020803b94f200ee29a803b8d2e00ee20c803b90060d9201bcd4f006f354401bc289006f0ebc01bc215006f081c01bc415006f03c40fc40178046005e2bf80178032005e54980179aa2005e0228017809a005e00b803787a600de1d78037846200de53f80378e0e00de219803793d600de089851c802f353c00bc019002f2a4c00bc045002f004c00bc023002f15fc00bcd51002f2a2c00bc017006f0eac01bc5bb006f1cec01bc74b006f1d2401bc733006f0c4c01bc8bb006f21fc01bc505006f1fec1b240199a9e006601b801980322a1a01bc3610645006653f8019804600666a7801984c200661ad801987a600661b08019802600662508019803200de09580378afe00de2558037876e00de34b80378a6a00de53c803784d600c60958031951600c60238031805600c616a8a568033008c00ccd4f0033098400cc4a100330a3400cc35b00330f4c00cc3610033169c00cc047003300dc00cc2ed003300c400cc2ab0033013400cc007003306bc00cc3e700330b1400cc0ab00330bcc00cc28500330a1c00cc3e1003329e400cca89003303dc00cc0e7003310f400cc435003300641344037804600de6a7803786b600de1e9803784c200de1b08037802600de2bf8037895600de1b58037876e00de21c8037888a00de22080378d2e00de29a803794f200de01b803b84b200ee022803b855600ee026803b87ce0f2201bc08b006f023c01bc09509fd00c601180319a9e00c61308031813e00c653c8031894200c61ad8031802e00c66a88031855600c6026803187ce00c612185268047000c011cc090047004c011ccb5004704fc011cf3700473394011ca7f004735dc011c4930047045c011c2df00470fc4011c1f500470fd4011ccdb00470924011cd4900470bfc011c07700472a4c011c08700470ef4011c023006306a4018c03b00632a1c018cdf70063) (ReplayFast.packedGroup 6 0x8c028cc0900a3004c028ccb500a329e4028c0af00a309c4028c1f300a3010c0284059803e016620780598006016618c80599bee01661948059802e016601780599a6e01660098059996a01660ed80598926016616f8059994e016665e805999ba016619e80599a86016621f80598526016600a8059838601661258059863e016670e8059822e016601180598afe016603e80599516016601b80599812016641a805992ba01661b58059889a0166312805986ba016635580598152016606f80598942016626b8059808601660f580598c52016653c805984e20146015805180b20146190805080af29fc02bca8b00af2a2402bc83500af257402bc36b00af113402bc62500af0d7402bc6f900af1bd402bc08d00af1ac402bc6ab00af037c02bc07b00af135c02bc3ef00af07ac02bc10d00af0d3c54b405189be014677e805199ca01467558051856e01462c780518606014610780519c2e014600d805184fa014609280518346014621d80519bfa0146709805184ee014611d8051865a01467598051809e0146712805185de0146126836a809f3aac027ca8b009f09bc027ceb1009f057c027c1cf009f09b4027c0b9009f021c027c32f009f1604027c3c11d5d005622a80159a8e005608b8014808b0d940d2404180fa010602c80418966010602182be807b14b434b4035805e00d669b8035801e00d600b80359aee00d60e58035802600d665a8035877600d60ed803594fe00d608b8035806a00f66a3803d889200f60e1803d884200f6249803d85be00f6653803d997a00f666e803d867a00f66a1803d887e00f6149803d849600f6000803d800600f601b803d951600f618c803d9bee00f6011803d9d5600f600f803d981200f616e803d87b600f618f803d9bda00f670e803d807a01060598041821e01061f58041846601061fb8041848a010615180418dfe010670c80419d32010674d804184fa01062768041917e010615e8041813e017201ec20f007b0a6c01ec4b3007b0c1c01ec175007b1f3401ec4df007b015c01ec40f0615007e545801f807a007e00f8006807b2a4c52b401f9e6e007e545801f9d56007e00f803d94ae073200fc003003f008c00fc02f003f00f400fca79003f0c6400fcdf7003f02bc00fc1f3003f058400fc16b003f00ac00fc0d7003f29ac00fcd37003f339400fc013003f32d400fc01f008329fc020c49300830b7c020c12f00830984020ca7d00830eec020cc090083045c020c1710083054c020c0bf0083097c020c24b008335dc020c46300830f6c020c31f00833874020c00f0083005c020c1cb00831084020c00100830ddc020c0fd008308c4020c16d00830104022c625008b1b7c022c44d008b3894022c337008b0244022c583008b06a402e4041807a010653c8041805e0106011804180060106057804183e601060b0804182d6010601b80418056010618c804181ae010669b8041801e010600b8041803e01066bb80418396010667280418026010665a804194fe0106249804185be0106097804184c2010653e8041877601066048041822e01060b8804182a601062108041817e010612f8041846201061bb804187f201060b68041808a01061b580419c4a0102022ca6b008b0eec022ca7f008b005c022c003008b3024022c013008b32d4022c6c9008b0f2c022c067008b0244022c13b055501066728041996a010653f80418926010616f8041825e01060a98041822e01061b58041808201162c78a88803f00f400fca79003f00bc00fc023003f000c00fc0af003f07cc00fc16b003f058400fc16d003f339400fcd37003f003c00fc037003f005c00fcc09003f004c00fccb5003f0ebc00fc3d3003f0dac00fca8b003f3aac00fca89003f389400fc007003f124400fca57003f035c00fca93003f01f400fc02b003f007c022c009008b1afc022c58f008b0eec022c3f1008b076c022cd47008b336c022c449008b0924022c00b008b350c022c43f008b054c022c42100831b5c020c481008311f4020cce5008332d4020ca7f008335dc020c49300831a9c020c31d008302fc020c52d00830d04139403d804600f601e8041875e01062468006807b004c01ec003007b008c01eceab007b2a2c01ec44b007b0c6401ecce5007b00bc01ecd37007b005c01ecc09007b32d401ec041007b1be401ec6f5007b0f2c01ec4a1007b123c01ec411007b07e401ec39d007b080c01ec03d008b29f4022c3bb008b035c022c0fd008b0a6c1ec40418906001a017c02f0083086c53c402f808a00be020802f805e013e1f381c0805f0114017c007005f2a2c017c1c1005f008c017c57f005f295c017c037005f004c017c02f009f0f4c027c3b5009f0f24027c491009f11f4027c481009f29f4027c18f009f1704027c145009f0a04027c41f009f13ec027c34b009f0a94027c807009f2014027c511009f0544027c317009f065c027c313009f1c2c399402f808a00be003802f951600be0e0802f94ae00be549802f804600be1ad802f94fa00be53f802f805e013e219804f87da018a025c0450097001c025c1c100971134025c6250097019c53f404195160106535804180960106020804f9526013e5458a56809702bc025c023040101065458041806e0106020804b9512012e226804b94fe012e159804b87a6012e025804f8676))) (q (q (ReplayFast.packedGroup 6 0x2400ac39f002b15e400ac2eb002b07d400acce5002b0fcc00acd47002b003c00ac12f002b002c00ac017002b045c00accdb002b092400acd43002b10fc00ac153002b108400ac493002b02cc00ac363002b097c00ac24b002b000400ac2ed002b04ac00ac2ab002b27bc00ac04d002b0f9c00aca93002b001c00ac391002b008c00ac3d3002b06cc00ac1ab002b0b6400aca79002b02bc00ac00d002b29f400ac3bb002b043c00ac3eb002b060400ac233002b0f6c00ac3f7002b0c7c00ace1d002b005400cc267003309ec00ccd770033091400cc2a30033386400cc27d0033006400fca89003f0dac00fc44d003f16cc00fc64b003f18dc00fc053003f2a1c00fcdf7003f046c00fc05f003f035c545401985460066003801985b2006653c80199526006620b80199e6e00662c78019880e006600c801f9c4a006e1c0824080330dac00cc255003316cc00cc6b5003318dc00cc40300330124169401599ca00562bc801585d6005624980158166005608b801586c600560fa801599b6005612480159a86005621f801584be00560878015830200561ed8015863e005604e8015825e00560a98015849600561f980159a8e00560078015801600562108015800e005679b8015810200562bd8015815600560c98015951200567128015803600562c7801583aa00561518240801b0f9c006c3c50a4d002600b8009804600260018009981200260098009996a002601780099a6e0026004800d94fa00362ef800d83a600361d2800d85d6003600680159dfa005600a8019807600660508019832600665498019810600660f9801983f2006615e801986aa00660b680198372006653f80199aee00661028019841200662008019805200662498019875e006664e8019869a006635f8019816600661e98019951600667558019821e00662a4801982f2006667280198b0200661f5801985ba00661828019825e00661b1801982e20066119801987b600660e480198386006612f801987ee006618f80199bda006613680198496006612280199c3a00660e7801986d6006654480199c4a00662c78594802b005400cca8b14ad0056004801594fa005600f801580460056549801584c200561ad80158966131a006c02f001b008c006c009001b29f4006c3a5001b074c006c01f001b00dc006ca8b001b20ec006c00d002b2a4c00ac261002b00ec00ac4c5002b0d8400ac5a7002b12cc00ac143002b0a1400ac045002b0e54288400d95162982004c5d90013011c004ca790013004c004c0030013008c004c02f00130054004c3af001300d4004c1f3001305b4004c1f90013010c004c3d30013007c004c009001b16e4006c029001b0154006c019001b0404006c039001b0034015c193005708fc015c36b151100361be800d86d62a22004c0130013008c004c037001300bc004c01500130ebc004c035001307cc004c16d0013011c004ca790013007c004c3d3001300ac004c271001307e4004c2030013010c004c14300130034004ca9300110036011800d851a003607b800d86b200361aa800d94f2003600f800d875e00361e9800d805e00360f9800d82da0036015800d83560036138800d83f20036021800d82820036018800d80820036190800d86f20036229800d84ea003626f800d801a0c0a004ca7f00132a2c004c365001301dc004c7a3001327ac004c19900131474004c0a700130c54004c009007b1aac01ec139007b135c01e40478026011e0118047806e011e0178047802a011e1d78047806a011e0f9804782da011e1e980478a6a011e22580478d2e011e49280479236064201ac023006b005401ac3af006b0f4c01ac28d006b00dc01ac013006b02bc01ac0f1006b29e401ac609006b14d401ac57f0d2d005601780158046005600a8035894207e200ac015006b2a4c01aca8b14ad00ae166802b85ee1b5a00cc3590033006420a40159aee005600b8015805e005669b801594fe00560098015996a00561dd801583b60056249801585be00566538015997a005666e8015867a00566a18015887e00561498015802a00ae0e1802b849600ae101802b846200ae00f802b806e00ae011802b8afe00ae08b802b99ca00ae16e802b87b600ae18f802b9c3a00ae2ec802b863200ae07e802b87f200ae01a802b8d4a00ae02b802b80b200ae712802b80a200ae015804789c6011e15e8047808e0102015cd770057005c015c02f005734dc015ca7f0057004c015ccb50057076c015c49300570b7c015cca7005732f4015ccdd00570cf4015cd43005710fc015c29300570054015c1c30057092c015c2dd00570f6c015c31f00573874015c5830057007c015c40f0057000c015c319005737dc015c32900573bf4015c117005701f4015ceab005700dc015c02300573024015c4df00570adc015c3030057083c015c1c5005702cc015c10f00570fac015c23300570fdc015c24500570a8c015ce1900570454015c05b005711bc015c23b00570cb4015ceb30057013c015c43b00573834015c58f00570b9c015c02b00c30d34030c04700c313ac229405b9aee016e53f805b822e016e249805b8166016e087805b87d6016e119805b87ee016e122805b885a016e34a809e80a3007c028c40f00a3000c028c31900a337dc028c32900a301f4028c02f00a334dc028c01700a3) (ReplayFast.packedGroup 6 0x1c00ec023003b0ebc00ec3bf003b29fc00ec0ab1511006e53c801b802a006e00c801b8776006e672801b82ee006e001801b9812006e009801b996a006e53f801b9aee006e08b801b82e20a4a00cc00900330bb400cc12b00330aac00cc3e70033013400cc3910033008c00cca7d0033098400cc35b00330d8400cc2f300330f8400cc2870033039c00cc09d019100166bb8005802600160008005802e00160018005801200161768005825600160068005981200160028a7e80230074008c01100330c840c44005996a00160bb800585be00160fa800599ca00161f98005877600166538005997a001666e8005849200166a4800587ea00162248005801600160e18005884200167558005809a001679b8005812e00160438005877a00160038005872600160028019822e0066055801982e20066052801995120066712801985b600661398019817e006669b801980d60dc200ac009002b0bb400ac12b002b013400acf37002b003400ac097002b021c00ac3bd002b001c00ac2ab002b339400ac001002b0e4c00ac177002b01b400ac069002b001400ac39f002b005c00ac023002b000c00acc09002b004c00accb5002b0a2400ac22b002b164c00ac3d3002b29fc00acd77002b29f400ac117002b038400ac3bb002b05c400ac293002b005400cceab00330b7c00cc1f50033339400cc3f300330fd400ccd770033072c00cca7f0033045c00cccdb0033092400ccd490033112400cc1c30033108400cc3bb0033329c00cccbd00330f4c00cc0a50033090c00ccd3700330b7400cc0d300330f6c00cc155003305642e54015800600561a882f4801b29ac5454001802e00060098001996a00060018001981200060048001873e00062bc800185d60006000800d83c60036095800d85da0036545800d94ae0036549800d801a00561dd8015994e005665e801583ea005666e801594fe005619e8015892600560598015821e005611b80159a8a005621f8015801e00566bb801585260056383801581fa00561ee80158462005601180158436005653c80159e6e00560438015877a005653580159d5600560f8801583de005667280158c8e00560038015822e005601f801587f200562198015809600560518015857200560de801586260056544801589f600560d78015814a005608f8015832600561a8801580a600560168032801f124c007c3bb001f0024007c12b001f3cdc007c2ed001f2a2c007ca57001f021c007c3bd001f2a4c007ca6b001f3aac007c1f1001f07bc007c017001f008c007c003001f3024007c013001f32d4007c3af001f191c007cce5001f10cc007c007001f01e4007c117001f06f4007c313001f0a5c007c331001f35dc007c2930149003653e800d89a20092000ca7f00030024000c2ed000304ac000c00700030004006c0ab15110006004800185da00060958001800e00060558001802a000669b8001800600066048001801200061cf80018af2000617580018026000665a800199ca00060978001802e00060fa8001822e000666d8001849200066a18001887e00060a9800189260006059800186c6000612f8001849600061f980019a8e00060078001801600062108001837e000665e80018256000679b800185da000602680019526000600380018556000601180019c4a0006000800d851a0036144800d845600361ef800d84ce00361e9800d8366003653e800d9aee003616e800d85b200361dd800d87b6003653c800d821e003618f800d815e00361f5800d846600361fb800d848a0036151800d801a0066170801a801b0124006c0c1020d000671280019a6e00060098001996a0006001800198120006175800183ea0006672800187e600066a38001801e000609780018016000600b8001822e000666d8001849200066a18001887e00060a98001884200062498001816600061b1800184be0006125800180020036004800d82560036176800d800e003603c800d809a0036549800d8556003679b800d872200361cf800d804600360a0800d828e00362bd800d80c60036250800d9d56003604b800d88960036067800d94f200366fb800d803200360d5800d801a007e53e801f8776007e087801f8302007e1ed801f9aee007e125801f863e007e70e801f8b06007e02e82468033004c00cccb50033000c00ccc0900330bac00cc493003302cc00cc1bf003332f400cc1170033002400cc12b00330bb400cc007003301e400cc04d00332a4c00ccce500330e7c00cc0170033008c00cc3af00330d6c00cc265003335dc00cc2dd003329f400cc3db00330eec00cc021003301cc2f240159a6e00560098015996a00560018015981200560048015873e00562bc801585d600560fa801599ca00561f980159a8e00560078015825e00560058015802e005608b801599b6005612480159a86005621f801582a60056210801589260056059801586c6005612f8015849600560008015837e005665e80158256005679b801585da00560268015810e00561de80159526005600380158722005601180158136005604e8015802a00661ad80198af6006675580199aee006616e801994fa006605580199dfa00661ed80198776006654480199c4a006618f8019821e006670e80198b0604da00acd37002b004c00accb5002b000c00acc09002b)) (q (ReplayFast.packedGroup 3 0xe155800387ce000e1c8800394f2000e00a80038282000e0a380039d56000e00c80038776000e00280038356000e13d80038022000e0138003821e000e53f80038026000e65a80038002000e0bb800385be000e0fa800399ca000e1f980038776000e6538003997a000e66e80038492000e6a4800387ea000e00b80038892000e0058003878e000e36a80039a8a000e21f800382a6000e21080038012000e095800385da000e00380038006003e604800f822e003e055800f801e006e69b801b817e01ba002c00d000b29e4002c015000b0064002c01b000b001400ec6ef003b0c8c00ec009003b04ac00ec2ed003b) (ReplayFast.packedGroup 2 0x10007299c5454001801200061768001825600060008003809a2a4a000c009000304ac000c2ed00030aac000c00700030004001c44b0007018c53f40018012000617680018256000602680019e6e00060068001812e0006000800382ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x22000000010000000110022010000000100020001000000000520100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x22000000010000000110022010000000100020001000000000520100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x22000000010000000110022010000000100020001000000000520100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 53, 56, 58, 96, 113, 128, 160, 169, 173, 184, 188, 220, 253, 257] 0x22000000010000000110022010000000100020001000000000520100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ false
    have hv : Q7.OrbitH7.ext p d 128 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
