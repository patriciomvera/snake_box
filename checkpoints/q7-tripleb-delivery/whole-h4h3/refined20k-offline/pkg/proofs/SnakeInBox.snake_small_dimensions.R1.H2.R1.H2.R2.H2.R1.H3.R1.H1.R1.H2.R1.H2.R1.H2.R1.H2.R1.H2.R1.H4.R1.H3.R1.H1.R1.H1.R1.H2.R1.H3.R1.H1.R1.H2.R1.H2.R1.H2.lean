import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1857032aa)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b617c2d853) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39452865)) (.fork (leaf 0x15623445883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1c23746d89d)) (.fork (leaf 0x10a175) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d459833) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842e851) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224447889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1d439833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3346288d)) (.fork (leaf 0x1d21c434867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4778ed)) (.fork (leaf 0x1be2844f81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1ec3983b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2bd)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c638a7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x128820))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2744681d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722d452895) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a631461883)) (.fork (leaf 0xe619c31843) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61ec39833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4f01e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233448851)) (.fork (leaf 0xf61bc3584b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021fc3783f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b616c2581b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744688b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1101c7)) (.fork (leaf 0x1ca1d432845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1340e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1161bf)) (.fork (leaf 0xd619431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x104a07) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17a2d45683d)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3bc73867)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c43786d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d452825) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1141df)) (.fork (leaf 0x1021e42c839) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x103163) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x79072)) (.fork (leaf 0x1e22c4568a9) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43584d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a839) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1887092ac)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b616c2984b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xda1942682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844e821) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1a432825) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644b889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21dc39837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459833) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe619c32863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224446889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a433849) (leaf 0x123896))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc3583b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee39c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b897)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021e43a859) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61cc29833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45288d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3584b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14622c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b5)) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2744888d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1662ac51883) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1cc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac33863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2644a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61dc39833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x85)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3686b) (leaf 0x124898))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f43683d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11318f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021c434831) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba334658c5)) (.fork (leaf 0xd219c32829) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1121ef)) (.fork (leaf 0x17e2844f88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xde19c17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19431845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x12689c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239452865)) (.fork (leaf 0x15226444809) (leaf 0x134838))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a839) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15687c)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19623c45883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc39867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x18620c21803)) (.fork (leaf 0x1762d459893) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1021842c821) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a224447889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc31833) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1d22a452889) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a433829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x106605262))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc53897) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x63e)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c53867)) (.fork (leaf 0x10e18d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x106a0b) (leaf 0x130830))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee15c1b817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a631c61883)) (.fork (leaf 0x1c61cc33863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x10a139) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2744c895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61cc31853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5a034)) (.fork (leaf 0x1622b44682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x12589a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043c871) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd219c32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(finish h)⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18ff1862e)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c629451883) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1151c7)) (.fork (leaf 0x1ca19422825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22844c889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc33857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023045f8bd)) (.fork (leaf 0xe619431843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc31833) (leaf 0x12b826))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f460881)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e2344668c9)) (.fork (leaf 0x104169) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021f43a86d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xde19c27847)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xbe15c2781f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de39c53867)) (.fork (leaf 0x10d18f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be35c63897)) (.fork (leaf 0x1021c437831) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21a433865) (leaf 0xced96242))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1be2844f897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1181df)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b897) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219431825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x610a212422843084)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3a472865)) (.fork (leaf 0x15224444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d454839) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15787e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2444688b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1b42682d) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ca1d436865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644a889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21dc2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1e62d459893) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1101bf)) (.fork (leaf 0xce19431823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x1a228448889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61dc39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda13425845) (leaf 0x2023fc7e881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a432849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16e29c4b837) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x108a0f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1141f7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1021e434859) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac718cb)) (.fork (leaf 0x13e2644b893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6704e)) (.fork (leaf 0x1da2b44682d) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e63ac71863)) (.fork (leaf 0x14624c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b9)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15a2744680d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a232462889)) (.fork (leaf 0x1ce19c31827) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13a2540e815)) (.fork (leaf 0x1722d4598a5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a472869)) (.fork (leaf 0x16a2744a893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61ec39863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x87)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be17c2781f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11718f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1d439863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15229c52889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3346584d)) (.fork (leaf 0xe21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x114a27)) (.fork (leaf 0x1be2fc5089f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1b434865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2d459893) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b635c69893)) (.fork (leaf 0x1da1b43584d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da394628a5)) (.fork (leaf 0x1922a444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x185703604)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ca31452865)) (.fork (leaf 0x15623c45883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1a432825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x110197) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10c175) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x1762d4598a3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842c851) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16224447889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a452889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a433849) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023846c8a1)) (.fork (leaf 0xfe1ec3585b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2dc59837) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bf)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742681d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239c63867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2d452895) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19631c61883)) (.fork (leaf 0xe619c31823) (leaf 0xba56d236))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2744c895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1be3746d85b)) (.fork (leaf 0xe618c29833) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5702e)) (.fork (leaf 0x17a2c4568a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133836))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a899) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19a2744688b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15629451883) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1111c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x118a2f)) (.fork (leaf 0xd619431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a625c49883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc31853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021f43d83d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de39c638a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c437851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e2844f897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x116a2b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xda19416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x10c163) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b448831) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b435865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x188f0a2ac)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba354698c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xea1b432845) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21dc33857) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xce19431843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728a9)) (.fork (leaf 0x16228448889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d21a433829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822f45a89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ce38c53867)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x112a23)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3946686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc35863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1aa2d44a815) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6585b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6604c)) (.fork (leaf 0x15a2944682d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18622c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf61cc35863)) (.fork (leaf 0x1822e45b899) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2b7)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62ec59893) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619c31843) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b23544c859)) (.fork (leaf 0xf61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1c234466851)) (.fork (leaf 0x1d61b435863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11518f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x110a1f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21a433865) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1131ef)) (.fork (leaf 0x1be2844f88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x131832))) (.fork (.fork (leaf 0x103153) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc53897) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca19431825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b472865)) (.fork (leaf 0x19226444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2f45d83b) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1568fc)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b617c2d81b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1962ac45883) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1b43282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21dc39857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619c32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14224446889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21e434867) (leaf 0x123816))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c728e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d857) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x10f18d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021e43a869) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a632c61883)) (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61cc31833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x17a2b45288d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x12622c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b3)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2744888d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba35462895)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15629c51883) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc33837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0xe619431823) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c64869)) (.fork (leaf 0x13a2644a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61dc39863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1a233464851)) (.fork (leaf 0x107169) (leaf 0x124818))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d639471863)) (.fork (leaf 0x1021f43a85d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11018f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be35c63857)) (.fork (leaf 0x1021c436851) (leaf 0x129822))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c6584b)) (.fork (leaf 0xd219c32849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x14227c4b81f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x10e1b1) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0x12681c))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c48821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239462865)) (.fork (leaf 0x19224444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0x109159) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d44c839) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2444688b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1da1b42682d) (leaf 0x12789e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10e1a1) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x10d1c7)) (.fork (leaf 0xea19422825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc598a3) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1141bf)) (.fork (leaf 0xe61ac32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12e25449883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023fc78881)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a432849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce39471863)) (.fork (leaf 0x102a03) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x20230440841)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b857)) (.fork (leaf 0x10c16f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1101df)) (.fork (leaf 0x1021e434839) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1422741081d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x101163) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16e2644b893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ca38c62865)) (.fork (leaf 0x18624c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2bb)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744680d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2e45a895) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19631461883)) (.fork (leaf 0x1c61ac33863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x10e1d9)) (.fork (leaf 0x1e61ec39853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x4e01c)) (.fork (leaf 0x15a2ac5288d) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e234466851)) (.fork (leaf 0x1d61bc35863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10aa13) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x12223c46889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1d439853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21a433829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1161ef)) (.fork (leaf 0x17e2844f81f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8a1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x105603262))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc4b837) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ca35462845)) (.fork (leaf 0xda1a432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x108175) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39462865)) (.fork (leaf 0x11e23445883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2ec5583b) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a121c7c38f16d9111e5af898d0d491116199832d04c5110e139878b0e461c6a220c17b094910fe13987230e9a1c6a21ec29317920a32217c1f716c5109e4f289e704c910862248576883f1aa45af44198b2e15aa205c99d13462df2200c943080110264c2897d16f90ece1d983b504c5101611a891f0803251c13443f78d5a2d7a1fac1270252099a1eacb670b32024412143d38b3215aa1e5c8e511d209921e1c56b07830ebc1d68262846b246c11a891e877b10c421e83bb91c625d21dcc3950736099a1d5d01520490b8e1718e5c87530b8c72d43a385c639621d0c2e31cad0e7e1718e5485870b0c6b74383858635b21bbc2c31ad50dce1618d6886e30b0c6b342d185a235821afc2d11abd0d761688d5c86b30b446ad435785a23562169c2d31a850d561698d40869f0b4c69f434b85a634f21a4c2d31a750cde0058d3285bf0b7c670432985be337a193c2df19b90c9616f8cda859f0b3c66042d785ae32c2191c2d7195d0b6616c8ca285970b6465042c599260b141658c8486430b14640431f96ba18ca18ecb5d0c5d0c6e5ae862c86332d6431042f596ae0bd20b1cb5702c50c5e57d86690f610c565b08093062710d408c42fd8752098a17dc6f30dea2df217cc26d0cc223c432a42f3823a2d82173ce6f1ce20b961898b6c85c739440008e5285c307cc5b142db96c6014c5b64097812e2d9a169cd3704e634e2168cd551aae05f65b1817d16cd0b366a28bb51a8d0b1e6b88d7303762d8a161cd6304ee359215dcd231a4233dc5d78cf88017339400582dd05be347415d8cd119c233c400582df059e347415d8d1f1a0a341c67b8cf919da337c1708cce8577343c6868cc717463322005c2e305ca0b7c67182dd19aa0b6c66282d7196e0b4c16182c7059a0b4415d800b20464084623400b8016315215dc2bb18c50b461688c6c859b0b3463d42c7858e322a161c2c319350b4e1698ca885cb339467a42e385be0b741678d091a1633dc67c8ce519e2338466982e1998232e45ce8cba858b0b14637826b18e10b161628c7285bf335c13a8cd885bb0b3c16d8cc2859f0b7416f82cf05960b1464a8c97191e320c6428c7f18e6062c63842df85b2329216ec2d719650b6e16d82d905a6329a16dc2d719690b6664e8003193d0b5e655826d19590b4e16182cf19310b0e16382c319110b1e16682c718f10b3616882cd18d50b4616882d32042407c62242d38016314a168c2bb18c10b3e16182cb190d0b0e16382c318ed0b1e16682c718d10b3616682cf203e407462142cf80163142166c2bb18bd0b2e16182c518e90b0e16382c318cd0b1e16382cb203a406c62042cb8016313a163c2bb18b90b161618c65058a0b1c80c901718790b1e0058c4a858b0aec62c42c385860b1480d9019187d0b160058c4c8587316c15dcb5b18ad002e5ab8c48801300245f9800a857300245f8800a855f00245f7800a855700245f6800a84fb00245f1800a800f00245e7800a800b00145c6800684ef00145c5800684eb00145c48006800700145c38006800300045c2800284e700045c1800284db00045c0800284d700045bf800284d32d745ac8b7884cf2d6c5ab8b7684cb2d645ae8b7484c72d5c5ad8b7284c3002c5aa800884af002c5a98008848b2d240054241968e002a11fc9c3001508f64df800a847726f400542399372002a11bc8a5000d08d644f8006845b218c001421b90be000a10ac857001508363a3800683e31d1400341ef8e86001a0f5c73f000d079e39e800683bb1c6400141c78e2e000a0e2c695000d06fe349800683571a1c003419b8ca6000a0ccc649000d065e3238006832b190400341938c7e001a0c8c6050005063e3018002831b1804001418b8bfe000a0c4c0070bfa00120c3c0070bf600120c2c0070bf200120c1c0070bee00120c0c0070bea00120bfc0070be600120b4c0030bde00020afc0030bda00020aac0030bd600020a9c0030bce00020a8c5e10011053e2ee8008829b175c004414b8baa00220a4c5b10011051e2d78008827f16b4004413d8b56002209cc5a9001104de2d38008826b14e4004412d8a660022095c5310011045e22280088227110c004411188820022087c3290009042e193800482130c94002410786460012082c321000903ee18f800481f30c7400240f386360012077c319000903ae18b800481cf0b9c00040e585ca000206fc2e30001036e170800081af0b7c00040b585ba0002059c2db000102c61698008815f0b4400440ad83360012055c199000902a60cb8004814f065400240a583260012051c191000902860c78004813f0634002409d8316001204dc189000902660aa8000812b05440004083829a0002040c147000101f6058800480eb02bc0024073815a0012038c0ab000901be054800480db029c002406b814a0012034c0a300090196050800480c7027c002406180e6000202fc07100010176036800080b701ac000405980d2000202bc06500090116031800480830184002403180ba0012016c05b000900ae02c80048053015c002402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3cf2018c031025201140998b5f06ca262435443c38b2a0f0a2e2c599078514c67898f150a6217122ddc26d0cb61952226cb6f0b2a16ea0abc273089a05740ab454584da151227ec26d0a8913e643f8af7123901de136809100ed112e5228a4709fa13e2174c00105de112c174448984e606cc0bb815680130024244464395262ac4543464186162db231fc2b510950ec61d883d28c7b1e1417c406380e2018c1ed463380ca01d41ed463196be1a9c5fe83f6824315cc5f0856e823b047409044a5894a2dba317c7ab16c918b63d48b648c57000443542ab85562b22314ca3916dd18965208b6e8c4728ec5b742af855e2cda310c005114d187651b8b6e8bb728fc5b742b98572176a30ac6a516bd183e3538b5e8c1b0004174460b812e2d74340460984e6055a303c26d00ed03fe07f8b5e820304045af410382062d7a302c26b005d0cae002832a894f129c5b744af895e2dba256c4ad16dd12ae2558b6e833b09dc0ce41f583ea2d8a033c00300cd0b56139871a848f091c5b3424984922d9a003c00705a9092e1258b6687130e245b6460385722cfa1c8c39116d90e1e1c38b6c8c0300245a545ff8f4e2d9208dc11b16c1046608c8b608bfb1b6c5b045fb84da19522fcc6df16c1178e36b8b60869f1b745b043478db22d82193c0090bc50b661a783271a5634b46918d2105760d1c1938d2b057634846918d2d0dd6343c6898cfd19ca0b621a3cb5f025e34346898cfd19ca0b62193c327068e17e41938ce505b233fc673832503ee155419182cb0b0a0c8463e8b9318fd17e61938cf919fa339416c434799ee33f467282d886830d041a382628bef2dbc2ce8b6f02f60cda2fac0cd0192098a2f9cb5f103a19a420f41b596c606d40ba82e08be325bc61289748bdf2d8c0b8820103f9047e08f8b6087172db41c3838b060a011413345858b0a3242291c5231fd117b62918fe6864f0c9c68c45558aaa32f20fbc1f7199517ae1048b628bd32ac454445e7807a015c1b245e596ce024c15e82428bc33f0c55a8fc48bbf3b0c1ce8ec48bbb3c4c4a48f1488730ad421c86d50235086e4b8821b123517661b180fb06c9175e00282668bab38dc15a8e348ba738246f68de48b8b25445be45c396be04045d380fe8b7f26244c1833106c516ee18884ae8b6f0dac5c883668b672d9c2ce808b048516c606785cb052907ee0fd8b628b5f2bd45778b7c8b5b10244ba45ab928a25045be45a98b3a090a2d3c51d034a13b22d2c74d0eaa09922cfcb390c490ad615a8b668b1f0a6c145458b845608a4131438d871a2db2297c7570eb20992254c4a916dd0cde290852e85bb09ac30442d396ca1ebc60587aa85a32d9457c82cf8e4e1e9a166c8f111da0992091cb6105e62e8409142c392e630ac4b7400b859a162c16182d105ae354c169800b19ca0b3c676833705763402005c33705760b746828d1b001634d22c5c2c71af90b366c78d8d0b160b346bf458b85ae353c1af838306ab0b1c6bd42d786aa162c1938d1b05ae0b74683458b9a620c9c68b8d0d1a1e34bc6918bb11a410c9e16b8d0319ca0b661628ce885af0b141678cee858b0c9c2c5858f05ae0b642c282c48b1f155465f458b83ee33322c2cb6d16c6323c02a8c8c8b03390c0038e448aff39f40028e7e8aeb3a2c45b8e8c8ac73d3421b8f4e8ab33ee42878fba8a473f942918fe28653401415c900685bf4034004900e85bb0b3c67982df03ee0b7466842cf865215642aa82ce8ab307dc667455599722d943358cba8487090c5b3455396ca2be42a6c72f0f4d05ce0b9820103f507de6638097199107ce5b181f3013a07da19ac001066a15322a7ca9d1505153617782e88a971eb45b2454591ee197c32a454182fa025c121453d8cca09b447b866d0ca914ee5b28afb0f5107ae5b281eb03ce1ea229cca0b1842283229bc7a516c914d604582668a6737e46fd87f916c914c678989591e290bf61d282fc849b09345b340f387ae03cc1ee452f86221292295c9d313aa0992291cb0916c9147e5b086d90356146e372826889731aac5af44b7896e12e41334519817a0304131451388d2119c131451196da10dc1c8450b800a05240a3832a8a0f247c610892083572d8436c81ab0dad14061dc836489fb1c0c3828b7c89f3292c5238a45149209a437e86ff16f913ce7ce8a4d1f3d13c64aa895b04d113be1dc838e89d7275c54044e9856e13960d0843c89c712bc5dc84a889c324144b7425f9bf2097c6fd44a196c62db4250851d08fe0e1c0f980ef013a099a229c90508a51376454826489a33fac2d18fec83f32edc0fc44cf93c2277c13244c787162db2262cdab1b81130e37386e9091913065af86b50d5504860908b60897f2d8c0fe8bb9085d12f6290838c89773f341558fce896b2f14145446b856211aa259cf9d1f3e295c52c8268823b2d845cf811c89473b9c77d427d9eb609f47ae449b9fde126a250cb6d0a3a0e2a23cc4791ff1126e23c8ff68923291c5228b7c886f10dc5b6448d962a2c345be448b947a2dba244cb1510862d2a243cb6f147230ec51e44858ea22a22240c72b04d111fe5b1851d085d11f67ce84bb1f3d11e67f982af1fe911de3cd879904c911d63528b5e88e71d44544447193ba2a2a235c221051107f60fe8b6288bf06fc0f7826884ab37e412a8dfa88a7240c1324451915a)) (q (ReplayFast.packedGroup 6 0x18643928bfb0c1d1e3e37386e916f91c963928b5e8f0321fc3bfc66912351df65fe89228ef72d8c0288b630a4205ec0db82e083df17fc0f7862e8ef30c343064085806e181203cc08500f11d0e2bc857685970ac43a1420f9b4a083c6d342c596ca18b4603862e85770b1415d82ca8eef3b343bacea31d6d1dc60d080388edf3e745338f9e841336941048da68ed73c4c1f98f148073099c352803902891d9e5b784a917aa12b23b2cf7f1f211d8e5b0809302311d7e1aa838289e33c4c2788f148ebb2a7c541475b90e218aa10fc345067e098a10ec21d043e098a3a9c72304c9168658c85a116dd1d3e72f887f1cc11d2e6fc87f51bf5050604b83d68277348c690813b0282099a3a4cb61056e04623a3cf0b1e41181e494891e80f301e43034745856e1d0e0dc82888e831694541473f9f061cf67ca8fa48a4b3f0c2928fc48e7715fc2b184790b0a0d5424d83828e730a6c27447378cc217ea399c65d0bf51cc61448bbf051d1c9630c86e509711c86200826910ee248236dca97138e1b6a38ec4f70b4d1c6e43e8b0712351c6633c85fa8e2f2d7c4ca861b0e251c56372845e8e272d7c334882d0c290aa6330862c85330a64154843c8e230a64153828e8e1f2d9c2ce817b0bc91c365af86e30cc6107a36dc66d0db51c2e2b580c38b322d9a05fc0bf0186098a384c981131e1242383c247176e0922382c2210d991c0e5488a8a828b074c5d981d8828705140a18b7a8dff2d7c225866d0c2e18c237ec0970126178a05dc42d0176105237ac74f0e960992232c46513c62dba379c19f0c111bbe1b28bd106d11b865af881d0dc6198c4c6841e8dbf2d7c33286e3083d1b765af89870cca1b8c411841e8db7283c50688790db31cb413446d79396273413246d390e618aa368c81b0ea2204a366c0c50d4119b65248a4b04d116ee33685ba8d972d9c1258ba5049907e65b181f9085d1b1e3a88a9915191afe04b867907b51ade187860c8d6708845b346ad844e089413146ab85de098c0ae8457044a1aa60ba86088d4f118c2308262839f073c5de81d08d4b080410282668d47033c21684148d430ac414d81a10529138e2718b6e837b00d40de86048d3f27644ed82648d0722d44b7465b9e4619567838eeb1de50e867b78f430741194e78c8f2c8ca33bbc781464f9d923b7a173c2e71d65160674f8eb28aeb16042ba464d9bfe3852325cdff1c3519266e98de88c77374c6f7437186e23702163c2c71b390e7e6c18d9c86b30b1c6cb43239b06365a173c2e706460d641cf8e6685cf0b9c75043238c760c8c3298e2c8c7718e43288e168c7318e43278e008c7318e43268dea8c7318e43258dd48c730dc43248dc286e30d5c1b88dac86af0b1c1ab8d98858f0d241638d84805f003c006826b009e11140174637886e26b22e8c9010cba09b43c686790ca9173e4d9863a8ab32af431c452d967626ba291cb3b1099135e59d868285932cec31b407f859201fa26ac52d09ad0eae2e884d485ef173c17b41658b9e0592162c2c50cb50b2e1628d13059615646944349858a0d241d58d14897712ec29145ed897617b22bfc57f0bd91a767cd8faa8d333e647d546979f363ea234acf991f511a4e7bb8f888d233ddc7c3468f9e720ea2346cf111e4d1a2e7878f268d133c4479246879e1e3c92342cee71df91a067748efa8cff3afc76a467d9d823b5233dcec11dad19de1bb8eaa85c7388417146759c460b8a339cdf71c1919be6e58de08017002c6dc4667801636da32dcd1306910b1632d82c519d5196e6738cfe85bf3ff416f43839ff60b7a1afcffd20010d567fd900085af0b5c6d0432185ae367a005c2d70016368a16cc3211b0d0b5e32d835507060d7c16c82d71aa1196e1908d8a8cb30c846c442df9ffe0b7a23ccff108f1148e7f085228bdb3f7c29145d59fba17b22c2cfdb0bd912ee7db84ba8aff3ed425d45639f6216122aacfaf0aa90ea67a583a887473d241d1427d9e8e09f42b18f5484fb09f47b143779cda0dda1b9ce6b06e50d76734835c8aeb39941ac42e7873e15d42bf8e6305ce39ca2bfc57f1d0115d62ba8e8e85c738cc171434b9c620d2a192ce2f064916067158322873f194c1cf85811c52175471c45818b02391a329ce130ca337f4327cde70c9b3744325cdbf0c9336a41b8cd9506af0b1c6c043499a4e0b2a163c559058e0dc41ab8d491a4a0d22163c2c71ae9156668883ab99ce33ea0fbcc7f03ed0ca663e81f685bf0eac16f832920150b7e16f901287570eac2ac83292011156616f9010897712ec7e585591f8112ee25d8fd48b0b16147e485591f7d161625d8fd28aab15547e385591f79155625d8fd087530ea42b18f58875309f47b343a38746158c7ab43a384fa3d921d0c3a10ac63d4a1d0c27d1ec10dde1bb83a105ce39ea1d0c57f1d110dde2ba8e9686e70dcc1bb82e71cf10dde2bf8e8686e715d474a435d86ba0dcc1738e7686e715fc742435d8aea3a4a1acc35906ba0b9c73a435d8afe3a0a1acc5751d210b8e17183590baa39021acc5811c9d0d2e1d4834b0baa38fa1a5c5811c990c961d183250baa38f2192c5811c950c8e1d083230baa38ea191c5811c910c86190837705b235341ae4321858e35e2165c2cb06e60d641a58d4a85970b1c6bb41f7864a07dc2aa832305960c842c246478e622d92322cf3f1312) (q (ReplayFast.packedGroup 6 0x2a643a0490d95fa0aba339c6731be23792460c8b515050a3e110828e8fa3004400b82fd061610ac1eb474f9a1a339415d469389222df457e8a088d2322b446043a987521a4a1aec3a90d210c96192835c86430c846d942d785ae36d2349c7d10d250dde3e88f8486e70dcc3a783771d5923761b98ea890930dcc75343a39e6e0e8a41ac0d111b914a62948b62854b2d9441a82a516bd128642484a08ef300543bc486f910621ba485c42b086e241a38cc8e30cc21c6245cc8ef107d1f2e0b488b88b432d9c58c85a10f951e2641d86e7068d1c162e587048e171e1c3c4870a92131e1433085fa837b0cf40de457d913a15f2481c8fd0e311b4e48186d28067030401942f590fe0bd203dc66b16ae01ea1cfc639073d241e4c38974823f2d84043811e920b09cc13149018922112c415841e914f22d445982648a0b2d8415b88a689ff141427f8b7a825b04b45bd48ff90fa2c1c49247238e4617fa2a9cb650cd220b42a948f79e6a0e8a47ac78311b506de0db88eb80a21812472c50d0571238606780b907762d7a46fc19309711de6353877891bb034c13148db8e4e0b5246ccb6f1492221431148b982aa239444388b891af172c2b848d5960a180a469c45508ae098a468c2b116c50eee4c383ba919f031c06582628bc31784348468f87b21a3c18888cd89e62dba465c35706e213141048d9080ab01545b148c9930e25d23e9cf1d04fb1f4c798827c918f04c43758b608e0f1c1c5b340d781ae098a462cb5f083e2fd425c468f9e263fac77f83d91e160c447908f8b0d1d230645b836b07322db245fc021003e348c690813b02622d7c3dd8b60917b23cc4c3897091772c04301486f8dae21bc31548b98a56194e43a862a8743194c1d048af96f61454103842e915322cc29744dd915e1372453c053023522962b68bdf0ae5218e5b181b910c5228e3ab89e1150122864c3897a913f07645ca81d6913b2c2c5b2489b911e0994459896e8e771cec67282bb1a1e34343dd80b919ee0d2239dcb5f19f2339439d4899835206b413148978e5e2a6450348958212099a449cb5f19f21cea39fc7d10e7d05ce0b98b6291232bec1f744ad84be09545bd40f9894a03e4256488f91f223f4132488d916623e44b8488b85222ea4144438d96da0e345e984c69113032c30247ad91de1eb2440c2630a32181243cc8ef10ef261c4b848719bf21efc6fd42198536074a10bc21704322dea436c42316f521ae2ec85e704cd21a64c4897490cf1f447c1486581262132431c51d05c121863ca866d16de217e0bc876690bb1994134485b8a360d3a42cc4c9149a2dba42bc119174e046a42ac6471409214e32f887504c921361ee8bd307b5212e4c4897090132d8c404884996da2d8c025851d098e015c23f484795ee272441e4845903a19a430a48418f2a000c133483f8f0e2bec574483d94123024507483992b619b441bc00307da099a418c03f03a114061988500905305dc2524821910e18aa408caf915d11b4e4ec86d2901f2d9c1258b9f048d20360298b60901726344b8480980a61282369c8a90da51fde4b78683116611da3f6c2bd05c11fae4e48b1915d11fa632381d48fcf024c08d42f385e6019408c47e581e6099a3f1c03f0a060d8a111c22316cd01b6080806d02051f8611083d28fbf10d404983d68a371b8c28d47dd83a2028c0e947db931a25ca3ecc10f04cd015602a8b6c8f2f0ad415985fc8efb00dc0d681d08e770aec1a487911a191a3e79a8695074615fc3e884791f061e5c7ca849b1f4a158c2c2465984ee09a2322cafb0f0114963be891c85b314946c98b631afe082416c8d9b1b5d0ca6194873a8bc3191434743a18bc219141d045558652155213ec64504f918e629286588aeb1d3c2ba435d8e9e0d720fbc52503ee18e470d43738e9e0dca33bc74f0ced0c8629283208faf149416c42c783ee149416342d78a4a0b5a173c1f70a4a1d3c173435983ee14941ac47d583ee149431c8e1486e314940fb837086af14940fb8356869314940fb8348857714940fb82ba8cdf002c337457f865215fa25dc329097517b619485ec8ac70ca42b146938bc21a4a348c5e10d210e8e32283a28753191479d83a88fa717847b947d18bc23dd23e7c1790c111f360d981b704c51f2e5b787c982f6092a3e3c291175a0a4a3e2c78716ce0ac43d48bad05211f0e2e98dcd1bad1f065478a9516f91efe3fb87f504d11dfe1f3810504cd0fbe4c3877e87cf0f9c1f78b7a8f7b0e6c01d83688cd719ac5b243c78b3a2d9a1e2c3c5078e090a3ddcd230dd634823dcc09716ce168c124469f939219b450646678d3e199c13247b783721ed61588290851f0acc05c828e8f6707dc2928d9306e10e661cb839916f51ebe1dc830707211eb64c189708f572d8c158817b03f51ea63c38b6704460ac414947a596da3b442ef47a388f2161424d8796899729342658b6e8f3f147429488ad0f3b2a5c545466795ee21d4503400b8a4a199c00582091b21002e190800a8bc33da42328f6a8a4b35143238d46865317845b7852516c507de194804303ed1e5e80182de8a2f145c2764033835a00ca19bc33716dd1e565338a6504d11ce605c8738897b2db418884bc8f2710dc4d283e08f23348c0978d208e4b03144b8461993a22ba2019c0330c0906665af86e5033212e2307cb5f0dca) (ReplayFast.packedGroup 6 0x5e45b340ad96da02b4325828705060cc427d8516815b28045b2864b050e09fc060828304de09e406280bd16da02b41e08577113a0f0c4e887870d6e192c143827f01820a0c13c80c5017a02e45b08b6d015a0f042bb83c30a321e4c5b184930c8e028c0b181670756274448983110a420814103830303be23bc4b7843713520e22181c5210926191c44e831109620cdc52681371412134c43f844506051e4e5b185210f562d9a35bc4c915162a0c5b187590eae114c30c8a310bee2d9a244c50f152e1f7410c844506c621ac059806289072a643a88a828383143c0e940ad862209cc244864701021adc5b1852103f60b84051802b10621d640ae81c116ca1e4c19b84b1015a293457c8453129e25c44c484829063020435b8b63150200fc3c98337146202b445c8b64891312245b140ad815a15ac4c488f312e11e4e2ce8b668d6f271c4878b628d070f94133464b818202f435344c98a1e2a64418430f93e233941ac82090989037603e8a268157192c19240a796ce17dc5b140a1807e0f3204ec50f150500a6141827900522d8c05580e101ba02e45b080c5018202f413f828704de165435380ad013a02b4353859500522d8c0bb89b50c8e2db44ae83110a420cdc25880a709062bec5b2409d8a320f042bb889d0b2a0f041878793000223bc1618683116e2db417486b70a4221fc1758a231292099c050809d143e211a241c9dd0b660ee413384b7020e13241b0850f141902b6353859516c615cc1e18177136a191c44e8595015a2db41888521066e12c42418a4d138e2834504850f10fe0d8c514cbd906c1289e21b89a507b1288e032807304911eb613383b905d60da204ec5950fba143c04e43cd82ba08ce28481d0821f2a5c4e88a82814b029436540ad915a1eb2055c0c1017a1a9c51180ab00ea09fc13c828316ce02b41e6823316c600a402084b10a422db2056cb67048605ec5b14041821e02b413340298052010425f4a2580ea011444a4a2384fe09e45b184a8944310cc19347ad93061eb44b888f30ad512a65b3817b0d9502ae2ce8b66813b274405588ef013a0764323809b0a722d942548a1f107d0276054809d0d9502ae05580a703b105be0b78a0582b21822501c50906c128062ce8b6689a313445b3466f93e2371c33745d39be6174a1fbc41f17ee0fda3d0c25d16cd117e3d085f30c2a065c22f49fd834e2d8a3a9c6110ea527e62ff845f0c5d27de0ae86a893e336ec1118dbc8f8737946f887c293df0e9c4f6c599137326e42b541338266046a4f5c8671f2927a6021836293cf292450749e58566233c39849e3808618524edca4910790f7e1ef8ba507c127666fc82591bf5275e15980cf0e6106be15981af053602e42e48294939b2db421a80531399274e132888f0c55273e2cc85e4939b2db428e8331070d0d266728349112527166ec8ded0ebd270e4c189c1859a25c24b4c09312d126fe4248eba937b26543348918915722ac4588264937702441eb49b997ce15c24dbc7830f0a09921a4c34905761eec68748538a4a214c283482996de1a9c1888828936b1a9c24442d58eae0b524d9c48b1846176a20dc4b9083e231402182a503a1105e20b841a8cb30fb44aa86588ad30c947018e18851715a42af828a935f02a4133414192c61ccc2cc8140935b0254121495985660a6c21e4925930e19a4492415782f2055a192c959064915d64ac8574869725641a5467592b219d2171c95905c50b9e4ac82e68e471cb428d43db8b3a022c1ed46598cb2099a180c3010c1911365b286690e450a261588288819b0334026860481432dbc188844d01421292165c5c9059526a621b87930e7e22524d0c05d00be090a4cdc17b0961265e02e806107ad1cfe1f0806b07ad1a067518ebd132619ec77286811dee1a1c78585e11e421a5447b873f0651264e75e87a48e932d84029874893232074409498b93aa236a4c0c59916cd25fe5b080530245216657c8b648997216426582668f7f262420e88ef12e11ede3df8b6485971edc5d482ca8ee736943b98da690831d2c5b2475f9c0a373432446298996210230ecb6f0c3a30cc31443a192b23e2c5b7863b1c0638641928ea31d6e3b347718ef31e0e3c7413e83771f2a1a74324864d0aea1604327865107423e047c88fa70ac612ec23c875f093617542aa84f31f41209657b87ea902f205c4128b7c90832164420409f96ce0acc124809f048524a649485fa92f30a944bbc2b50521217642e840492870a942ff4915928624524b4c2b30485259e4b18ae8887f05f421f49638f161e34132495f96da1484029838692bb22b43d6444188822dba26cc52909b22a22220c5210881256671382a51c490b5e16b8d931b35255e76d88f31db114a62948b6c92a71cbc43e8951940a30cc50346f18de21bdc134430386061832220cb6f0b2e11024a7ca09183e28324a6c20704062dea4a4c9d108ee2ba24a3c65f0bf524fe5458c1115011c8e5b28afb105a1e2c391493d8b16234c30444b59afe0e7c6d78db104123644191428d818a0a6c25a828c9267262448f4877859a21da498c8f310ed24b6229896e92433c7478f85dd1dfe194248ec2dd0085245e16d82e0922b21ec292441b88362dea22ecb5f0cca1b8c25c445b88b6117441a491391f626944b7491185162eac148490f96de165423283368e83)))) (q (q (ReplayFast.packedGroup 6 0x29ce7948fad16da3abc2ef8ebb0cfa3b4430f868514e61adc3bb83251c322a9c3af405b80b604020dec203037928b61bb8f94881f10ac1978a2c87fb103c1fe8a0506c6010c30a431f80aa0c7a52fc987160e19a440e842b065e28b422f4385938e27ec544404f8566166452f8315009e0e141e087de8b033a6c5b68eaf0bbe160256fc03f116e16dc5b6837d157a220456ec3c10b0d2b6e01f858f01da0dba0c6c18d0c2925264a48614946f16e40a789fd116e16dc5b6837506f20e5c1ca8abd16c60f0451b495981722562302c45716c21154467850913fa2db4485860511a6023c3a48b62866f2d7c33486e710560cda56cc2a50f8d2a9e6bf8b631b2608245534ad5853608ca569c5190b1d28f651e83d8956f3adc55b468387be1cfc3414ad18a562a2a566c983115a25c21f4cf131e2a0fa41f88b7a846700fc1194acb9c3a0d2a265cf9d09963e7a564c98906dd2b1e1f98658958b0de448585b716bd281601f8a04958714bc2958a88912b1cfc02bc05711292b066d7862886df0dbc1b14abf950a30d45404abd8182181255dc50f13a22a223bcc4450ef12ae627887d293770ebc4dd477987821de41314ab79d9a1ada55ac03f04312abe07b812495570af418a436f86de0d8217dc2fb0cd9212e502884b06c52a9e19184c4954b01a403e884c946f1a9451b894c8c0b0ccc302486d873221b2551c43706f225d44c4836a95430394236486d90da0daa10bcf131e2a20dc1f883e9042d2a461ca832a950f05d42f240ab8156134253fc50f0a7129f62628dd894f7022c38349fb93fe27ec48d4a79898a192253bcf131e2a1dac32c4a739f162dbc7bc84f314b929ae2ea849a94cf1f04544495b9d4a3ada32cc95b0cb108c676686b71de508be117823107ad29963e8883494c712345744a25871e28941ec4a6196da0c141ca838e94bf16644678093075a161c06d83d6949f219c7ec8a4e94bb3bfc77c8a528a6b0f841ee83050a69296e70c832494b3099c1dc832a8fb30f8439f87d894af0c2c1eb4a55807a0e6c1b34a539e161a3432d85e111ee1a54528c867149f3e5409fcfa50ac605ba089c37507c204fc0894a4184c6161e185860c8227044c5bd413f8b0e04fc1f04a3f938e1e7251ec0970a8928ee1ff836294731ddc35b436b86d62e541b44a378b0e1cfa064c0c9011e046239ec69510ce1cf419446c793a21b1a490c72f14190a8677a8f071dd624820dec2a103a502de02680b703791c7e38f873505a928d611289f694672c1c36d42c98592189a516c3a7083a031420a4a2b8126215a513c983115a25ea511c2650c9f19e448442e785ce193c2ef45818b02193a502c41d06c5280642b8b6093e322b4546454d96ca2c1c2a647a19bf21e846fd49e9914e21e24f3c96916cd278e30b86e50c6126ae3d083b887a70e9c1e94931874e24c24abcb630a3a2db24a7c273114d08de583887b046e24924a4c197083d24be5b2866905a1248e33482cf960e0b3a3bbceaf16da3a6c2ef8776922b261c30a45178cd2145a489c5e10d29232e0be86470c11224e3d08266846f08dc50748378ed6099c1f6cf1307da3c52412c8e7104918064d5860089e33c4c78a876b106e13c2423c16d14090a461528290906306040c2872d0d3d1f5643d89e68f8b245442e47b390ea246a2fccc030bf11eae45389a512f5105e20b89e88f47146c20f43378c62010c1fb8337083d1e564b1861308ea2d8c15287c48e8716243a14297852e0a9c14843ef90ea0fba302c0370c0a0df41b3412d8b0a126a088c36306ce0444096479391c62694483468199ca224a268c95709a21a021d0c4d112ae0e823b3c9f119ca232a38dc9f119ca1eca194c4d10651193e4ab864e83ef33944f881f68d0b255c34244a392ae128a163cce5058d0b9e67289f105cd0d6667283588d9b33944f887d486e333944f8837086af33941ab42bb99ca0aea262c9f10989002e4f8800b1b92378223cc4d108f1126e268849a8d6f255c771464b93e2371a314c9f11b89187e4ab8ee48b77010c3b681d08a4b14bc54644898a4a12241b54525932a187c30a4517932a1c6a1a9c81d0be60d4c31844ef8a361aba25ecb650cd22c1c48a89f8894b065c249c23513f112264cc89e288bf08d422f43c3930e25c2017c037005d0eae043811a86a7010c19bc99906c5033601b80cc85d305b4304416f89a217b43d14167843a1b32056c4cb04ea1e52014c28304fe192c01480ad0f9e2d9a056c03f050609bc01484c9050e09e413f80c116da192c056816711de22cc45a847713a22bdc5748a01116e0c4428c83c10ef20ba443f8a07141e05bc3978b6482df287c44f81d106a62d8c19b81df097903fe01f80fe80530a0c137828704f209fc06280b9017a03040148b6d0c9602b40b388ef116622d423b89d115ee2ba450088b706222d8432383c30c8e22b445b82730102229c0b785bb02ba0eac0408a1f0ece16cc31443ab87560ee42d943c38a320f043bc82e910fe0bac503850f153200fc3ee8219078624bc2498a991312261c24480fe892725d421b873f04ce00ac27743c390fe13e449185250cd6262407f4167916e0c441e188a50b2a227445681670c12191c249816f0b660ee4252852116c5129625884a5149a271c1d543038c8e0c0a1d5c5391412143c43f85b68607282461a885482cf) (q (ReplayFast.packedGroup 6 0x3b428380770b1e1cc438889fd1132054455d830b05420442155c363157627f4468888a85430fc41ef41999d3638446bf87d705ae192c6e68ddb19ee0d2425a86290f8638741a58849009e37945b28eff0a522db475785df1d763b4430f84a51d3635fc3eb82d70cde192c6ed867305c619dc7578b6d0bbe19fc3428cf7069212d43148dd71bda2d7c4c38f2916de13cc7bc89dd15f63e2c7d68b611a1a241c4b887bb0ece269c4cf88b5116619243af89631c3218641928b0d0eee1adc77c8f0b0d1a196c2f088f70d2a219c7ca8fa50ac612ec23c835f05be126c2ea85551f423e447bf827d054216042ba864d1bf237ec3f887c1151227f457d8619162a2c3441889dd0faa2d7c4c38669120e146c4cf841f054a20ac4198b7d092214e43238727113e27a42f5853d03320aaa252cb6716be261c5b286690b322bec294822109ae0ebc1d6855f113227944888273054a21e4453841f0c2a1e3425244d796ce2dbc04987df10ca25a4159809f05ca05f41248507090e2a9441c4199833209a21fec19f14690e8e36c853886bb0794121404f86ba0e8c20e803f074e013c5b3859916ca14a45b6842b065e0dbc1b5850f06ea0f5c04b890916de271c54588a915110e8e027835d07462db45af8b6f0a52271c55f8a890a1e2d945838669103a261c45a88b307fa26dc1698a5f0bfd046615e811887470d7402783a316cd0f3610a863e87472dbc1d38b6d0b322d945af8669103a261c2f98615032e010c1d1850907fa27bc11043a3865e10ac5b286690a52271c58383a316ca2c1c3ac8669103a22cc53789b7046e27e21d1ca8b0a1e0dbc52a836712660dd439f865907bd0e1611085cb13710d765b7804f027d097604981bf857a215a09fcb6d037e2d9c2cc813f007e14a44e38abf151222dc2878367158a0dd41be803304ba06845b1425d8a1e0a6c5b38221007e166426487dd07721cfc04583c107b2020403e8246837f2d9c2cc813f0536088401f88070ffe2d9c5b182b113fa2d9429489c7160e06fc454823b951625c42878ac8837f2d94330863d0bfe025c323824303c2227a09fcb6716ca2d7c40e86690786261c20f861516da22dc45a88b312ea010c0cb890b063226dc31384d70a5a06fc284836706ea0df409f8813116e2db44fe88a916c618f415880970d6a17bc5128504837f22d45b288b3136e19a440e89c7160e0b4c2ff89f9037e1c9c11b88a714de18f440986c90c1504fe11d82450d7a18da027c04f0b9604fc2078b6c827f3a6c7088d7f0fae0b5c3258dcd1bb62d9c02782210b96275c3a784b50c521f0c70e834b10922dbc4f784f31ef234345b0866f0ce60b8c33b8fd91bca3e2c5b28eff1f5a2d7c67b87bb0ece27143248e19064a3a8c4c98ebd0c3e19ec342813e809f013c12e8b6716da0a3601f850906de26244b8829b007e14242cc88b70b6e2b141ba837d137600cc4698329079a2b7a027cb6516de013c12e828d16bd0ca60d481ad15ba2262146c9870cd214a41c2425d809e38445b38fd91bca3e2c5b78f79138e13cc12e8b6f09e63de47088fd91f163a6c6bf87d705ae192c6e68ddb19ee0d2425a86290f8638741a588491bca375c6f68f290cde19cc17186771f5a2db475785df1d7619fc768861f0d0a297435b8777064a3864553875e84bb00fc2948a890a1e3ca474d8d7f0fae0b5c337864b1b9a376c33982e30cee37c47d68abf116e2db475785b7158a0d8c2ef837d15c219fc7038eeb1c3a128c1a588491d763b4430f8a5d0d6e1ddc1928e191c0637b46eb8629096a1d3c340873b01260acc557404f9d3635fc3eb82d70cde192c6e68ddb0ce63844171867716ce08842cc8fd91bca3e2c5b78b651dfe3eb44fe804f074e172c14689b913ae2d7c67b8f7916c234343a784f30f7612d43b38629138a19243e18e1f1c320d2c19288491d46264c75e861f0cf61a1409f42198e5a14e209fc7770d6e3be4785868d0cb60d7434a83291f4a3e5443383a3054216042ba864d1bf237ec3a5825909e2195478e404f93fa2d9c5398509009e00fc14d8219079a2db401f850913fa08842cc8abd06de0f044c489b9146e25c2027ce9b1c2235fc3eb82d70c9637346ed8cf7069212d431487c31c3a0d2c4248b5f130e2d945398f2913fa19bc33982e30cee2d9c6f28fad12ea25c45b68eaf086e22dc2ef8ebb0cfa3b4430f8685027e2d84302804f146a2d8a09fcb6d0a12295467b8349096a18a45af86691c223f647c58b6f1dfe35fc3dd813f008612e422e86c10dca34342598767138a192470c83250eee1adc77c8f0b0d1a196c47b83a90d2a15fc23c835f05be126c2c285631f4a3e541bb827d054209742c0413f96be1eec5b68cf7069212d43148dd71bda14247088fd91f162dbc77f8d7f06ce0dd41be8ae11c06386419287770d6e3be4785868d0cb623dc1d4813f0a12166436087df1112106c0ae83c0827f34343b38649027d09762ba864d1bf237ec438825d04b2175a09fc64d0aea1604150827d06ee3e5434e84f3027d2b866fc8dfb04ba09641dc4a7393fa38447ec8b6715c225643a78e9b1afe1f5c16b864b1b9a376c25a86290f8638741a588491bca375c6f6866f0ce60b8c33b8a7295c33a6c6bf87d705ae19bc3258dcd1bb619cc70882e30cee3f646f28cf7069212d431487c31bae38746f6834b1092) (ReplayFast.packedGroup 6 0x2d840a785b9134a2db44ba82c30a2a262445b815106de14245b288b511662dbc24d8fd912c6209224dc5df1d5e3a6c6bf87d705ae19bc325874f096a18a46ee867305c619dc33f8b6f09e63de47c585dd1f5a37346eb85d31c3a0d2c4248ebb1da2187c3428de51bda380c70c83250eee1adc77c86890bc21a542bf847906be0b7c24d85850ac63e947ca886711ee3c847868eeb1de512965b789c716ca001c5af8b6d16c62e6c3c98b67027e001c5af89870f262d8447089a3133a2d8c3348b6704422dbc29483f3136605f44e7447196c2146c2fc851e88bf3e2c5b78f7909e61cf222ec4c50c75108e15982210e61106e6e686cc881f3e2c5b784f313ea1a547bc8a5087e72d7c1f98a95106623521f9c90116bd0fc645689a512f50cde2e5833687bf261c3d543a18a1e271c26c437d96221f0219bc22113ad0ca6196858685b324ec49b861c854f221443d8620850309ec140824283af0a9c55f41d583ae2e3c0ea42d1812e17f2156c2d90c510aae25a8628854f2a5c3ab875911562b42150c5cb081d0a4e14d81a9014101fe03f8582852322541f0428f87720daa146c8ad13a21e72003c00716d90a2e25d855508f217541af849b05bd001e003852116c5097e3238a0c84bb057c43b402f819600ba12cc2b70529067e0cf89f684ab348c69086f90df61232128c7570a5e22ac3ad41f1928e09920f5cb6515f607ac2ed81f1041a14ea003c007115a14a451f8b6e845f0e9c4dc419d854a18ba09fcaab16c104ae583804e82270014378404f828a07643238a06800f2d945b3804f000e1664095813f16da10741d3803f0a5210ac197836f0fc60dac28785090a1a2aec1ba839506fa27f43ab875907ae1cfc5b1809707721a9429389090bde05c433382ad045e191c089819c827f2dbc003813e838f09745b0419994562d820a8c25504be21b2095c04f000e2d9457d878716be19a440e862f0bfe2d7c334881d130e117a07ec03d140500ce12c8892800f2d9c07e80070a122db41978a050b9608844eb8b5f16c216645b28669009e2bec019873105622d8a019c509065e28145af8987074e295421583ff06de0dac0218375123e12e41f0873f006503f65b3804f000e2db4146815116ce088474d8d7f0fae0b5c337864b1b9a376c3398e1105c619dc7578b6d0bbe19fc0278b6f13ba001c1468cf7069212d431487c31c3a0d2c4248ebb1da2187c3428de51bae37b45af898716ca19a407e8f290a122bec77f85291f5a241c4b889a7133e22dc45a88b314aa129419b8963025618643af8b0d1c321f041928a890eee27f435b8ef91e161a3432d88f7075206645b289630d6a13f45b189e905620a4449741998972106c021816106ce20dc5708eeb074105462528b6081fb013c2ae855f16ce013c5af89870b3205442c3822112162d9433480070a122dbc4ee8afb0a5212945b0890712e2269c4cf8337116a22cc4b18619161a1f0454489fd01fa010c25c845d09821b9427e8b6313d20ac401b86150cda27dc0e382a504c6122c21e82e5132d05061f9891e81fb2d944b189870b320544485866906ce03f41ba82a502820b444f44151916e25c2095ccf716be35fc5b08d0d0f761d9a088c72d0a6d00ce3728658800f2db40038b6f009e2d9c5b285cb081e2d7c334822113ae2d841d3832f0856166457d8529130e00cc11085cb07fe1cc41588b6280670dac1ba83d70e7e0f7c04b83b904ee00cc5af898713ba143c55d8a8b0faa27f44b5851b083e1e5c56c403386de010c25c851b10f62554492400796da066401f804f16de27742948007116e2a2c2878ac912e1001e5b68199053600fc5b3804f0b3214a4003828f12b215742af89fd0255001e5b382210332013c2cc8d0d0e9e12d4314803319f2044474d8d7f0fae0b5c337864b1b9a376c3398e1105c619dc7578b6d0bbe19fc3e18e1d0696212475d8ed10c3e1a146f28dd71bda2d9c1108199053600fc02785991e522d9477f85290aba157c2c380fd157627f40a8852916de143c23884f31ef23e2c7758ef71e161a3448989890abe2db42ae85870b72053c110829b0a522aec00389fd0a0e1984453827316c61464158843c82a30dac1ba837d06f21cfc4dd83b9108e2202088ce9b1afe1f5c16b866f0c9637346ed86731c220b8c33b8eaf16da177c33f84b50c521f0c70e834b10923aec768861f0d0a37946eb8ded03320a6c01f804f1e523de45b38eff1f5a3bac77b8f0b0d1a17840888529157627f444582b116c504461b38ae11c06386419287770d6e196c47b81510ed622fc088415196da0ee43ee81a116c504ae55d80fc82231d9c1d040fd86ce2b141ba873f13760ee419487dc800f3bac2118b6d05362dbc2798f791c222bec7c585291f5a143c0958abb106212b44fe8e031c320c943bb86b71de6196c78388f710ce3e547d28563097611e41af82df093617542aa8fa11f223dfc13e8f1d1e2613c41f8886d054e0944108829301c2001a019cb6704422db414d8b650cd2261c4858971116a22cc4b1811116da242c5b28b670aba157c2c3803316ce088414d80fd01da01dc44c843d05622d8a019c36b06ea0df44dd8141006624144f4411182220ebc1d6850711320a2c445829715b62b4c076815102561434139836b10da229c1ba83f11479044601f8529055600fc294842501fa))) (q (ReplayFast.packedGroup 6 0x17921f8c98d11f60fc2388c205009607e210ec835043a0a2234ec985117507b60f683308b532d9c0bd85a88a9b022c1a9caa50491096626380ef070d07b62e481ed089e1c720f6c767153211645b784650d3a2d845b28b070e5e281c43a82590f061e144db8b6704d60af4289808d16ca2c1c388869d16c2014c0f681a509f6229c39e8a01023612845af88c706a509665b2846717d61a745b0881b0a9a19a45af80b704b11d9e36685c88d3b1d9c54c8b6516ce1acc22c8b6f0e5e11a42338beb08ca14e434e85190d411d9e2e486cc8ebf21ec4ed475b80a2098a324c3a50c911d3e04886d88e3f0e5438f47219532271c390474b91de0ec205fc42b074e02fa39ec43708620b0a39ac17104cd1cae4a681fa8e431cac52585388e3f0c141c846f99a461be469044818cda28343ea84808e232aa44a9459b8b3628820d5c34703560bea37fc59d0622266a282c8231025082e1058266882b012c26341ed83da0cc20b5c15b02d614120f6c5c916ca21fc20a8465089e2c1c3978a99140d07a65b3822703d207b41ea44158a3a2d9443f84150dfe1c445e844158bee2d9a05fc0bf083a1052388c4ed03711bfe54c8b070e5e2542378c9a50be10f2e1e58a228ccb0824560419996c2014c15e819888971bfc225866511891b76453897a85f7291452382fa8b23164451046d996ce165c0bd82428daf2d9c2cb87c88d9b13ec2d3452396de165429140fb81d603ec1c4419996c210d40cc46b780960e6c1c6469d96be208c36e841b0cd91a165b080530b3204fc04987d10be91a0621584148a4b2a5c4e38524893f3e2c24f8f8c8cef2c1c3938669103a1e9a33ac2c9063d19be3ff8a808cb7006c32d4667985226f232dc019003a00e232cced1098119564ab814e8c9b080444f464b828a1fa44a1418d985606341664649867e161a31dc22b018e1cc21afcb6d1d5e177c55b42df86be0b7a314c81d102509662c5825883df07bc5b241f79bca07da313c34b06e5096605c82588c43206420f461f96222432306c8dd1d7507be334881d03dd182e13286d70c0b1c9c50345f9913a2bdc452458392ae160a1c1cb670b320894543435586aa0e0a2f5c5991375177669186f11a4117565af89950c2607aa24fc49f092e15aa2ddcb650f06207449142598536068412c45b185760c8a2d1ced1097116061d3858087670ecc20c458f83421ed22c2c2bb0692343c3c98cf88287348c0a18d208b072db40a7852116c516062ca856a8aeb12f4529453d9e1a3c82145cfa1051514ee4d2897482ff06140bf885c8a5b233c28c8b610f262d7a291c013001e20a2282c017002624f226cc229002626d212ec15304b9135e4f087830e3d05560aa816910dd0dce33a837285c70b8c1b944c58cea19da23cc2e30ced0d7e23c835e86ab11e41aa44c18c3e1a1225ec61f1df112e630f8ef686430c8432542d785ae192a1a5ce1f069512d66d88628894b168c5b34491934a26a2064c0c916c111b62328aa08837278c5af440f939e2d9a0d7c221035d0ff628785ba87ef2db421b89a5101a131a1e6c46508d90de622b83fc86df0fdc5af433b93662dba18ec50f09b10c6e3c48b6082c7191c0b1425f80aa0c720d6c0550635010603e8040805f06b4017415782ae097c3e7413b883615d2089cd231a42044c09d40ab9092192405542ff96de292c39a89b2829f053c5b78529115a28fa167c2ff0c19053e5b789c7029d08661d58266837f0ed4066c33b0199068e1678b64832f3c8447b840e829f2d940cb803f16da068c20e836f065e0dac1bc850f16c62e6c0a780070a522a2c54488a916ce193c31e8b61012e06fa0d1cb6d032e00fc10c81a316c908ee3e5852e843314a411d41a396da00fc5b18b9b116e2a8c5b381a316c20af40cc41a3829e2dbc003864f134a22a44ba89890431065e0cb8b64819b068c06641978a52053c0cb8a8b16de001c3e5850f16da0f341978b5f16c62e6c334881d06a62d9c2448379150227f4297864f056217bc1d583b8891312245af4197832e2d92200c827103212420cbc19707990fce2c4894c87572d8446383aa832f2d7c0a7881d0cd2001c4b288b3116a107c30a89b7032e12f21e6cb5f029e001c1e1879307762d944d1899d116a2d7c4c38b6f0a5219a40f585f30086065c18c86270a460fcc45a88b3136e20744d184010c7a22a41e68812880324d420043b5876a1292256c24300d2092a252c3b311a60ff2244c48906cd11de6f289c4880324e431242a7880219b41538268864b11dc41241f783ee0c92235c221056616c20f5c84516bd053e0038b63029e07ac5b387050e7211ac5b0449b952e21f4503446b930626944ba41eb800e2d8c0a78b670a5207ac19b8acc83d708841588b5f132a06845b78b610f26172c3e3846b16ca0a9406880d30c1e1c3451988d3146a20d41d9849b03d627744f741eb80022d7c5b286690f2608844ca81a116de129458c879503d512962cc8384893719a44ca872082a31564427414f829e2d8c0a8870516cd05465b789c702a108de2088a3a82a3053c2e58b6303422dbc5b382b104420cdc23587c716c22d941528150843314a454083a1116e0d8a0a8cb5f0cd2261c20883ff083e1b7c23a86e500860d8c2878509046e146c3368218829f129401f8b6316ce0ac479481a11c22001c11087391116) (q (ReplayFast.packedGroup 6 0x10841bc8b6282b709fc0ad80d316ce2d8c0cf883516c60ed43208334859f0bb41674375832618c20adcb6702b62d7c143898704fe1d2c4838971116a22cc1ba8b5f04fe0a1c3a58907130e1af42f98b6486eb2d9440e8767136e204c35a863d11510cf6185851085d31e14453415d9076204a0adc509050e09fc0ae833d050609fc060827907822f7c1748b6d02b602045b3824316c60f441e7808b10dd0cf62b68577094a2d94477828704fe20fc4ee833d16dd0ba65b386a916c505760628b6501722d845b680c1017a05744d284d90586229c139842082bb0a1c14180c516ce05744798acd0a7e15ec2bc8b6d04fe030413c83c105d20dd42db848f0d522d8a1bacb670772022c124825300fa0e642cd843306ea0f620aecb65113a0314143828316da09fc06080bd04f2057440d8b67111225742a1878716c6108417486a902ea191c247824b0a9626ac2db48898fc22d9a0aecb6d15aa05742478a4085d3056c17442dd916a0b72442cd9316c62d7c67b87bb061d2206294838c8e9f1d3c5b346f5915a043a14fc29f0529110e5b38175081d109e0be817504c609b437a8265084e110a422c08b109920863d08820816f0aec1a48d0d016e33da2c3c4dd12e51086469826307820bbc2c3433d8b2a10820d8c1b1067a0212410c87116ce000c4ec82669013271c44b47af90122db2348c8ad0f2900d606080350d2107f65b181fb173607f23cac7510f6916963d585a50f2a22d43da47ab93be22cc54547958b4a133c54447918b26170411085728caf2b347578e9b137d169e5b28afb0cd218ba1a0c88f0cad076e1a085a682c308040b081da8e872db421a831112bd1c7e7c58a191f191c764fe85290ce11c463d782668e07019438346ff99f203b467b407596c2166404982bd01e6046c03a82668dc316ec166416d96be261c40e866902da17ca366c2bd00a607fa35bc5990a6907560b0820103a9061e0c381850f2217745b043218642369416b87d71afe2f0c6d3431980860c6233bc7830ced18864548620849f093c5b140bf865e02fa1efc8e307bd0dc61b8871c8d2300443ca467986e2211200bc0170f5512ae2558b5e8ce31c445b144e389c62d8a32bc9cb1041194e29086fe8c9f1c7c5b6416b801e05aa324c3310d9914b635b8b6c82ff061c0bf422b906a14b2112c463044a1f3a03cc3af045602f403c44d991d2193a14bc00f09b1082e11082968033007400c820a8c431d642978757059a194a307c2b5048517ee5b6832e8bb71b8430786da8b5f267c12344af934e2acc00444ab8dce1882249cab10e050e6e57c8b64848f16bc531420f872200b41c341cb807a0e6a0d4c657041d05b64a4849282832d7c0a0866916c905065b6896512da05044538273106a2224324414196da22b40678b6101a210344b2896d08260ffc45b816d012e19e45b382210b3215dc3e8889d106a22640a0836b10fe246a0b6cb6d16be103420983ff02da072c284896d0bf6224411188b3116a25940d48b670e862d944b18671137215b414b85930f0215ec34841cb906a0bbc324416d882610344b685fb044622cc45a816d16ce12bc20c416d96be033c5b0841312ca25ac4b685fb01a210345b688931132225437186e5106a22441118b6f138e19b40b68a69141a2d8c32386a916cd05b65af80cf16c2104c4b2896b12da17ec068840d115a2db44408893113222543728b6f0dc619b44e388351122088c0b6850f0bb605f4304830316ca21fc338823716ce072c2c78b6282db2dbc4e388911102088c5b08b5f02da12ac5b1416d910a2a245248a4b100e146c20f89790bf905064268b67048e05b40a083b8848f18241238159154a0ee244ac223083e17f415287fd12ed224e44486489123088c44e8acf0ad9222643f891b160e2d92442ca0d1196176a04cc0991359220611184a515ae15aa1cdc39b0ddd21ce1c382e101b6025441a444b88962d7a437c3b910c921b60fd802b135d21965b6838f17360e42257c96316c9120654c848089572db445b86cc86030bac180437d86fa18920d6cb6f095e2eec25541518c7e05440d64735809610ba127c1f903f6012c39a406b80fa01ac127402b83f600ac17047b58f6a2a123e3cbbd03e91d165b6852100a61f1c4af458b8b16233c3a2485f96c210d408d485d874e0e123aec7510eb9215e00b8011078216641eb451196da10dc2888b9b071d213e21b842d12e5211e5b7859710bd03f61cd80fc904321cc410460f96be263430748458e3a296a419cf1f04f920ae0b881fb01521b2a408c787102112262db8488905323bc483480d872a0c1428882c28fd3099c5528a7a89c7080427147e391de2242271c17103f50106020870686132dbc10082050d4a0c2427147db95f223ec3f547cd96c6069428e87108f9716643ef47c996da14a416d83870f8f2f641c4445188a21ed661c8a828f5711142c34615854a0a6c30a40ff930e262407f407580ea01941ee479d914e2702272c29b09c91e5e13184450f2b1f34475472b96c6068439547898c722d8c6c98d9b0cc91dde45687da81ff2d7c14d80fe8ecf2d7c3348987083d138e3ec84e28e3b0d2431c8d9b158211da0b7c56302dd19c63c285fa81f32d8c0fd80f90d4904667c58a1f1f1902365b0808d0231083e33885fa841736946d38b63041e082a2f2cb6702e2) (ReplayFast.packedGroup 6 0x92c3db817883df106403084450f26261c1158b61077a0c344af8b6282f32d943c3854a824309cc5b2812115f21e1c2ce854b0fea092a090cb650832165c4798573113a0f0c17481ee81f315e45b68277030a06040aa80a1050e0a0c13f827901a60edc197812113a22db42bc8155050609fc13c8b6516c6165c290817b11f603e2090c4190766165c1fc8179044a2184090889d060621fc1b584ad077103e65b1878715f220443f585a10db201a407c43b78af20554143827f076e033c1f88b60876f10641db85428af32dbc4e38579163223ec4088b648b5f2a3c2f445798af22d843c98155050e09fc1e9457996de033c4c388e311c2223412688b516ca135c5838669136e229c49488528a87145c5b244dd8a3a2d8a1a0c26509ba0d0204ec46509b6027220acb6d0772148420a871088f70254170437596c21b940c088030ffa0dd4238446d812a109a20bc5290055101e2938326880314bc1fb437d8f8217a20d4c50f007e0d8a0aac15516c9059640c840102c905560aa8b6282c7015429482e082ab058c0d481550f0a1e0c40388a706fa05543c1878502c6269444d80c507be2d7a1becb61019e226c21b847a854f283c6058a0a82cb2dbc1be8a8882c706a40aa87850f06201c232854302aa06a4403846502c62a644604163835209e413f815504d6067c5b78b67050614a42718b6d0f0a1e0c403880308ca0284137816304f209fc135819f00aa06441534163914e23041fb82dd0a1e010c1fe81d30106081c10182a700a6077c5b089a50bc6025c12185930b12058c0b2846f079a11b405a8417080e0d8a2a1c8a71501101e4c4824c854f14a41418279054e10442038872854f06a45b78155100e1ed4294828304f20b8404a824d054e039411542a793122a5c287898716be146401f82a688af3a8c22b424d92e630bc4b841a988d2119c1154155835205545af80b90e322d82032cb6303fa1a940328073049906a60aa8b5f018a030405e85130d4e2dbc14180b903520fdc01f8b61134a09bc2a1850f0992020c2138519016a0d8c47188688a8702840aa8b5f018a030405e85130d4e2dbc23280b903522a0c54488a711b61c9c50b853887ef22b454b87b4854f02d41b141a996c226943ab87590e32226a0aac81d08ca09fc15383f702aa10dc4d28b610172032c063851308f606a40be8542835325846178b6f1316229c32e87330352252449c89350af105560aa83ba8af319b4311454396c6103a1fbc27f04f22d8c5b3819f0ef62db2153c15507762d9c3ac8757111e2db45b189a516c2014c21b8751054e150c141827904de17bc1d583b907ee144406d88cf0106227c35280eb0b050a9e40e82a716c202e43b3439d9b9a07da153c79302ab055406880d30d4d055632080cf16c21ba437386e50dc60344069881d08ca09fc13c8b6f0cda144c2bb85af02aa25b43da87c115fa2c442bc851b11b2252c0be8601055d055640e80cf16c2034406985130aee16bc15386e90dce23e445987b502aa1f042bc851a854f2db431486b916c61b9437182ed134a101c2a185d704e6135c41a80db10ca0e7415345d784ca175c36e4641903a03143b346018ff21b2a2ebc69b05b916be0678b6105da1d5c1ef457b91ca1caa2bccafd0e5a1fcc2a545779642210c55986008adb2c1c3ea87230a71150e072827f0a862d844678b630885153e29489168a8710443c9445786be3bca0cfc6a700ba1b62050c0a1033e115422b88350a32233c5af879316c1067e0cf828704fe150c030854f0f0e2d922a7c9b90b322d9a2a1c0a1033e115422b88350a322d7c2a188d304d60a1c13f854f116626dc5b2454f97ce24c42b8859916cd150e3cc879b13d1141604c883489d72db4197886e833f067c06980a101a2234a247c86d0d95067e0cf8b61014209e45b380930b32026446780e701b61f7c5b6447b818e0a0c13c84eb0a520b6c1708095119e109c06d8386833f02840cf845717ce0a1c13f848f0a1202840cf845508ae14645af8987050e09fc137847b0ea214145b38599137223cc48386bd0be62d9223dc47b0ef9123e1e085710b322d9a213c0e5004e098a0cfc0a102b6030405e88d282b72d944778afb02d904ce21383d4814f27642eb8870814309bc13f8283050e056c45b80a116c202e40678b6516be20744c3887904ba19a44b881eb11e623b4021856d113a1c2c0cf40a182b602845b680a702662d94198832f13ba22dc3a8854f0c8612bc3c386d110760b0c47785ae826702840ad8b6d116e0cbc099829310f22d7a099c0a102b62db445b832f065a146443c8b5e814f056c45b80a116da0cbc5b7802910f22d7a050cb6d050609bc053827f050e056c099854316be02f422280a106621d4445b857709da2dbc3da8b670a1e2294479897113122f6401f8361091e1aa45b145778fc22d9a2a1c8b7117a1f845b341338822056a053c15b0822029c5b6404796c2011c09940a782b622dc053898312e223b4478852e814f056c19880a702b622dc54b87b48a7f2a7c34844f588a6202a053cb6d014d13b6143827f005216545af88bd0ad502ae1a580aa814b05c405240a389ea1474276409b8146026c0fe443380861da40e843d996c6081439a43358d6a1ccc45442ed8cba240a0adc15b16cd067e2ff86470ea614240e8415b82b62d8406380cb16da))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4402875708ad0b5654689f308b601540ef851f069e074c4018097123a0b54532892c88b709e41418b6305fe11fc238808b0d4a0ee4182845b101911c60568a6511de25ba236c0ad157e228c40284568817090c1f8809700aa17f4431840a88b710ac1c944578eb217f44968419812e2992205c805157d0c961928140876f2a6424243b38d4a07f2192c46511722d920fdcaf711de0c92004c14108ca0a0c13c8009076607ec1d980c516be2d8c0a0828304fe09e41378b6715ee2db4215832f076e14a41ec88730c9e2d943c3881d0cd2154c2ff864705fe227c13381df05d10ede5b68b67162a2c3425283b3019e2d840628b5f00122d8c0a08465050609fc13c848708b6127405985a900aa0fc418d86fd0dd2201453341fb8c46290c24b8499093a105c0fd43b380120ecc5b18b6d15622bdc16188ef14ea2d9c4ba87f7064a261c4be898516be12340cc883b102620545b243b3890e00a44148b5e864b1fdc30c430391de0c92146cb63005611b4296423d90fe0d9a004c009047a2db2004c00911de261c4ba423d82fa2d8c141827f04f207f4215820105d21a9418284ea801305041db83b302fa1194050828304fe09e41378b5f0182031405c80bd005218945b382e90d9615040048805047a119426f831d051a2afc5448b6d116e2a6401f84c90fba020c1dc8263016a16da11ec86d0832102a004cb61001205f45b185e30bfa015417088ef12ea1fdc11e8af709be2d7c23289850606053c01f83f288332a5c4f8440b817a03040a08465050609bc5b68185072a0fe4544851287f3143c26485b7010602d413143f390fe06b21d9c17d050609fc13c854f145e058c1d985e3012e090a1d9c80310b211944778ae883f709fc13c8283015a15945b6842b03f60cbc5b382e90d9602a44368535060a0eca1f8c347069e025c30743b78282155a1d9c05707210dd63e88504828305045b1433b91e60c964c38974830b22dc1988abe8157373423b80aa828305045b6801796ca02b40508287050609fc13c826f0bf20b0c45b88b3116a26dc00b8b65138e27545b782cd005205b200bc32516de0cec06080bd002e1d2c5b34017802e09cc3ab88db04c60f040be8981060207f43658aa50d49005e45382f90cc2025c5b38599048609240ba817104c60f042e28017109a2a9443f84f91072061219dcb6516be1b840b6432584fe0a1c2fc8b65005216540b6815b11e615aa183c27f0886233a181cb0d13a22a643a885e9091a205c41d881282bb20540ae4141850e03145af827f0282261c4bd874b16cd0bfe0b8820103f90ba65b3808b0486166215cc647039d092e0fd81c30c1108ae0ba86a9038607ea0aac87f06d102b65b280ad16be031405c8b61134a092c4b788b5116608ac5b780c116ce0554143827f136e1f6c1e582730b89092e5b38155050e09fc47d83b083af00fc28781d6845702b40148b5e82cb012c10281fe821b00f410281d2815b04345b089a516ce2d8c0b2817b015a0a0c13f827916da16742908243049602cc04b806910da0154002885a821b2d9c5b1816502f60a0c13f827916da148402986cd0b3a090c4078087021a02a41dc8389060e1a920f7c39d03dd089629789c715321cbc2418a89118228344538a17136e262a0f7ceaf11ba3aec33d87a5094612e4785868d0bc21a5479088f710ce3e547d2856309760d5453585551f423e447bf827d1e3a115c7834165930e238c0b281ef03062dbc11580c5019e0dd4412822484572d9c32f8b6f02aa0a1c13f879307862d8445988b5114e032c19282730b8905960f78b6f138e2d8c0aa82870a0e25144a0822b0f2625d45b08b6d1346249c32480b912921ffc40c882702ca2ac4205422b830602b406280cf12922d843fd86e511be11c2112cb6702aa0a1c13f83d283df02b447189870f8a2c1c5b241ad860620f4507850f039d062628784fb151106165078a090c8e1322059c0b316c502b60568b6682432dbc52589c70c4503e602980d796c605dc059c52105c102b607c8b5f018a02e45b080ad024200a45b740ad814202b428780b301f200a45af40b396de292c4e385390e5a2d92056c26f04fe0a0c14380a102aa03e45af80c5017202f45b6818916c22694471896f116e14ec4c486f1018206140c080b3116e29b454c84c9007e06a455a864706ca21fc2f38397015a282444e85730f220ae42c4894d16c502ce05980a1050e09fc44e85730b2e2dbc4e38c211496282c3968b64816702cc52589c7141a1cb45b240b396de10642cb81ad10fe02cc06b8518835b2d7c4c4803f06c5035e43088550f9d02b60c08a4b015a2dbc42381ad01ae10620ebca29035106262948b6d01f22d7c05c8b61018a13740c488ad0de223f40eb418981422db426e80f916be031429480b916c226940aa8287050609fc13c826f03122db42908b6283132dbc4e382ff03de2dbc4e38b6d0a52292c19d817d03fa2d8c0f382ff09ba2d840c48b5f116e22d4447853b131208945378538844b149c294831d151213240d4803f10fe0d941818397113a15cc15c83f283df25bc5408759111d06260908b6f0a422d8a090c9a511f61fdc3ed8b6481f303e440e8b6481f303e43968b6481f315e407c817b16c503e607c857916da0554143827f04f204840f7857903122be45b241898312060413f82790b2e) (q (ReplayFast.packedGroup 6 0x240d581ef16be031405c827f018202f40148f8b05aa0c3c74d89c71f5a34345b08cf91fb213cc77f8f790b32054c02b8571113a2d940b48483045a08920b4ceaf16da177c6c9832100160d243c48ddd0ce637343e184c50cfe2d947948b631afe2a9c10482ff08ee0d2c4248ebb1da213042ba835f1d4607dc08984d7114e0b0a0a9c1ef16be03145b6830f05f623c44ba896f131222dc0b48153015a16640608b63050609fc13c8b65136e1cdc04b870701320bfc1e08519154a02d4147430f915a0b0a17dc1ef16be03145b6801716c50b565b68b630a261922168c98704c319a435741ef83de0e9c19d42578ed60fb453b86a5007a227c0e9864714fd07be143827f04ae098444e80a10356271c06280cf16c22d8c13781ef16c909862dd815484af15c42cc8b66835706ac5b18b670bee2db20d5cb6f0052118c23088350355050645b8742801300245b780290282118c230883503572d7c2dd8154833f26244778974833702b413c8374830f12345be8aeb15d103865b18b6d086a014c1c3847b084d030e47788c88013050413f819b0282061c0048a4901c2030c002828304fe09e45b386cb0b32090c045886c83372d8405c80cf16be04845b2817d08ca05543ab88f482ab0b0c4c388b5059a25d2090cb670b32279a070c4650a52125c31240c388ca05f424e862280af0b0c4a783c0801309fc13c80570012030c12b883b05f62d9c2cc824313ce0b42004c05705aa1cec0c380090282119405680a1050e0a0c13f827916c60384294841702c60b845b68eaf004a2d9c1ea819f0b32144c12186fd100a0fdc0aa40e196c60504232828304fe09e4312849705c200940cf40c382820b5409080e101420b540a0800900ae0484525819b07f23a6c39d863905ae002c3c48ddd0ce6119408c8aa71bb2174c2628d7f16c6177479480ad1dfe3de4143828304fe09e45af851b0816103c67b8b630412364c7ec8d0d08ee0d2c42480c300aa0b8424f81e71b9a07da070c2d516ce166407040c387e2030a0cdc28304fe09e426f82e1004a144c1ea41219566285c5238a4508ca116c47685ac80af015c2cc8b6680af061c0a0849d02fa187429480ad04f22db45b18ab308ca188c04a82d5050609fc02b8187028212740be81210c3a1194311809505aa146c0cd80ad05aa102c0c38141093a05f430e8b6d16c614a4141827f04f201540f98457071a0ee4552830f0e0d066e0cd8115119e036c3e4419b956605f418d8347069e1c24402880312ea25cc0cd88a711b62d9202bcb5f018202e405e83c1084e117c130883b05f617f40d5809700aa213421781f3071a015c552870688bf025428c80011566291c522817d08ca116e16185ad081229d445a88f10f3a2d944db88da88af22dc161440b91e6241a192cb65103a1d9a187c08b16cd0b5613f80a10282119400480c516c60e9c18788d7113a09bc16a430f8b322d9a0c3c187018a2d8c004814104fe0e9c25288d7113a1194050826f03de2d9216acb6503df2d7c40e85db130e07ac33487670e1a2524021866d035a15b443f850f046d079e75189931d7a19ec2608fad09e60d7c2ba4187830e2d7c1618907116a16ec16641878012050425280e10a52284c7578b6d018202f428980ad00521cec23280a1050e0a0c13c828d02aa22b416141559f5a055454c85390e5e2d920aac5df0f1218e416b8ddd0f86002c3398e9b098a19fc6f28b671e523f6477f8f79154e138c4e288370696212475d8ed109821a1c2f0845f11ee3c847858eeb097103860608141017a144c014846507f22d8c1878d231a42061c37b866d09162db469080e1117e028423280c1017a144c08c8b63007e2d9c056828304fe09e413781ef05fe0ee408982d503ce2a2c50588b702a90c3e5b680a10182050405e851307f2119408c80ad00520a0c13f826f061e07bc525848b03ce0b5429c430f828211940048b6700523f64141827f04f20c3c0028a49091605f4121832503f90fe64568a3e864b022c35241ef807e11940c487dd03dd0c3e74d85df0142119406080bd0a2604641048d7f1bca2d9c7d680ad00523e2c05c8d0d0e7618e416b800b1e5213cc77f8f79050609fc13c826f1b261e246ee86730f86131455382ff138a0d2c424867d03de20143ac82d50f562b0c7578ebb1da213042ba835f1d460e7467c851b0bfa066c48342d594de0b0a0f7cb670a2611940c28a8907f213241dc808301160f04552870682332a642394009828200245258a49064a284c08c82d5018a02e45b085dd03de22b436984e10a4907be5b6873b0f122d9c6c98b63050609e417f82091d360c846ee87c30142031405c80bd1a1a03046f284f3015a3bfc7bc82870642002c6ee8673098a3ca42328eeb105213c467c8513061e3eb41db89c51afe07ba16ac3250012284c2528a49149605045af82d516da102c18142fb84c21bb417d41ab83562d820f7c34b03dd102e45b8b5f16ce2d8c232828304f2033c2158b610a36102c02a887309be0edc2f780ad08562d9c141827f04f209bc53084190106025444f82e90d491066215883514ca036c04584ea8817033c056827f07e20d3c04a841885ab2d7c1928009143a284c252814116da0b5406782c285ab1b1c5b38a4914962d8c23280ad050609fc13c826f16c2146c205809508da139c26d84df05aa) (ReplayFast.packedGroup 6 0x228c403875902ea0e6c3548a95151e114c3658b650c8e061c3f88178812b3f647758dcd0006134405581f71082044a031cb6716c60a0c13f827906160c1428c817505d20eca00bcb63002d018604d864c80073c4c78a876b106e20e4001825680af2b3447888ed080100a60528b66804b04642418529116e009c2968266802f005c03080e7074e23cc01284690a2614641358b5f130e2d94583816d0cd2086c4db40258012009406a8b61015a005c1d38eaf11e63ca477580e7050609e45b382ff0052364c190800b1a1a0aec3c48ddd0ce61f0c2cc8de51fb202847bc84371dfe09fc1378fad159a3a6c2ef84c50cfe128c02b806108ca22dc21389311506020c2648b5e80af00ac1e883bf01323c4c28c8687110a17844e2868f069612e432b8ed0805710dc4378b67011603741244017850609e45b382ff015a1664004843704fe036402b82670d6e0c14084801701ca219200bc0ad001210dc5b3827904fe166406c828305fe015c13383050bd6005c28e80b4802f02b40128b670b32002421b827904fe036414182ff00ae099c0798097060a17ac14385710d6e04e407583e5021200a4070800f16de00ac0048b9b086e005a015c06304e60254170872b00aa052c0a68b650c7a0fdc28888a706c21044021802b05ba0b3205ac46900c5015e5b3828304f200a4232826f07b21f34294818902320432014cd9301aa34345b080ad16ce16646f2828704f203840048437050609fc137820905fe1d443ac87571afe0ab4014873b154e271405a80d701be00fc28c80950106026436581fd03a2081c286808b0d4a0ee4182805710ca33e41a6839d0a16050a05acd930642002c3a882ad1bba19cc3e18de500521cec55389c506960dcc46e83230bbe3abc75d8ed109823ca43ab8759050609e440380ad004a3f64050800f16de13cc7c58f7900123bfc13f80b5018202f42898fad0aea28e445689c2816b3ca43ab875916ce0bfc2328eff16be03e479482ff08ca024404583b900ae099c05a828c81f303e405a83d881f303e41ca805681f32d9c2cc824916be10dc1338069064a2d94479833512610386293859081bf2d7c67b87bb073903665b3808b00d2092206bc4370616039c072873f0772144206acb67015a0c3c18340b58f9a1e7c74d81e680af10dc1828865116e21da014c28304f22d9c17f80ad0b32002421b819b011610642758095060a0eca012c05711de00942c180b516c600a202ec2ff16c5015e23280250a520edc0f68b628053003c05680a116ce166423280250a52137c1db8655001210dc141827f04de09e42b2805701d61a9417a889f05ee020c23783cc804b0024012806100ba02b4141827f04f2009c1ec84370aae015c3f2402796c620ac5b34025801210dc056828304fe09e401380db0052098c2138025098e07cc1dc805796ce022c2ab856506a500a604a8027060a0a0c13f827905d2123a013c557050609e40708009086e02b4141827f04f215940148027001210dc056856507c2151c13c8287064e09bc08483eb07ca0e4445b842711de25c404a89890af500ae1e187b512e22d7c014898901d6075a013c0c516be009c40e8b64804f00ac1978027018a034c0048437015a0a0c137850f15320e4402b804307fa1f740e9808305fa0a4202bc1eb16c900ae0628b5f16c2261c0628b5f00561b942f98b648057031436f80a108ca2bdc0078b6f0faa1a7c134872d16c900a65b3873f16c6123c127809503be05c414884270725009e062898716bd003e007852116c5003e5b1802b001e02b4188828304fe002413c8029086e0c445b385a9095205ec329808b10da009c08580df10c900ae2ce8b66805302b40048437050609e407380e50e7e015c1f0402782e600ac3ec400f815a00a418880a1001210dc141827f04f20a1c07f8b630a4203e40078b630a4202b41888009086e035c0138263132e1652007c595132e018c007817708c60a5c0fe84b1114a1604276809b149a04dc09a80d5116e03641c884d50216134a031c43704c6009e013806281af09e41418b6302ee07f407c85210052002413f834f16c6035c0258b610a422d7c1888173068e21e21a7c437116e193c5b186a50b650d1e21b8411081a0e441e3849081f32d8c07c88ce81ff03fc5b185f716cd0aa65b2878505510cee44389d2864719ec7578eba8637098c1e08a56861f10d4049830b10ad0bee1a48322816705ec05940f781ee048a172c3c10fb1049e093808902490b565b1817b0fd9041647188a081d703ac08283e0851f366c560415395061ed4487402196da00840118152845b23cc1d38970841f08842c7420d9632239c57441fb922a2d7a0f7cb6f0a42148a0d5c72d041a1fcc3f787c1141905a654b81d681ff2dbc07f8b6d0a422d8a034c06900fa0f7207fc0ad16de002421b8b6d06222d9c2ce899708c61a9c2138063804a0e1a02bcb6d06222d8c43285210212083c0b98266802f2db41c783890a520612004cb670012015c0b48b6316da018c2b2801680c706ac02b800902d202b413c8283014209bc2cc82e503de23bc031863301fe25d20f7cb6316da0bfc4e48af711de2b3418182c303f625d45af88b7143626241dc803f07e60daa0b4cb6316da02b42cc827905060bfc172842b074e1cfc2754153885613aa02bcb6704f20a0c14380a1015a))) (q (ReplayFast.packedGroup 6 0xcc4051414d888a10820a5ca97035104e620e819e82530e9c205410f93a20eda01ac333006900762cc8227075e007205dc1b302d5029e05d810f19f20d2431c82d7055604e455380a708ee189a087cb63026a3a6c5b38221153e1d444568b6d001e1a842e484510eba11942fb40bb81762db400785c916ce08843508b6281772d8c05d8b670e0902ee09a8e9b131a22b44b888f3049a02ec5b6803c817704d45b18e9b1a1a0aec4568b6d16ce02ec3ae853f08ca17da05dc63905ae0aac09c8aa7014e11dc31340b78d4a07e2012cb67016e043c7088d930642009468682bb0f1204e46ee82e315961f0a012cb63056206e47088d93064204a405c82e31b9a2b2c6ed87c30f122db41988024816f043c05b8b6303da2db205bc10f1b260c845b181351d360ab409c8173016e364c19082ad1bba04e405d8b6702e604d474d87590eae0ab40a58b630e09052e0bc8cf906922a9c23b40bb8c4e1f0a05bcb67029a189c0b682bb069202dc6878d0d19f220740a586d50eee107419c85cd0176059a0b6caa708ed05361568d9306420532087cd930642043c67c83490f1204e40c08177026a3a6c4e8875102d9060655380a706e611dc1a541779b260c840878cf906921e246ee81391c220b8c56587c2821f043c09a86f51d35043e5b3810f16c6069c0b98177026a3a6c3ab875902f20a6c2354179915a13d20bbc10f1b260c8415681391a1a0aec55380a706e611dc1a541739b260c841568ddd027238441718acb0f85043e6c98321021e1d447088179026a3a6c087875102e622b43aa874d105a186c0bb41799a1a0aec3c481391bba0b8c56587c282ef2634229897b0d820b420b9ce111b260c84687812905760b8c3c48acb1bba1f0a087c1351d3622b409a810f1d3505b654f8161915a2a0a0a6cddd0f85052e0d0829b01721ea44094143857618e205dc3a50175029e6ee8dd90ba500663d080190ee6029a09fc2f10b6d04e60058ddd0ce504de2848160826b04d431c82d7001637346ed8673098a1e243e1402596da0aec6868b6300a610d401284a0826b1acc5b68137026a0a6c15d8d0d16ce11ac5b18585007a110c1e04129801604a4339413783422d8a09ac333001a00d45b141299b9a376a093c2170422084c1f4402d805a099a08ec567022b1d3c35341139a461bec690410b931a0932084cb610862023207fc2db0a522d8c0fa8bbd0a9d03e61bc821e81df0b0421d8406811b2d84029808c81d72a4c2f440e796c2014c09f40e581b2099a071c8db0e4e287450640df88ca27741e940c591de0ec2022cb630a4205ec06282bd00a61f1a016c02d008a047206ec1e100cd035e15f80e081ab109415188e4818b2d8c029852105a902d61108b6681572dbc1868440806f098c01b8796814b20540d1409f801e1a0204dc3310372028a04cc33d16d902563e382e08093012440e8b6480c73abc5b6867f0bbd018629482db03f20e1c5b184c701de1a92024c2a5009201845b382210b32024c08a80cb018e2d8c221831b16d901862748b6280932d9c19b8792807b02e45b382b304421f2c0498599086a0c1404f80d904ce04a4024812480570b344bd4025869233dc15d81271a19008e5b181a105fd00762b88beb0add005e45b85fb10f1003e5b2801d16ce060c0c08095001e0a1c13f80ad002e018c015881d16c6002421b828304f2261c334874b1292166428b891b0f02030405e80e901da1c940cc867710ea22dc45a88a709de0d8c4db89470c2e025c0a7822b06350076143827f002e2d8c0158009086e0a0c1378279003a143c54c810d00c2008c13a826707720c142758511116e2d9c3a583c28047007454c826f05062d8c287810d04f20184011826f05060074287802b0c8e10cc264898703d5008e050800f16de19b4143827f015a005c03189c7141200ac40e8009086e261c334887b01aa09a45b38b6109ae1d2c4d3899f0a0e06ac56387b10d6e1e144538930803b02840078b6f138e0a1c13f801700c6026404a800f16de271c13f802b103a0a0c137800904f209d4331801d138e2d8c011802500c100761dc809b16c6012c00e827507b21a9401e852900ce2a2c071870112c2107a04dc275077202540078b6f16c600ac004843704ce0c142758511116e1ed43ac875710ed026633682a7141a1cb443d8268812b0a1c00b8b630c91018e44e8af9114900ae00b828700562d8c324402b96ce166404a8b5f002e003c7c58b6f013203144ae8b6501422be413c827f050614a40138b6716c6003c5b789c701722d8405e801704de002401f8063005622dc5ec84450f7e05d412588ef06c2204443f8a130359026613c827f050602b42948027156233e41a4863905ae1e246ee87c31bca2d9c005867316c62d7c06280a1138e3eb400480b916c2269c79480c109e63de477f82871fb20ec42e28eeb04e605d402b84170d96090c74d8837012e13145b2863d114e120c3928aa7015637ec29987f10811025667c83490c720b5c5af87891bba1f0c6f28b67001619cc6c98b63018a02840078b6f138e3eb405c8b611a1a3ca42798f8b1ef202b477f828304de09e414383f902323a6c6bf8aa700c2131410489c5069621242cc809504f209bc1418b63001e2dbc4e3811900c22d9c00480b916c2267c4d380bd002e09fc031802b116e06142228a8b0cde) (q (ReplayFast.packedGroup 6 0x19cc77f81f9098a19fc25186870bc21a540b78fa51f2a219c47b8f211e16168c4df80b70b620bec686803d19ed02de53e80b880271114006801307822d8c45b8b67044e02442fd870712de2a9421b83d701e60dfc1c080b680571e0c3ab8628800300040048b6704460ad440e805516da147419881b5034a2c1c02e847f05c2080c2cc838d00560ee4153808b00e616d4383885f0146192403e86b90d9e04a42338275109a0eec05f8630805716f42cd40199bda0062000c009024600043c28783044620745b681050d721b3c45382d1130e062c015412396da00243c18785114e2d9c0aa8877130e1b3c0c5819903d504165b38b6108861a12000cb670002015415a80f716d903b65b085f50212098a000c00916de1e143c18001099e0f7c0c58191025e09140824001801220043c28783000206440c58a8104820f7c097400180121e143c183df001226dc0008123056a0154076412f903a04bc0a8821505a104be4c38194824700243c28783114e261c12640f9821203e2016cb610a5203fc12c84c702e200b2085c8ad021502e66f28ded0172066a00cc5690032061a05dcea30175046e53e82c081ef05ec290809481db2d842168b67070617d43b1408996c20224463811a8193062c07b40bb8352079a05ccdcd14f100c605d814c801300c44568931130e002435c86cf0be62d9c17f4009930e0654334803101da0c7c2ac89b10192261c5b0884f00aa0ad40e3812f032a19a401880ed063e173c428881d0012091405c40c990fa2a5c0a08a2711fe091411c892b0c6d00264c38b61109e03240d0897b11c60b34139800902460bcc0ed821f1145076e5b784bf0b2a112418441c78062261c0ca866901da0c7c2e7885116c2213c40e805512e6091405c412f930e2d844278669006203b40d082b5103a015409781c7025e261c5b0884f00aa0ad4018866901da068440e81db05fa0ab20edc4f7089e171c4c38b61109e03244bd82cd04e6076c5b641c790fa2a5c0a08a2705fa0ab20a0cb0711e20b342958604825f00c44c381950cd203b418f85cf10a22d84427881d00aa25cc12280b881db2074309812e81732d9c31f81c7042a1d9a018c03101721b3c09440b98062015405c814116c223cc15a881d074e2db44e688c9058a10d418281f2817324c4018c987006202e435c86c304c217cc17c818b083a19dc3ce40b98062261c0ca8669056a207402a80ed03f6062c18f86350b3e0c6405c814103da2db205cc81d0cd2015415a803101da07ec0c58987032a0c7c31a859f06320b8c5b082c9103a19a402a82b5006203b40fd818b130e065418f86350b3e02e418c42c98f2a2dbc42782c8817307b45b64031930e00c435c86cf0d8617cc5b382f905fe19dc453403185ee050401880b9065e2db205ccb6105ee261c0ca82b500aa097417a83c316de23b429787b505c607ac16a80b88063261c5b0884f056a0154018830708261d8c5b3430796c21a8a018c98716c20bdc42781a1103a19a415a805504ba0bd41e1824d16de23b429787b50a1e00c45b342ff930e25cc38241f385fa1a920a0cb610342261c0ca82b500aa22dc0c88141063e2dbc5b68635086a167c17f8319001e0aac4e382f303e6046217fcb6116da10d44c381eb038e2d9a171c18b0eda0b8a16ac987103a0b540f542f7930e0bdc35c86cf04c217cc5b387050316241c2dd82cc832b06540c9826085ef0bfc45b8b6109f6207433482e9056a015417b8b61086a2db217bc30704020bdc4354307856a01541628b6c85ef022450082f702350bfe5b082ff0672171c35142ff930e2d8442784fb103a19a4174805505860bfc10082fd0a022db217fc2b500aa0b145b642fd96c20ad40448a0108720bde463876685eb261c5b0884f16c20b22174c03f008607ea018cb610bde01d4018821285932db4188874481ef064c17140ed81da03da12fc25f05920c6213ac2750326062c0bd8b6f0cda271c36d825f0c6a167c18c876d12410b8e33a831885a72db418884350e8904be4c682b500aa111c35786b916c204bc05cc0b902450b160d2847e843f2db410f81f284af2d9458382d3058a095c31640fd94aa0aec07e42dd9046184435742d791de2ba2016c2f300590b5609782d0858f168c2ef42c19bda061a039c0730e050afe45b8437080625ba15dc8b713120fec4b842b9840a012c03342ad96da0d0c3d74261903a0982051c44f01450aae5b082b712fd0a9e5b383b904920e6214fc5b9053d0a8e5af862f0bfe1c541b741e783ce3abc75b4297806a098a148c8b5123904fe1ca813e84b7010c1b242498116163412d8248851b0e5417883668507166442e427f96da0e5c214839084f30b3428341f38a5207cc1c5417782ee12d46c982fa812b02545b141879b9a061c6f28a7884df14243254257854a0ae202cc0590db1092e44e8af90ae108ae2c485930731086e5b08d0d0f760d6210bc2091581084e5b082bd0fcd084635283e507d625320fcc1810f85017e029831280b7017c02d416d82da12d46c985b083ef21f458386670a2d07d60a182c683cf3b4c25c41d79da212f20e8c8dd064506a646e8ebc833f2124191419b9c0a0d2a0c3ce0514b5060e1908ddc83030b5c6ee400b85ae002a0bcc71b1bb105de1a4839e82e70d2431c416d85760e7a0b5c22b16c5059e1b8839c8147) (ReplayFast.packedGroup 6 0xe6284813f03aa00fc00a83b9007203d437740b5896e194a034c08b00d21c1a059c2110a69028621b842b0585025e5b68b6701ce003a020c29b099100ce1e88864804b19c418e810c80131e1c004815a804303643758043002b0ee415c8266801300245b3870480270c14010400996ce2db402087870026030c00a800913ba2db44778013078602d43f1887f16ce0ac448587870342005c40e8afb05ae1d44454800705f219c432780b30f7100564c886c909fa19dc4f4401396ce2db4004804113ba1e1c57d82d7162a005421b8013034e038c2d7810e802700244ee8b6d16ce010400a84370f0e2bec16b8b1501c200244ee8b6d16ce010400a8437058602d44778acd16be04e40098eeb1d5e177c012867f094633e43c38afb0b321d444548a6f0c7a025c383803316ce0ac2019c05d0db23e2c05086610a1204fc0e58033033a0352050c8310faa1774050829a81c3038c0878a8f0bd10356284813f046600cc32382a8802b06840a98b5f00263bac7578b6d16ce002402088ef159a177c012867f094633e44ee878715f60b5c58a859900ba00540a98b6d16ce2d7c2cc80d516da2d9c0048b5f02a6004c4778acd0a1204fc3a8803f13ba1e1c57d82d701c202d4454863d0cc21ee41378257040a00ca070c8ef159a212c24a8ad481ab035405a88a904da18f404b824302ea0c6c01a40d580262d9c5b68009008223bc01f859912e225f408e8221001e06dc136863d026e045a00ac29b01c6052445988b5016a00540c8811301aa05ec2d9841481ab3e2c050881b0e5e062c11240a189e63de40b982091b26366c56081810f8623bc56685df1e5227747d68eff1afe000c17d8687016e178432b85a31e163c8447b88670d2e3e547d2856309760b7c53585551f423e447bf827d1e3a3c1c7798a3902ce0414686855f0079005601f8509027e0354050801111d6005409940d58a12017401f8039028a06f404580d9095a09240c781df0abe15241c680e101aa0e5c457414991de2bec4ee82d7162a05244b8415396ce0ac2009cb6716da002402088ef007e27743c38afb05ae2c542cc88b7065a0ccc4b886ad12fa0ac409b8013034e038c0a4ca811562065a09bc9dd0f0e2bec16b8b0d162a16641bc81750486025c17c811d01c61f040a9411d8f0e2bec4ee82d7038e0a6a020c7870332056a004cb6716da2dbc2fb817b0a4204745b38b6d16de17dc0f78461062223bc09b8149086e148429685670aca05ec2cc84a700120ad437e80411099047604a8051023905261888521070e17ac3ad4137888a0afc2f540b38066169a058c3790781013e0e0804e80ab0a6c01f813680131e1c02a80b10012264400081bb16da2d9c15880b2822f025c18d40b181622d9c5af870481bf1adc1f38210816302c40ca80df0f0e1b443a880e30d9e210c4ee80eb021f23bc0cb897481bf1e1c36882b516ce2dbc0bd810f01be0a140b140b191de02c2071c78702b902c60d08195041233e40b98d7f02ee06040cd8b5f0162037c0a487c316da27742af80e3007a3434257881103221e1c409881502260d5c05b865716ce0ac47bc8117053601546c980f700ba3e2c00184f31e523bfc5b685df16be0094757867f0cb21a1c2f08695095e33e43c38fad102600f440a8d0d0226059c51c81d71e163c8447b88671f2a3e942b184bb05be29ac2aa8fa11f223dfc13e8f1d1e0e3bac77940e393ba20445868af9095e1e1c367883b032616b454780e282272c344ee811306fa09520a4c1a116da06d208bc9dd095e1e1c0b040b18336065406f80b10eae1d6422980df16da069c5af81b481631d5c3ac845313ba15842af881115f215445b681a716be015414d803f038e242404b86c5109a1c1c09c8149050e09ec2e085b90206045c05888ae838f14bc3108875143606b2095c2050ce20434003850f10fe04aa0dacb670aa225742af856106f20a6c01f81370a12196c009813f0fd1066e06f8b6d16ce17dc2ae4195833600045af819516cd066e5b082d2832f2bec16b8b0d0811058645685f102c2124c4cf86cf1536091c40a8812832b06645b641938d9e1b0c161863d114d037e06f8b670441064640f8a950d39063e0f0835c831719843d3418790361e1433087a6830722a411d40df96be2db45b3800f0d41032622c8648813f1fd4394853680570ed44dc400196ce037c5b685cb013e0004064802b03321752082c2b10536003c110829481bf00045b680df033200ac38240df80022dbc04f8995032a20742f981830dbe1ac451980de805700ac08240df8baa0324334881d0b32088411780df0f0e2bec2a288ef1026094429788830545032645680c883072db4073800e81f311740c3402d96da2d8421882bd01f200b20b7cd9b042d05465b082bd0ec5046e6f2811a8283082453e412f828607e410480b682473c2c0cb40bf938e120204fc09f16ce02fc334818f103a1d4409181fb0e09048e0c9825e813f207405f809f03162d9c33481fb0e09027e5b380bf16da0cbc000881d102608843c189b70b960e9c2cc809f0496266433482cd0f6503260158876817f2db4000802b020a2d8400780bf0556032416a410582aa261c35d86c504c218f40c5879c817f003c000802b02aa261c33480550da22d9c3c282b1062a1e7435d82dc80230de40a68011006d02e63eb800b0306)))) (q (q (ReplayFast.packedGroup 6 0x19a055cb6d04420b2c2cc82b104da02f403c809107aa169438381710a520ee4296838d04ce07a418282f10a1604fc14c827f09fd009e6f2805916ce08841658fad0562016c08280e31c22045c2e58f2916da3abc2ef80c91d3604d433f810f1ef21c8427989c70e5e2c1c54c810d127e1d7c29c80f71b26097429485dd0e3e009c1618cf909e226940368eff1dd607e42518acb137e168c3a388f701563c1c7798a3902060062055c9eb1f4a158c34487d30bc23dfc0558f910515043e02c8b6706f22db400682b1029a02f427240c9821e1d34064411780b22d9c11082b100b6222c54c80f68227166411082b101c20f044dc410f81921d544e1410d938e1cbc5838a990e8221d4508893f11da285431541078562139202dc10716de2d9c1588b6d03de016c14b874e80db040c036410784422d9a082c14302071ce468641019f5a158a07dc0f9159602de74d80bb016d03de0dc81bb0f6903d613384ac81df3de43b240e380b21ce45b040e1836608a444540d5930a20bc46a40c9953e22b422840b7947202da061c209051d02e604382de816f3bcc04f8f070bc2029405b406d841201b205bc69511ee293a059c0971f4a0d542b1808681570ddc34b40a790ce1a5a052cf0d1e45027e785868a8017002c33940979fb215fa047cfd90bd9021e7ec812c80ff0cec132406980d22d9a02ac1a100a900460088b6280f7027c5b2401380262db201ac24916cd0036006803480df05dc0bc405980b22d9c382406d83ea2b0202dcb6f08c202aa02cc059000a238c5664059800a01643ab8759010e269426c889a80b32d9c002807f116e22cc45a89b716da01ec5b082b1007e0a6c58388e30f2613641e5853b04e6262c4c4817d00b2016c1ca85d906d61bbc287806e80b701fc5b388b3116a26dc03d8b61000a238c29d83cb13120ac414d898b02fa02b45b68793007e01b435281fd034101665b38b6f0b2e03dc028808f1342016c02c8100811f2dbc35380ab04c501ee03d8b6700fe2db40228b6f138e00fc15e88b3116a26dc45b80050536021c2bb88e303221e4c1e5853b0e4e262c4c4897d02fa170c07f866b151204640c48a8f0296073c43f8495014a1a4a043cb6d03322d9a03fc00500fe00140438b67008a2db2043cb61134a0b0a03fcb6f010e01ec55f87b50a522d9c00282bd05b603fc0b88b6d057a00fc126898902d20b0c39e89a5140203ec03f408796c22694161407f810e0fd400a407b96da01ec5b780c90b9101ee5b381af0b9200145b68b61134a13ec01f81a501462c1c47184d9058625d445988b514e216fc037c87f0c1500de19f834501d900762c980ee800b00140478459006e023c0028b6f003a1e1c227846515f623bc45c8b1516be20743f18669130e1d9c43d89490a0e071411f82690e5a06ac18b401d811e00142338469003a14645b3822117d61a8201bc08f000a119c234851916ce08845f586a0803b023c002844f08ce11a45f58b6d16ce166411082b10372003c01b8295075e024403b801d053a1c1c037813d0afa01fc03d408f811e00143248b6c811f00142e4404d809a06c202fc08f00bd01c63bf884480cb0a9c1b240578d6e0f9c059401982e6366c33283590282006201ec069016500a658387d50cda0e8a012c87b123100165b68005002307bc5b78b670bee0ac411084610ef61d3c1314005800a2db40128a990f2a22cc3a889c7118226dc0078b67056208840048010804b2a643ca88b30e5e2c1c0c38224801309b41ea843f114d00165b38b6d0562088406a81a116ce002411082b116da003c04b85991afe1f5c1048fd91f5a3bfc0388f79138e2c1c02b8e9b0bbe001408287050536029c01f8f291d5e19fc01283ad075e23cc2ad8eeb052e1aa425181750886191c0148281095a343400183b9079e0f440b6868710ca07e42f088b7057624c40818d9303fa01942d881c3016e0d844df887f020e168c0d689510ca6048a012cb6704420ac42cc8b6d0a9a2d9c0048599012e0ac411080c316da2f4c050802504e605d445383c50d7e18f2012c07100ae001401f800f116e06dc21b8d7f007a34340b687051d5e3ca414d85df1d3613cc4e38f79034208247ec8fad1b26008c001802516ce2db41588023116a22dc04b807100ae001401f829b0e0a271c0d0875711520b34136897502560a5c4c487ac804b009477580b91f161d3c3bc82eb052d03565b785f70e9e1dec35340c39afe2db40048005007a34340b6809716ce1c147578f29034204142e0807100ae0ac40078221053e0a6c2ef8e9b09e6271c7bc859904123f647d68d930046000c05981fd02f63e2c77580b8816708140594005812e2d7c40e86770ece00144988129114e1ad431e400580e2025c5af89c7103a1d9c4c386df0cd22524336856d151e1ba43758b6716da0ac40118d931d5e12ac004805705d235fc67b81770442166433b85df1d36064458384f31ef208247ec8fad000a10ac0098069002900167948155086e269c35a80690f1e14c431e83b9002a229c3ce82b9000a1d6429a8ac70a363bac55f81ab01720abc5188f8a80af2c1c02b87050bb501c60d08b67001208845b6800f0b3200442848091075e01dc42689b90cd601c42e085b904e2084455a814516be20741744025877200fc4e382670d4a005412780250a520e8407a818506c9) (q (ReplayFast.packedGroup 6 0x17e4c78a950c05016e0bd852102c901460288b5e80b322d44c388a70cbe09e202bcb0711da0fba02ac03d043901463088712809b032c0264009801203ba027c66903f5010646781248077046c3ba403796be042c5b08431152e271c020881d115a0d0401b865d007501063ac88b1150500de5b18b61057a2a2c54180ff13fa05d401b843100c100fe5b3817b0562165c256403d83420cbc02880d3010900d62e4803480770eac1b7403996c20adc063805e806b113c04d403396c204c408f402799ee086c5af400d91c6261c4ba400988fa2332001c03500b200240d088ad16da177c7578e9b026a19fc70881051afe1ce4686816d0302082401980271b2616c453e85d3159626fc32c8465001a0a6c5b382b1087a02f43538b6f00ba000c2798f8b007217247d6855d05423de401d8dcd01f100ee7948b6d0bbe28e40eb86890bc21a5404b82df010e158c7d289eb11ee14f47758ef28073016414d820f16cd009e45b88ad004e2db201ac03308ca0164004829b0342038c01f8b67056208842cc82cb0e0a083c21e85c10b72156c05e82c3086e26945b6805b03a60764287809d01062a2c38e8297084e017406d8491013100ce02c80090536068401d8bc90b8216e401e88b7115a22d45b6803f001a2c1c01c89c716ce0ac42cc843d008200cc4c4804f006a08041018b6d115a22dc35481c300c900d61e08519040a0804103820306160ca43d6877f01160f8c21480351299013e02c8009007617042dc803d116e22d44568b6d160e00e44e38b6703420a6c158843d008200cc4c4800d007e013c43f80570b060dac1bd805503fe05d41e040418b3200fc14d81a111c623cc16682730a320ca4180887f009e080c1038201040a01c435240338076172c00481a105362d9c1588599007a22dc5b6800d007e16e42e08bc901c625d421b89a500ce143c02087dd037a2ad402d83c101020a9c019824280cf2d9c1588009007a22dc01d88ad16da009c01c89c7160e003401f85b90b822f240d080570406080402d83c10d52191c0e18a07054e08f202dc2050402081c10180de80af2d9c2cc82b1001200f445b803b16da00e44e38b07001a00fc5e4829b03420764027887f0b0614b432780550782056404080f480ab002402c8b6d0072271c58381a105362d9c1588077087900e65b685f716cd009e00681a1007201e4013403d80b6016401d89c7160e172c2dc85c11792002414d81a101c601b45b382b1087a0b0c21b89a516da015c615807d040201542af803c80ab016401d85cb1e5201547bc80e30012068414d8b67056210f416189a51dfe17042dc85c917922c1c02d89c716da019c0368057185601f40938eaf1d3604d42ef867f040210dc1028eeb09461a1c2f0898719f226144c4899f134e030401f84f31f5a04146bf87391a1a05b40c082091c2202440208a8f02d2191c43f8693035a1be4526806f06ae194c2e98f8b1b9a03ea048ceeb1dfe3eb40b682091516364c2d88a7d0ba62b2c4df85a30e8e23dc053809705be021c2b18fa513d63e2c38f86530622055c172407d81820ac401f829b0342074c027887f0b0601dc0b583c080af0b0c5b689a5086e0ac40d0822d00ba01dc1018207040a015a03bc2b1007e0a6c0d0804f03fa21fc0ba83290a3101b62cc8b6680cf002401f805b0076172402a89c7160e172c5e4829b0342260c24d83f910fa25c432387270a52013c47881cf0b0e2db41a8835b086e193c26380990d4a077c03c86f3052d01565b680590012068414d803b0b72170402a8509156a003401380bd00f213943b883b9042207940f1830505e22a44266894d08520e2202dcb6d0bee2d9a01dc0590536083c5b340278526053200cc9eb1f5a02ca004c027116e2d9c11085990562016c4568b6d00762c1c404887f001206cc0ba81fd095a1b2c05483b9039216da004c0670076016c583880910fe271c0138b6716da003445a88b304420ac41e080190aba258c194800904c5006602c802716ce2db400683c100ce16e42e0803b00b62c1c404887f1532271c3978539149a088445688b70b320ac403b8171003201e401a808b052e1c1c185825300fa0a9c1f185b70852140c5bd401980b2016c5b382210596009c45b8b6d0076019c2e085b901c622b47bc84f3138e2a643978539149a2c1c404887f00ee05ec7c581710e421d7c2ee8d9305423ca42ef8eaf1d3604d433f8de51f5a38441dc806d004e01645b38b6d0772016c01d8721160e202443f8a99138e1cbc29c8a4d01c61d7c2ee82210596364c2798f7905423ca42ef8eaf115a3a6c09a867f116e37947d681051c2214a4440852d00a6099c68683050c9e0cac0b78eeb079207e42518eff159602dc083801919f21bfc074836880db16940af826d11e20a5c185809910ca05544ba843519f22624686806d00320d643de8eeb025e296425183c91dfe02da03bcb6d05420884165859905620f5425686cb052e0c2c0d081fd015e02a4153809910ca0f1452c84170f7a16944c488f112e9019e02c8b6704420ac40d0888a807701640138b67115a22dc02d80c90b820de45b6800d0b32088415883c1029a02f403c807701220f540558171155a0ee409f8267009600ec29686ef031e019a064c059004e2d9c5b6800d116a22cc11082b100b60384089814d13ba258c004406781e2) (ReplayFast.packedGroup 6 0x4e003800516c500365b38b6101ce0c3c1c188ce80170424046843712e9001e5b3800b012600340038b6300322d7c4c38669118a006c00980170506093200dc2b70032024c5af8669130e23140098599044224c442780470bca0b6c03a4013916e004a00bc09316be005c009cb6d086a00e4018400d800e2d8c005801916be261c334801300a2231437586c1001a2d9c15b8283012625d4166827316da014c21a830f008100660328b5f105a19a400889c7160e2a643978a0d153200444e38b5f130e23144a4844b017e2acc0e28a89127e1d3402c401396be02143c9828316cd00365af8669130e001c46286eb105a11d4021805116c62bec477808b16da242c00b844d001a2d9c2cc8221056209dc5b683a7002601a403d826707721b2c02580dd0a590036181879d0d6a01f2005cb5f000e20b45b089870e1a19a423a807700221db4004800d00162d7c3c9828316cd002e5b3801116be2d840038077105a261c386866908ea1db4004850900861d845b687170f6a22dc1468eff1dd633dc0b98d93010606040058e111d3611e40138b63041201b4565819f1d5e26fc2ef85a300de00340d088c50dd612cc15882210056017400e8f29002a3e2c3b5874711ee0ea434a807105be021c03c8a2d0fa63c1c01d8230801b2d7c4c3882d0cd211d43b68761118a0144032801113ba2bec47780eb1506130c45989668013271c0144007801a00242e58b5f16c6001c5b6802f00361e4c5b18009000e2db40d08bc9005e0adc00c401b807205341bc8b66800f33dc7758b631b26001c0048bc90b963ca40068d0d16be2d843dd879316da3abc2ef8eff1afe0bec041817303020824036800b1c222b2c1b980630cf21834163806f003500762cc8b63056206843bd8449062205ec02d80b5016201ac1ed401b9c2235fc17d808302e60604104806d159619e430682c71dfe06845b38de5056204ec4ad82311e0e029403388f70752007c7c5803f0892016c05a400d96c600245e4800d00362db401c8435005e014c0d08b6707061c3c09080e70b32024c109844502fa0c6c039806105b2238200dcb63001a0adc00485cb179206845af879316da00bc00cc43516be261c5b1866916ce0e0c0248599012601741e084750ece03cc010400d800e00242e58f290b7217045e48d7f16be261c7758b611a1a1e4c7bc8eff1b2633dc17d808302e606045b1820900da002c7088acb06e6018c5af87bb0cf23abc3068b6d058e01bc2f085df03422d9c6f282b10b32017409d895b0462006c7c585210ef61b5c3a783110d4e05ec02d899b028e1cac214868304fe22dc11640098012271c008400996c606840048b61056e02045b3822116da01740228b67003a014c107829d0342082c15b863b16be0e0c09082a7012211140be888105b20032004c007001223cc00c8b67044227b200ccf79001202045af87931dfe3ca40038d9319ee35fc17d808302e606045b1820900da002c7088acb06e606844c386691dd600445b3811b04420ac4107820b018a0744152829d0e1a25245198e9b017601bc2f08b6d01ae02243a388f700323e2c3bd8114801302545af808116da177c6c98cf71afe0bec041817303022d8c104806d00163844565837300c63abc3c98eff0f763ca400381a11dd62d9c6f2811b04420ac4107820b01ae16641bc860d058e0a744dc809100de02241e08d0d0ef604ec7c58008812b2d7c4c3808112ea269c4cf8b6316ce2c1c5af8669041e0a9404581ab0221020604b8b6d01022d7c3348094812f2d84067842316cd02564b6832f16c606845af898700222d9c11082b10512083c10580c5012a017406b83ff053a18541fb809d054e096a040cb63000e2db45b38b5f007a0cbc0d089870cd20884144820f0416034420683ff054a0a7430a870d1292010c0408509012e0e12040cb5f130e00440148a33160e020204bc6ab04560db204ac20f054a06340ee81a28103143c3c08236800f2d8c0d08b5f130e19a457d88ef0fc6191448f823516ce088415880970b962db402e809511de2d7c3c98907000e020429684370c9e157c2a880e4812b2d840298045029e02540ba8b6711de157c2ae8b6100a62d7c48581510652233a04bc01116ce088457d81a116be261c33482890b1e1854152804311861d9c4a489f9038a09a43c5878d13d2025c11b402b84420ac42e5832f034200f42848731041e082c01580d1053a073411586ab06cd025e28785091061019e1048d7f1c223734033408996c61dac1f6812707d2145412740679dfe1f4c4198f131e2a0fb432889551042019a018cb6d16c22d7c15b80530e92011c5308089019600c41334091861e2792047c98716bd022e5af82350f4500667bc84f30031021657d801113ba2d7c2e8820d0f160f7a040cb5f116e0cbc43c407d8f1a13f203bcb5f105a106a02fcb0300bd00465b68010809f013c5af40198d2a0062004c0770b461d1c47b83a912b608c478387d3145a1a64038800906a9007e516869900e20b7c004c08700f20024040401b9e0e0214052801b003e23dc26589eb014e01f403c80b8810b3c1c05288f713d61a6403882df010e01e4040876f15721d92041c17301862d8a040cfa7020101f67d2808e80f33e9408040779d4a06a2038cfad012d01be251809e80db29f42e9406785ce2db2032ca9d01a9))) (q (ReplayFast.packedGroup 4 0xa453888bd0142203406c8014800f000401a8b6c80032d940088007002600040048785030500260048013000e00043ab875916be223c02b8669130e2c1c1dd860703e100265b3801d000e00045b182bd13fa004c008800916da01741bc80530eae14245af881d00360cbc21880cd037e03b401b845505de0b3c52a82190ecd0006004801d16ce00444e3800716be004c1fb8b6d003e1e0c3c288a7157e1ed45b1804505b627fc000807f04d60a44010800906f2142400d802d01da0bbc11b4021930e093200fc00716be2074409801f00122d7c003881d00be00444e380130cd2261c4718767160e0eec4fd891f042a268c2f485aa803f00745b38b5f000e0acc009881d015a00445b683f70012142400d832f086219a44c388e30ece2c1c174878101fa00cc146802304cd00765b0801b800e2d7c009801b0f061e141ef401b96be0bb42dd83de8013001c5af801303ee261c4718b6d002e2d841de8b6716c6014c15e8009116e0cbc1264009960e2d7c334881d0be6252420287810756002413b83b90a1e122200bc01918522c1c00889c70aee2d7c334881d0be6252438684ab002e146c37480290cda06ac30f87c0803300444e3857716be19a440e85f312921c3425585070dd200a44a287c0802f2c1c012400980222d7c0048b0702fd) (q (ReplayFast.packedGroup 2 0x1e4c5b38b5f000217240dc80a3000a192401e846708d208744c38018800b00142cc8b66800f000423484670b9201342c5400580022d8c0dc8b670562001c5b6805d00022d945b180050b92192423381b916ce11a402a80110662271c006851d041e0a941588b5f0442261c3348767009e1b7c4a486eb0086) (ReplayFast.packedGroup 1 0x2d94000800316c500065b3800916c62d945b6808f000206e42e480a3000a013432480070a26003c00b88e3001500265af800511c62d945b18b6d16c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008204000004040000400000000080000009020000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008204000004040000400000000080000009020000810200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008204000004040000400000000080000009020000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 77, 84, 87, 115, 154, 174, 182, 206, 213, 219, 229, 235, 250] 0x400082008204000004040000400000000080000009020000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
