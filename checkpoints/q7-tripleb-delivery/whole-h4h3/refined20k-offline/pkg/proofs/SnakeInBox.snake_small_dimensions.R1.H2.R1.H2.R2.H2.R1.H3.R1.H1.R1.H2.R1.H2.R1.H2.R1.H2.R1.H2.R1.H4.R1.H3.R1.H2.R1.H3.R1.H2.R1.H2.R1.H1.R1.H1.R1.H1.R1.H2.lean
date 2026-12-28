import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da39462865)) (.fork (leaf 0xfe1dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be35c678c7)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21b42682d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc8589310)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21e434867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f89d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb8569236)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x124898)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4d897) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1f63cc758e3)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2b45288d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10915f) (leaf 0x122894)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x72064)) (.fork (leaf 0x1141a1) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xc157b2f4)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21d439865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc54839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdd5b3364)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0xde19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ee1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x121812)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba35462855)) (.fork (leaf 0xf61b43584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x87)) (.fork (leaf 0x1822844f821) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbd5732e4)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdb5af24a)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b6354698c3)) (.fork (leaf 0xd219c32849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x104a07) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb4561234)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c434851) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2e45a895) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce19431843) (leaf 0x123896)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d452825) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1962ac45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc4d82302)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1da394568a5)) (.fork (leaf 0x1722d44c839) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe05b924c)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce1a433863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422744681d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x420740c815)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3946686d)) (.fork (leaf 0x11018f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xca58d240)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e636c69893)) (.fork (leaf 0xf61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4c821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3b47586b)) (.fork (leaf 0x2022043e879) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xba56d236)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd95ab248)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeadce252))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63cc7587b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb255d2b8)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba15426845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x10218428821) (leaf 0xd1d9c336)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235c64859)) (.fork (leaf 0xf61ac2582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc357f23c)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a839) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62744d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdf5b724c)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e43a839) (leaf 0x1378be))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1da3ac728e3)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xce595242)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d61bc35863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5a034)) (.fork (leaf 0x1822844e891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x18628c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbf57723a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea19431825) (leaf 0xdc5b1360)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021f43a83d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb6565234)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61d439833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd5da4246)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1b43582d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x12222408809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744680d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc6d8623e)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf21dc39837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1171b9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(bitC h 27 1 5 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1a433863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1101f7)) (.fork (leaf 0x1ba2844e895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1a233c668cb)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1942682d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x120890)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844f899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1181e9)) (.fork (leaf 0x2022043f879) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb956b236)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd219c32863)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd85a9248)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e234467851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc758db)) (.fork (leaf 0x17e2844f88f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x138840))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb155b2b4)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2b45288d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4768e9)) (.fork (leaf 0x16a2744a893) (leaf 0x140850))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd159b244)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11e88c)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12689c)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c66891)) (.fork (leaf 0x1ce19c31847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43a869) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c6689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xda19416825)) (.fork (leaf 0x1762b45582b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1a224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xcd593242)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4f01e)) (.fork (leaf 0x1822844e899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14624c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x11d80a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda19431845) (leaf 0xdbdb035e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021f43d875) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb5563234)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2f45a895) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xd4da2246)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b634c6585b)) (.fork (leaf 0xda1ac3284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14620c11803)) (.fork (leaf 0x10f1a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2744688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11f88e)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea394718c5)) (.fork (leaf 0xf21dc39867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe0dba24c)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1a433847) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee19c2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac678cb)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1161ed)) (.fork (leaf 0x12223c46889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xcb58f240)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x85)) (.fork (leaf 0x1c22844f891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2022043c841) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbc5712e0)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x115197) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12581a)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021c437831) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1942a845)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd2d9e33a)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xc3d802fe)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439855) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722d454839) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdfdb824c)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c64851)) (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c63867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x114a27)) (.fork (leaf 0x1a626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xcf597242)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5d03a)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d638c6586b)) (.fork (leaf 0x15224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xc05792f0)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x134838))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdcdb2362)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21a433849) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11b806)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc31833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd65a5348)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1da1b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x10f18d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758730c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2744d895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da39452865)) (.fork (leaf 0xee1cc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1de39c678c7)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43282d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x120810)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7e881)) (.fork (leaf 0x14227c4e821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1161e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb8d6a236)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x116a2b)) (.fork (leaf 0xf61dc39863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x20238440861)) (.fork (leaf 0x1722dc53837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd7da8248)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e234467891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4b88f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb0d5a2b2)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2f4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd0d9a244)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec35863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x79072)) (.fork (leaf 0x15629451883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11e80c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc4c839) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12681c)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x121892)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61b43582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbdd742e6)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xdbdb024a)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x10a17b) (leaf 0x139842))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb4d62234)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2d452895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd45a1246)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b43582d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11f80e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ea1d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a839) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xe05b9370)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1bc34867) (leaf 0x128820))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be36c678cb)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1da1b42682d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba1540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x11318f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcad8e240)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c69853)) (.fork (leaf 0xde1b43584b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5)) (.fork (leaf 0x1822844f891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da3ac658ab)) (.fork (leaf 0x2022043c871) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbbd702de)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd9dac248)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb2d5e2ba)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021c437869) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xda19426845)) (.fork (leaf 0x17a2e45a895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3d479873)) (.fork (leaf 0x16a25449815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd259d338)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xc357f2fc)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdf5b736c)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021e42c839) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1ea3cc728e3)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xced96242)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5b036)) (.fork (leaf 0x1c22844e891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d638c658ab)) (.fork (leaf 0x13224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbfd782ee)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d639471863)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc5a899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xdcdb224a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635469893)) (.fork (leaf 0x1d21c434867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a472869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb6d66234)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb215c2a853)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x141852))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd5da4346)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x10714b) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc758723e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21dc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148689510))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c31847) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1da1b43284d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10d18f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc9d8c240)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a432829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844f899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3b4758ab)) (.fork (leaf 0x2022043f871) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb9d6c236)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023846e8d1)) (.fork (leaf 0xf61cc31833) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc4b837) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd8daa248)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x108a0f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x20230440841)) (.fork (leaf 0x15a2944682d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd1d9c244)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc2d7e23c)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822e45a899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762744d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdedb624c)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c31827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xde1ac3382f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a228448889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xcdd94242)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d61b43582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5702e)) (.fork (leaf 0x1c22844e899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x18624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11d88a)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xdc5b124a)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469853)) (.fork (leaf 0xe21a433849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43a86d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb5d64234)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61d439863) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2644b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd55a3246)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xda1ac3282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x1131a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744888d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc658523e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea39471865)) (.fork (leaf 0xf21dc39857) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1141b9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba372)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(bitC h 27 1 3 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba36c6a8d3)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21bc3582f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee15c1b817)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xcbd9031e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61b435863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7)) (.fork (leaf 0x14227c48821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x12622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbcd722e2)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e639c728e3)) (.fork (leaf 0xe618c29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e440879)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12589a)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x102a03) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11a804)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021c436869) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbe15c27847)) (.fork (leaf 0x1722d452895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x123816)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646a859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b452825) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc4581300)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d432855) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a899) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xdfdb836e)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c234467891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1da2b45582d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4778ed)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x122814)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6604c)) (.fork (leaf 0x10e1a1) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d638c5586b)) (.fork (leaf 0x19224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xc0d7a2f2)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc5a839) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e2744d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdd5b324a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 37 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a433829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb7d68236)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61d439863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe619431823) (leaf 0x124818)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21b43282d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc7d8830e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da394628a5)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x117653189bf162a26ea22dc8e911d60ab222bc815101e0b2a229c61914a5114628284d2889f223c4438a6e85e70bcc17a82a2889b1874529444984c20a8a223c5050a0e1b4221aca5b0a12023c0e744338a12134a218c82b105e0ab2217c4d305db0bbc17682a2885b13b435b440f94be294c205838d05460844144440b94a60e34201c08101a51006529838d010a034a182c2b505760ac217bc2df060a0bdc03d43ff9df23c221d8c3b11a7d0ff61d88d3c87f70ec469d43f9876234e21fbc3b11a6d0d4e1a98c5687eb0d4c62a43f386a6314a1f8c35318a10fbe1a98c4e86df0dbc62443ed86de311a1f5c36f18890fa61b78c4287cf0dbc6204385870a30aa1f2c38518510f8e1c28c2687c30e1461243df870a308a1eec00b18350eb61d68bc887b70eb45e343d9875a2f121ebc3ad17850dc61b88ba687170e2c5cb43d587162e521d2c3a517110d761d28b8686ab2de41aa835d16d50f4e1aa8b66877f29343b343bd94a2172a1ddca510b090ee6526857a821f292c08740879496021a027ca4f009d0ba617482a2876f192c3268a6e876b29843ad892d1215024e04982a287670b7c2d488350b3d0ec669980011a6906160c28a56875f23b447782ac874f2e7c5d083878b6a2962048c5c90122296a1c2cc1f05e230821b7cc3d187e049e0938a5686b330b454b8c2e86a7312c1838c4c86a330346058be315262f92005c00b17f23022005c3af07620eb45e583a9177a0e9c5d6838b173a0e1c1a9835906de0e141a8800b1e0e3c14596400b80162cea1a8c35116910e161c28b5286df0dbc5b0435986b22dc21a9c35317010e1e1c38b8e87632f7c5e743af875a0ea41b88bf517ee2f8c5f28bcf17b62f245dd8ba7173e2a345d0435586aa2d5416d8b5686ab0d545ac43ad977e0be45e043a986e20e9c5d5437187520eb41b8835d06aa2dec5be8b7516d22dac5b28b5902c62d5a1d6c3a517150ea61c58b98874f0e9c1d2838717190e9e1c58b9a874b2e0c0018b8487172e4416f8b92870f0d4c1b88b7e86a70d641a98b6e86b30dbc1ac8b5e86df0e141b78b50870b0e141c38f051e062caa1c3c00b16710e161a88b4686e30d4c1ae8b6c86a70d641a98b5c86b30dbc1ac8b4e86df0dbc1b88f031e022ca21b8c00b166d0dbe1a88b4486bb0d4c1aa8b5a86a70d641a98b4c86b30d641ae8f011dfe2c9a1aec00b16690d661a88b4286ab0d4c5a5835506b23bf477d8b2286b3002c598435586a22cfa1a9c35306aa3bfc77e8b2486ab002c599435396820d465278b3c8017292c597400980122b4c005434980122b44005432180122b3c005431f80122b34005430980122b0c005400780122a9c0054005800a29fc0034307800a29f400342f9800a29ec0034003800a29e40034001800229dc00142f1800229d400142df800229cc00142db800229c400142cb94a2293453542b1949e292c53442ad949a294453342a39496293c532429d8016292400442998016291c00442978016291400442958016290c004427b947a002a13cca39001509a651b800a84a7283400542519412002a127ca07001509364d3800a8497269400542499342002a123c8c900150916463800a8487231400542418f1e001a114c78d000d089e3c48006844b1e1400342238f06001a10fc74b000508763a3800284371d0400142178e7e000a10ac73b0015084e39c800a84171cdc00542098e6a002a103c68b000d0816344800684071a1c00342018d0a001a0ffc683000d07f6340800683f719fc00341f98cc6000a0fbc5dd000d07d62ed800683c3176400341df8bae001a0e2c5d5000d06ee2e980068373174400341ad8b9e001a0d3c59b000506962cc8002833f165c003419d8b2a001a0c8c593000d06062c8800682fb163c003417b8b1a001a0bbc56f000505ce2b5800282c7159c0014161800e15940024153800e158c0024151800e1584002414f800e157c002414d800e1574002414b800e156c00241398006156400041378006155c00041358006155400041338006154c00041318006153c000412f8a820022096c53f001104ae29c8008825314dc00441158a6a0022086c5190011042e28b8008820f145400441058962002207fc4af001103f61d3800881f70e9400440f984a6001207bc251000903d6127800481e7093400240f184920012077c2470009039e1228004819b090c00240c984820012062c20b0001030e10380008173081400040b584060002059c201000102b60fd8008814b07e400440a382720012050c1370009027e09a8004813b04cc002409b8262001204cc12f0009025e0968004812b03fc000409381fa000203fc0f5000101e6079800080ef03bc0004075814a0012039c0a3000901c6050800480df0274002406d81360012034c0990009019e04b800480cb0254002406381260012030c0770001017e039800080bb01bc000405b80da000202cc0690009015e033800480ab0194002404180c6001201ec05f000900ce02e8004805f016c002402d80b20012015c057000900a60178000804f00a40004025804e0002011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2426544eb89d62952277c00909dd1ade53189cd11ba26e2358c32915660caa351c06500e60c9a30bca530c2e2b7422641ad835a2952053c2f9014d134e2698a6289bb137453146a18da6296a34fc6cf14b51a5635d8a588d231ae452c468f8da2296a346c0010e991a2e18f89a88d13242453043218642283a29dc3490a75035e06b8a528c2b185452946878c2e294a342c70714b911b6458846c841b000410643bd81220ef2341c30911951a063f08a5e8cff0bc408043ab86120eaa33cc3070d1919de16f807a81a3034452940db81b6294a069c0d314a5035606a8a5281b3036452942898512297a018c2db0061062e0c58a56850f0a1c52f4255800a095209dc3070275061e0c38a5680d7000c03541d383a6296a0eac1d514b507460e88a5a83af075c52d42918522297a147c28f14bd0a2e1458a5e8ceb242c5304673921a2982337c90f14c1199e3ec8a5e8ccb0d2451d46638fba297a32dc9bf14c519660048a408caf26dc53146558d6e2962326c90514c118de4de8a628c6b26e453144d589aa298a319c63514a918be16f859e8a9718bc52a45438c6e295221bc63314a90f8e004854287b310dc21e8a6c874b0f8c1ec8c15182e0d445fc8bff17d20e945e743d997f20f620d1cdf30a9637d20d0c32908ea0cd419881a1034629b2139c26d04e60a8a325c50d024a178231cca570232064c0c7449989322982318c8b31011177e2ef8b7687b30f6460145d58baa3b32314c5d51d950e9e1d38ba28b9317245d9462794b216c430e46218fb6297a30eca590db61aea30dc97512f2130a30ccda5057a369a309ccdd0dbe337a305cdf310ca37d2303c8af14a903c652f828901e20a2a302c0050561180e68c85e71a2d18066758ced19ba337c6688aa5199117fe6d288171b4d17f63668a5a851b0a3452f45fb847a10a22fcc125084d17de52f829115060a322faca5b0a1a02340e745838b0629522f8c4750be117ce45388788be30b441be83128bdf118c2138ab3084906360c68a568bdb27244e28a6e8b5716ac2d28a530702034a228c45114c517ae28681ce8bd3126c0a0846e8bcf29743978a548bcb171c31745e38d2e1a6415645e1893e15aa1eeca5f12f61f821d4ca590d7e2bcc35d43858cd21ada1b8c095018a0a8a1b7c83510620ab21acc335066229b21a9c87d161e21e2005c3590bc20d4c1b7838b18760e140058bcf06e22f5c1ee835117d9002e1ee835107522fc4603800b183917862e98c6486b331dc63a85e106b2319a2f0c38b186e0fb41fa83e58ba6318a1c5c3e50bc20f64603838b07522fca2f0cc1907b22fe460143d987162fbc5e783a586aa2f4a1c5c35506e22f621aac3d90bc2178c1c583a50bbe0d522f1c3a7174917862e48bb48bbf29545b9858316e9177669280071a4d176e6af80051ac1176652a8e2d118238ba2ebc5d714c23a7c4c48e9c8baf297c74e848b1d3d17565308ec90ace3b1a1edcee906923baa1d6cef100123bca1d4c37117ba0eb42e483a917710dc61ed85d5074e0dc22eac5c9176d0e9e5cf8ba1074e021452945d398b2297434d45d19aa608fc6a841cf839e296a2e7c48710f1172e08d8193031917265d78091176116fe1698211062516d616582f90561167644f889b14dd15be2b789ab09b9166e36d86d908ad16664118a6e8b2f2004405857f0b260b2c40d8a6e8b2720642c945958d7a29622c9c81f059516465308229044a2422166c2cd102e297a2c7ce8108763a0a2c6ca6112162bfc48645858af61b9c256457b8dd61bbc22b4573859e0b141584571811a0ac2174ccdd19be1bcc52c42e585ca0ba20ecc1d914b515be2b38a6089b31364531456d8646039c194456b847a107a2b4c8d711b20ab22b3c9df14b1159652a86330abe158e31e82ca8ac31c5438c8a530086035213cc61b14a50856123821504f229ba1e8c3d1079e0a8a2afca550c6606e4317455d920e29822adc6590cb629ba2acc92f125624a449682cb0caa195c53745579d0224c4741455588522a6c2114553914e22c453745519456212443c44879092121a2a7c9f708fa296a29fc4950a7d153652e87290e0d152e43688690595085e52f87e5042e1f722a4ca990315151e6498ca68a8b18fc32084f28a8322cc442453f847a0aca29ecad90c71130e4f284c28a73295c0c78a9b031106b60d681df0c690906758831f1d6507160e28240867337cc19c8df48a6f0b5426c453593ca27c4256409181222952291cdc91bb5147671d83091c79145676985148a370f0426944db957a136a28cc6d514b5145e52e8a2b0e0d13a62748edc8a2b13a476d4507925624a453744f393da278453744f194ae105c209818a89df287c4f6872d148113b63b18a6089d7181431a44e99dae0c8476c44e58c5e2952270c895116e21f226bc895096112ce42284b28997286c52044c583fe0b2a261c9f114dd12ce42182ac831f063c52b44b1916621f2257c1f504060b2a256c811102629ba255c9e313de29ba254c7751001090612082ca89331d7c4e58906891f10945598426890f211c156448586421472241c4d714c511fe12e8257054511f652b8125092e0612224c267089111de092841e88d311a439e4475866e0ccc15841898312295a236c009143a266c4f68a4088d31b9c233c6e508ad118e4028b03101111864e789d10615) (ReplayFast.packedGroup 6 0x752432c0a901561e42430c1ab03521e1242bc52f03192156335893f0c99213e281850f0cad213633d86a09097266432c482d9322208e4bb8970903f064c2c5480394a600ec07480d48ffb093c53747f381e21fc63c6816a8fdf03b40758a6c8fdb2bdc34247e98122152a3f2c74f0ed61a323f0c7270e5a141a3efc55f086e067c3da47dd91e20f3453147db824219fa3ebc1250a1a192c4048805047e128420f47d5811a074a3e9c30708e91f3e52987150c7616b444a8452837706ec0fa86328b5f294c2d7863b08a51f2616584570ee2202a3e3ca610cde19cc3ad866b0595089e33982270ab91f0e44488930a0d1efe33586908f7b1d4c34647b98b761b6c3dbc51915ea1a3a3d4c8d10f51144e28485130cad1ed6496892f05951ece2db8558878f0f1c1e08a61139a18d23d8ca570a5e11f23d5c4bf0f551ebe1c38a528f5b179c34241d994b6075c54781d88a93295c2a481888f571e2431a47a98eaa156a297c1f103e629b21dfca5f0442262c1df852f13191e9e108820c8f4b00d4055813f00611e8e11d820c8f4301fc03c84d28f3f1c6438a8a530152102a3ceca630a12134c3cdc1ab03520a8a3ccc7270e1e1a123cbc193032e11d23cac1ef0d091e4e08f867e8f230f2c1e482a282cf059c54e81688f1f05c43c6c193032e0ac23c5c7cd0faa15723c4c56714c11e1e08182b08f0b09d413b82a28f07237446f82ac8f0323743bec7750d191de61c7889714bd1da619c8e0081b7294c06d8a8b01a91cce52980e30106035a384ce5f1ced1be672f8e7087f3393c71183f88dab37e470646d39b9e37a2368cdcf1bc51b3e6d58dc08d9b0f546ca46cb9b0236522eecd811b35176e2ee85da8d8b338c67b46c399c633f235fc5b519991af665b8ccc8d7732dc66943ef87de329a1efc3df19091ae66358c848ce30f7c63f465f98d631fa301c5d90daa39ca2ecc5d90c061b4c72845d98bb23982301c5fb07f21b4471245fb8bbe1b3c70745df8bae1b346fd45d78ba21b2c6f245d18ba21b146e845d187ee1b0c6e143f787d21afc6d643e987aa180c6cb43d58ba20f541f483f71a9117462e88d8287ab17541ea86bd1a1d17562e986bb19f1174e2e686b919c917362da8671199d16d62da85fb197116d61f785df19510fbe1f385d319290f9e1ef83ef19010f7e1f383df18d90e7e2cc839e8b170b3c40e8827058a16d22c4c7330df114c646185cc8a5f230c3b444a7933a162a1ffca350b110e8e519865e87430e8c1d04113894e044a029c53100a504462978110811314bc044435586aa1c221d3c35517fe0e9c2eb8c1287cf0d541f383ff1801090612085d48e07090438146fd8dfa1c0a3b9ce7f1d1d1d9e73e8e8e8ecb39fc74647619cfa3a323acce571cd91d3672b8e6a8e9738641fe47499be2381a3a3cdef1c0d1d166f88e048e8737bc70247419b92377239fcda11b6d1cf66d18db68e7736846dc47399b4636e239bc3f31b190ec668183b08e6b34141d8472f99b633ba38fccd919dd1c6e66d8cf08e1b32bc661400b80163282385c00b193d1c265ff83e686ab1c241aa8bd48e132f445f543ad9dc20eb21facedf07590fb67708ee487cb3b7c772438b871632221e9c38b190d002e1c5800b19150e961e98c6e87171c241f283f507da0e941c58c388e130f4c639470587a631c21d6cee3075913a676a84e88bab3b142ea47039d861752314cec10c511c0675f862884833a6c12046fd9d3209022e4ce970b911bde74a85c88b473a4c2d146d59cba17663698e4c87fb38ac1fe43fb9c520fea28ece270a3a176471a451d8a3a390a369c6d10da638842ec8e308da7147471f46d19c161b3e6fb86cd9bc21b2e6e686c59b7e1b0e6d486bf9b26180e2e88d7e87e7353c1f943f19a9a0fc21f5cd4b07d5176e6a383e88ba30fdc30185db1a8a17446aa45db8bb6358a301cd6f1ae10ec668a83b087c3344c1f043d79a220f5a2eecd0d07a90fde35e83f70bba342c3018d1a8bbb177469446bd99ea1aee67086b9999619c665a85fb994a177e64885d398fa0fbe1ef8c6887cf30441d343df8bae174c1f783e71862303c1ef45d38ba631722ebcbfd07ff2f445f3435d96ca0d721edcb6306b90eb61ff83ad07b63bba1d6c3ad1ded0ffe1ff85d707b63bb22ebc3ad1de909061208eaf0bae3a92120c2411d7117262e48ead0bae3a8a2e4c2411d6d168e2d18eab0bae3a822d1c2411d690ff61fe85d91c710ff628e8e4687f70fec2ec8e3687f7147472243f987f2176471943f98a3a39021f9c3f307f217446ae43f98bb635aa1f9cd6f1af10fc61f883f30ba2356a1f9c5db1ad10fc66b78d7687d70fac1f885d11ab10fc62ed8d6687d735bc6ba43e987d20fac2e88d5687d7176c6b243e99ade35ca1d8c3b107d2180c69143e98bba34c21f0c3fd07c2180c69043e18bba34ba1ebc3fb07ae180c68f43d78bba34b21eac3f907aa180c68e43d58bba34aa1e9c3d307e60e9461a83ea87a7174c63043a7874e0fc41f483e118650e9e2e98c5e86bb0f5c2e483a707aa0d741e985de8b3f19c452c459991822952234c6d70db61b7436c85970ee20b2c2bf88050b261662003c0070e1e11a2217ca630a0610ba080c2f1028e047c080455b80021ddc3a6455985be168c2cf44cb8a0617ea16bc9291256156c2ac407b85be020416b807a8013))) (q (ReplayFast.packedGroup 6 0x426084868895170c4c545830c92c7258c5304a91861229ba2fec7290bf92a363bc887a94fb29f453047af8e2a2962042c0850f5d2a2623d8a7a950726b400182b094ff273c4e04a7d8d122bc43374a7b808605a253cc121083d29de04e842294eb1dec3464a73939a270246ec8dd0f7929c638981e094d7297c1c6886c94d308843aa830a933f29841568783133d299e46789f31381292e4678a4a94cb1a142f3818e94a329640848a508e33294c38c803b01a9294632a89cd14c1293e526816c8e271c4c38c816a828b045c0a2867e949b167c5304a4b93e612cc4e04a499b2236bc6d885ff1afa1b2a523c9cd14b12916069806d01a9158e31d856294872734530409982d202640b54a4194aa10dc5708542947f225443e4a3d94be08641484a3b85a608ec3d34a3981f20ac203dc08f00f528de5fc8350946b22cc43c4a3394ae046c0c9818a92130c1c16548df8f061ef21edca6107b639ec3b989db11bd0e964718c7b14ae319c4a683a51906325a483c3db11bd180e483890906ba23c447186028e97241c3a543f99212241c1fc45a387b6168a2ecc8e31212241c1ae88f10bb239da28ec9070a391c1647187048bb723c42ed43d591c623c41ae83d51b350fae47883ea8ba7238c1ae85d319f90fc647883f08e6f23c439b43d391c60f4a516c8e307490f7e1ae88e307bd0e2e471838a8ba30d7447888e30ba2378a1f4c8e311e20d741f446cd86ba238c47886cc8d7f238c1ae86be8b9b238c1ae85cc8baf0d7447888e30bad0fde1ae88e311e20fdc6e0467186ba238c33845d591c60d742ea4a2986ba238c2e98cf687df238c1ae83ee87cf238c1ae83e686a3238c1ae83508b6b238c1ae85b519a51c36005870c8dfb0f6c37e424187b60902381c3db0e0517261ed85c88def0f6c37b475992121d623a6c9090e990fee48383fa87fb241c70d83fc943b24247294a1b92123952451c8a30cc9284e091867e941f212443c4a0d85460b9411d8322941704940eb4a098c0232c465d4a0792ea25e4537483b8de21bb416540d981b22a0406b4839907220ec15643439b4a162c6d3403794a60e0c01b80d2867b0cf41a18a6c940b097c13282a29407298c4fb865686330c6418d81ce93f330343218c0a874f372c19c83a693d3296c286812503a1277e46787b50ce5276e7448e8b0aae39bc73a42b99d0226b474142b7856e0ae453649d5915a22124e8c1250319271627487010a2a26f24dfc39905a20c8a252c49b094a25764bd89708e171d542ae400b91c61c2c005894d18f1002e1e9800a921339243ee8e4a91c730b4530859f185d0f6e4718a5686bb24241ae895d14a615e41ed490994be0f6c023835c91e323c44848a5e920f387c70e8907071e294a4decee7075926ee2e0862e9373019403180d6936f125423749b5847a26ce24a841e9363069c2a549ad927e24f416549ab872a0de24d4c0910b8e0c9a4d3c9f511c227024d2c599115e0cb242ac85514c11286250849712e1268e4598a5493430e041bc499f8ea615724cec23d07320cb24c6ca2511aa27024c5c03500612626529838901da035a4c2c63302fa152a4c1ca6114be0b2c3e3875b04521a021c3c3870b660c4245bca530c7a15dc45b8adb0d0d18fe31f864114dd22de45b8a528acb2954165857f0ac9260652a863b0b7618ca4bbc3990b32115c36e87c892e7125c237400993e200223dfca590db21efa4b7ca590db219ac2ca496d931229824b5ca57024a2024405858309420612101c65504061a52452c23904190e3e452838f14bd191e01c80308c8b191c3228a6e91d3297c22b88e9059525a620f8427046a0284158408b8a0a137a03ec08b00f9259e4f7800892cb0c6418b8554859f0b3c14346e199ba1b8466f43a79ba6379c6fe435594b21a44577869486a30d541a883a692c7273452c496181061e324aec3db008a0d724adcd851b311a8e06b80d30d4600f4158495792c6257c31a49559d0224fc741495381ae00f4069494d991a066c64743459be60d146fa494b9cc639d24a4ccb31975249e3458a6e8dc733743718cde83ff1a3c0ff85fc80132664004492194c223543af897b1189247e11d841e8ea31d44346491b8942295a487c8f90ca924364028b01100d242e2bf8804921335042768d42920f38741c98e1e920b33743768cde8933298446a897b0cd6126236ec59908c615fc52a46d78dae1b72426ca5b0db22132481c5a90559240604285b301a523f66068c0b01c603a415848fb84761552102c2050b2923de24e83e28dbb1b74537407d80fa19da478cd410442350a477c04d0f4923ae22b82cb0edf1dbc40548e98eb6198a473ce791d1123963bf899710150d361a682b091c73a9c2508ea891bf1bf437b84e90e020f9428a83f491b71dd43a988d70d19234e36d82ca9197264434548c98b5218ba2d8c5b110a5231e2d2862e918b1574102866e9187081c10086a091831d7c333819d0d0122de2bb863d04f1229e530897b119a226a2deca550c7616f431948a18b8618ba44fc5a90d21078632a81e10b292096412882114dd226e53087b50f8d1f5e23187d68f731ee452d48978382071c0c248878fd20c8a441c7c10f7619ba43fc0a901560a8a43bca5b011a074443ac07100de0362437c99112ea25c23abc7570ab521b652f847b00860a22434c1d31532) (q (ReplayFast.packedGroup 6 0x2e4653189cd0c692e3e2458672956b2ad414341d981360762039c0a30561015e039805701e92e361ce83e29717296c09281d88143028404e8170822f045c081867e97132ae46c84b879d9e143c768460199ae18025c2c5e70d0913165318a2711c2196a0fdc14d02c207ec52c87150caa16542d684c495af114c56b844c840b081c1024b838dbe079c52d4b818286295a5bfc655095e1a52504ca5b1992335450442bb807e0aec5544b7d955a39e25bdca61125a19ba547c6c50bb5025e04b80a303b10cae1958a8f06591f5628487d496f333740f18cde96ef294c041838d01b12dd61568abd0d190f9e5e78a5517f227e41f34a37946e2f3a596ccbd19a22cb229bc5090a6d2dce459880c96e31c8c6ce4b6f907a1a325b6c2a316d7023c1914b6994c225ec337485f8b8e217a53cc791047a29e256ec27908a62b5402381ef02d12aee6d285731b4d207e1eb8ce719f518766d289091b4d027e04f82b0864b0c8c55d832487e7187440f43d7963a0f5a1f0cb1d07e50ec658e871b19ae0ec4675873719fe1cfc1f085230e461d0c6ce874b1b661d846e38add120d176e58e85da96cf2c741f04735963a1cd25b2cb1d07610fa658e83e88d9b2c7436643f7963a0fda5b1c2d106460c9c1cd835886db0d9c1b6832296c30ac423a821906212d7e44a888496bb0b144024b5b8cd6158a5acc50d12db0234193448b92da122c52f4b57857a0a2a5aac0850c5d2d4e5a9883b0db207625a9c2cb10761b6c0ec4b5185a608b41064b4f91c22d364cb897096970ca41938599047e202a5a4c583009a268c402496186260c3c10c8960968f138c2738b02968b08f42658097083d14ee273853a9687294c01d80da89c328bc2704b4195fa2cfe113820705952a4e41f8a92839b07340e5818480bf017c03081ce967b04942154b3b865a01a41914b398a06143c32d4b3786fa0b441bc494999d618043098948966b273452c4b33888611141584b3190762962482c90514b12cbe6d288271b4d2cb66748cb10d792cae72c8e62950711145414881911a2202594c0850d212a0e2218a82964f025c21445678ace197a592c125153129de48d89971609047608e8a769647127c5824b2185b2195a58ecd0903de341a1c5c38b18f6320a58bcdbd05b236ea58aca59139a1952586c6490c9e0b2a25ac789096a196a585c8d514c12c262e3898481cf0324073831081f303e407983108807294c151887f080508be117820c960f020c068807306212c16282847695fb29843448afd0ce52c0e0cc819514d92be646a89c08b4f169c3174423802200343c885050246108a56fc97115f12b766eb8e891bd639e47008aeb15592a9663386b9192e32644a68c790cbd27f64fe8658943727d44e6898c903f080c16547e18e5218ca305cdfd1bfe182c6ef86d08e5f20e453f45e19d0a17221e6c503079a1782190c9d306411c6e397871b19ba337c66a8cc9154a331a3e9ca61139a15723b1ca59139a0782336c00f002a0b9411b83990645159e5fc8bcf06a10ed644d8a610f6a159c57989dd0cea0ed43b182cb0fa60c4a2cfc66d0b3e19ac40f816c8fbf29543f087de910f295c19a83310f2e215a3acca610a0e29bc4e986888e9b142444343fd87fa1d621f5c3fd0e990f5e1eb83ea87a70f4c64d438b871632723acca1b0eb117ee50d8e688a3b14746fc8e1287e70fe4478835d11c617ea1f8c3f111e20fcc6c74a1d87e2362a391c3f11b11147628e8a1c87f7385c1fd41ef94b21c8c0f78a529563053456f4a7f826e2b7246fc13711bd277e4ef8a60908720cc53f47198e2a1c620a2c103028914464fb8a5b0a22282a36ec3990db91d5e46887568f331e6452e478190861e02452c5a90c5d17e628285f884db09b445242578792095a4b3c8411141242640e8573104e242246ec84711b9163e7408e830b1e2ac23edc3c50fb516e62d085b90c5d22e645c89668fdb1fb452e4b01819a03dc2104aff8b6e168431747a990621ea2043c085010d1ae638286b895ef0b444ce4af593ee18da578c3c3078a0a8a53fca2b14fd2bbe1e8820c90a71d7c4ee885295db1d7c52f48a587862292575ce1507f52b7e53087b50cd61a223a5c74b0e9926f65698adf14d91c2672c8a610e123a2c38184e9137a145438085c91d0a3a1c2ab8e6f0df12ba650e8e110a392b9e49b8e8295cb190c52a486990d2296a56aca5308a62b5413c401d803e007447e8a5313f229524edca611cb2398c73d87730dfa13a44de85150e02276c37b4ae18e5229524ebc9d70cc92b7e6d282cd1b4d2b762b48adb8eaa1a32569cda71b4a0b24568c5ff14bd2ae66d28ab91b4d1b5636a83f88edf22b43b74a3194622972567ca551166152a566c8b311222212563c96d12e12b160b88a8502dd2b0e2d282e081b3036452940f581ea0ac2560ca5b198e184c6688ce69567125c2128ab3152d172e2e58a56957f107c0778426957b20f442082ac85c321042e2862e84af0b841088257114918066768601198e334255bc3c30f451b8e10882928dc31b8437182ca956311045364aaf99ba20ec66f4aa994be0a34554828a8083010402b80d0955b286c7334aab8e2e261c3324aa784422a2a54fcaa9061d2a6624b841e952f125c21347db828e1f6a54aca610b3e1932549c9f7138113b61948aaf064d088611084ed14bd) (ReplayFast.packedGroup 6 0x2334530405794ba015c2be8a5482df05bc540816c9867024431943a5874a2ea2552caa517512eb66d88bac982308ec15148778b0614e23b1c97b0d3230420c1c72917fd015e52e8a2f14ba29640c1805714c1060e5318c3311aa2982084c23f16d50356526869080af313462a8a5d14ae035454d8a550d322e0452c8c4f14be010c629838305ce140c48d8acd18ae015c1b3836301ea0a442458bed0fba23542b487a315fe1e743238183169221dc484405798ae295c52a88b3159a1a645c08a5f00860e0c173850314b2015c46a856905be0ecc57f8091064615b411f8709100218ac3ca8a4512121e34147817106e61e84502405798ae295c34c8b8114be010c1c18a5913ba0b9c2818971091603d4143837304ca097c08481ef0ac21c4c04c80550e2a07bc1ba83630ac2291402b82b1019a0caa084cc590eaa29fc3d4823f16760bbc5b5879103521e4c3d08109084629343b18a8298b3178c16f83b30f5a281404881a9039d315e173886506ee02ac1ba80f50f46122c3ce88d517d9315606a8a5a98771e3452740d594b229746268c4f05ce140c48d8a550d322e0452f804307062b3461d872911ae29fc3ca8971047e122c07a828701320dd41b180d500ae0cb2629c49f14ad314634c8a7f0bc5313e5298acd14a9313652e8a55145e28d2625cc2d19cd28461c18292822b04540858a6c926f295c63d894d07d1016602c832c8e4328444bf872111451a2e0cd89370d1531261518c47940a191a12ac2550f1931165128c4391aa25725facc0d18162fd447e4c41949a19ca61fc39514d930f63938afa987730dc2f14c39847e1c2261bc5c111491d462f1875095f72bec3424c3597fe2bea619ca63144e2ef2618c0c3054530be3dc884d059530b63098cc88d8b1b142ed4c2b984e27745304c29800a2c32613c171149a15725e0c77117812dee66e8cdf03c7078c5bd4c258f3a06ac1b8428d80720a32302ccdd19be2abc0f381e30c09308e02e80d298431ddc2f1457b832a15ea60fc5fb1cf10eee2c183ba904336944108da68d8b2f9c36247019b4a369c5978700983b39e41fd8aac82e705cc30a41918322185260dc23f06492fc652b8c7b129a173255ccc6714ae31ec4a68bf094932eb455c8a48983300d45294c179b322fda602c7dd1809305660680ed1815304e513891b11aa2572608c56917d9303e446887a98130b441ac86b0980f0b441ac832c844708a41114c0592ba2982601ccff16cd30067408b331d052ffe38a86848a7b15942b1853c81eb297c0218bbe80b32cec02c80f497fb325c5d44b6d940a1e8a5b5c2e516d928f615a8a3c85df0bbc5b54bfb8b5226ea5fbcdaf17592fd61838b0c97e70edc3da4a8d977e2a341444bf18cbe151a5f7c0450086199a5f6cafb12e12fae5428afa8cf719ec497866b0db219e25f4c54719792f9e2a386bc97c30b44314c4750ae1145631485148d9f1b142ed86cb0c3a1b3a5efcd871b312f7627989c097b71d7c5b44571865a0ca4118857097b333ec1eb4a39865a2cec51c4bd7846e0c8a5eacbe314a629545fc89f90d7d0a461488a5e950b23344ae429185222a1414745d58baa176a5e9c3eb07f62f463b08aad11cf239c4834bcf919a265c57d895c979b3a0458c8e82979737546f383391bf915f651788b3179115ee0f5816a88cf15ec23343ff87fe15f24d3c9cf134d2f264468884978f0ab45e2c5c311492446335891097871b2c3674bc1903a1c225dfca5f07060a225deca63139e18d25ddccdd1706337a5dcca551176171c31948259b4a20946d3443385ce10ca5dbc6e914dd2ed652e8692976733cc54741918322114a1c2c5b313ba0e125d8c8910c291df63aa877c8bc31d8455685e0970f17244e24b7b97060ac24c0c8bf1156141a1a0c345056237cc1a08df4917b22f432c456593021592595c14f0ac9178673c8e631d1239d42f089c493bf29840a681510cd6277a3aeca610eba2dea58ec7550eee1a32111c2230e112c5e41386dc95ab22bc44248f18eee201a471ca25159909e656a82790af205a2366c6cd0d9d15d62ba86148e13201c56c880a8e03207416545df8e0214521edcb870bf60f6c59543f9970e1c221f0cb17179e328c1f0435d962e2f3c6518b1d07f223c41ae88e30bbe38321d8cb17170e0ec24edcb8713b52ebe5c383da920f2e1c483460399462f3c58b8b1d0c05176658b8ca3179e2c742ec46cf962e1b3a1eacca3179e2c741ea45d3979e328c2e94741962e1d02291cb170a450f7e5e783de8ba32c5c5e78ca3163a1742366cbcf19461b3235fcbcf19461afa2e6cbcf194617322ebcb1719462f3c58e85d68ce32f3c33845d5979e328c2ea4a29979e328c51443ef979e328c1f74351979e0d422a3cca30a8d16d66518bcf0b691c36651870c8017328c0058caf198913a65c384e88a2b2e1c28a4bad962e37125d5cca319592ea66518caa974f2c5c6e34ba58a7a18ca5d1c8bb0afe23aa2c2c8bb0b022002233c58508ce12b25d0ca6309ba2a8c26a4b9f8ac6187a469c6d911a521b64488a2f10f50fde52f838310d90fa66518b17179e0fa43678b8907ed27165c3870313892c6659982f913592a56526868916322a525cec48b02d529ee4bd8a5f091625f453d4b9b939a29625ccc50d16492e5e33487d2972b22cc43e46c38d860f5a5c9c5c10a31)))) (q (q (ReplayFast.packedGroup 6 0x29ba4ebce6f0bf639e44eb4a758ea629d2690ca53112a22da68fc23f0efe0c9a68ec47d031a00bc4b444a9915a12a268dc95308e934663c6818c9a2f1cb4236455b946a1a5c34c848688b7116c15684870ab533fe0378cfe9a2b1e5c4b04d1183263442689c4871435344608c818c9a1f2afc1584325847e1dd419245d38326065c3c682350ba53436518852b14aa28d452e88471092178a533c9cd107e299a685c6a915f91c9652e870f0e4a1a12684ca570282126c6704d0783c208141654cd399a6298a3ecca5f12f61f621c4ca5301060e2407080d0953f2a7c1864cff80ea2a7c67f4d058e0a295c63d8c831985335e65d8a0919ae2522681ca530b6622442294d01915a1dfc4004cff80ea01bc1864cfd8a1a0cba59dc399047a2cea5edcbdb14c102962c180a499f7294c52f8043148a1fca67cc18b14aa160c4558808961728e45858b3899ef15ec53645d3947215522daca370e0a320c5fe8cbd0b6a174c52c43c384760f0c5cc4cf59d120f9637b83e499e3295c0c68abf0f19325e5308a59040a325a5f9c1970076309a4e2ca550f6a2fcc2bf8436920719a4481457788ce1a520a7c14f0aee2e7a1ebc5cd07ad032e6648a28818f031c06581688ab30e5458141b983721562381cd7b19390f9638189c50bbe28c41f24c0587823012677ca63090e289431a467d96ce1d1433e4ced87822a62626c895107e3132673c72714dd339623a8a8a99c70ca42cc880099c3065c025854899b71dfc45d880099b329644e6869093af39941fc488f911e275a37cca7f055917267378e651cea3a2c38183e50bbe172437c8e8699a7141424145eb94b604942f540a5814a0612665c5e71995333e0478cae9187081c57188c2999b07cc5c643f791a20fda460c8c114bd0296052818a967b298c4e7873a857f143411e8b3c8567012c15f82b295eb2bd45314a97824a2a5a220c0f3199910ee220843b14d933360648420860b0ac4182804b056531be43f838306f12f1e4578878886310c45e34149829231ba665c1270309331608c81da998725345fe4b458a062d1265cc4f5023610fc2154ae795ce3a0265bc985037626b227fc4ff14d931066ea8e591796379c5748e0315d60fac6204bf3925224ac5f94b8d89fe2e3265ac5830a9532be52d8505024a073a656c5051679282e52d8505141532ae23d85e88bcb1ca42f24a798a0629e2637c14705452cbe1cc83788dbb205436e4b1f996232ec6378a588e7718dc58f8634843f087c5f646e19b221cfc39d8da51b4e2cbc6ce881d0e461b84654cce70ff92a062458a8117d92db65b682a28bfb296c50085fc99031c8c6404ca792f62fb2652c831106a178a3dbc7b714b5159652a87290ac9325664a8a5a994736cc3a04ca1951e184c52c4b0f94b21afc5874c9f8bfe35f2587c613151d05ce587817306dd2bb65768666993b36442ff8bc2880b10147404c9b800a234a64cc21d10010fb62dd8518875b0fb41d64c53945e314a64bc66b0c9930b62e0854a87af1b0c61683d69423010c5084c9591661ca43dc87c988ae1f24649c57f08c532466fe83fa944728746ce49fd9bfe0fea431c6d10a3914ee0f6853a8b63218c2d848b5944622d44fe4ae395c61462645c6690ab931be35d85d28c4f189c63743f78eaa29d21faca5f04c60fda1f2c3e507e93226527865485df14241774ac195822f62643cc0d161a302a20cc4190826134a26acac909a90e1652c871507091df646b877c990b0d4432f4c819b3a31de6d98b668a2b0b9c63b42419cca39d474586f704820f9428a83f498ff010c1c180d298fb234c3484c79981a1fbc605467d9bda1b4c33e4c1d983a3a2263bc50309a531d65fb8bad165e1b2c5578a8e8b47399473a8e8b0dee09041f683ad0a2b14542d18e870df3396437c4c739af63192638c2d506b20ca2637c96f059531b66f68e0098d708fc2aa4c6993fe22f2632c5dd0bfe2fda425c9ff1095318e7448bab9d022a0c74149f793ee26325d3c25708160a8a583c5fb13b525861c6896094f300440068a788e6b2c1c529472f826604e439743f18e6a0fc25b2cb6507e11cde39a873689d32d9439b43ed89d20fb21f2c4e907c91d065d3874097532e9c6ec4b67974e375a1e9c3d317550e2e1c58baa8ffb34045b3465399322ea2328c6530c92193c32887fd0f8d09e613c8a528a7b14f452a4af9944e2be25a5c4ed16952ffe5ff8a5c986b30d452e48e39066238a58ec8d116391df6415877c8aeb15d452942bb8576297a3eac7d514b514de29b8a628fc31f8452a4ab182a22ac253fc13314fd237e09988de8f571f743d54183830629725fdc83517f52bee57d8a5c952b2a545304ad795ae294a5a8c20f16a1313e2c185e7086d05161e28144809f160c027410f949a043a043c06300b6021a620caad13b52f4e6208a128bb7313c2ed467d9c0237f45e945fd8cfa17f2614cc0d181630a447e4ae195c22bea2feca5b0b8e17f2115c22b0419303e5178c0e98c3209c1654c5f835206ac50242cf807e0b3a62ec13f027a0a8a514ca290bb5316e0e7806703ad31665268ac49897339c36145d398962cb21ebc5d307ad315e530897b0ebe15722c2c77f0b093156456887898a722bc5e44bb799ba337c1748bb691cf1d8447345478a8e1aea627ccb11451313651288af11092b564488ad49503) (q (ReplayFast.packedGroup 6 0x6140c981f30bc61d4c273832516de068202ec37300520dd452e803d06b60dac16d827104ca35ec02e81450d2d017616d8a5d02160b6c52e8a2f00ba051c4598a2f14ae049428681bf030a1eb434b81ef090e065c3cb8b5f148a1e344b48441097e0c4a0a3c5491826298202ec3391b9617fc6c88a5714ba04942868e6f1d2231ec75e84d309b21f746028e5909ce138c52c8cb1105a1a4c48d899918ce062c0c2894d032e06645168c8319e62fe45fe835115722c7c5ec8d851b322fdc6e985ff1b22295c6798c7b129a0f4c65f8a2d19062ff466b8c030e4636746d9870d0e3613a439f85230a5e0c245fc81f30f5a1e640f787150e2e294c5f28a4514de31e460082e917e2017433e410b94c628bc34b848714c223545cd8634816b15246098a6080bb2a3c64e4029807a295c1b1835b06e60dac1ba805d0052008c138802704ca297c52a80b514ba2f3c53040b58a1a297451780b505b6295c52a8a5d145e04941048a5d145e295c0928a590f2e051c0c2891b02163114530410b94c225ec52b819914b228bc459891b093a1d8c602869717422c9c27384e304d6042c55e88a10b8608841808b5f15fe16ac06c8a5303de1fbc64b8ba30a8509ae0ca81990a1a302404685d28413298c0df81850f2e051c52c40b58a9214e448d849d0922179c0de81f10f5a1fb40f7816b14c22b1c62187630fba298c5d08a5909ce16ac4b38c7080bb00f41b1835b06e60dac1ba805d04d6030c12f80b5018a297c6bd820900ba097c52f803d14ae030c0628069188a2982104ca5d04122f3c53042099b2217fc6798cb10e1a31ec52b8a630a12297452c8a550d2625341e98cbf0e3613a439f8c67145a320c5fe8cd718061c8c6ce8db30e8222cc5d08ebd00d200540098e9111f62c14083810b1bbe28345fc8091039206dc1a88cc919ba2ae435e8b2d0d862a3c6c28c65193a2ea45e58deb0e921da41fd83fd07b629843b183b30672372c43141bf982629820a3c1bd0f5a33f40f78715046a29143c6414586de15f2085ca57092212745178a6318a6298427387631082259c2e18b8116be021452980d906221fbc3cb810b10ee150a034c91b132e143423b405d86d60dcc034805d05460dc40d482f114ba29642ba8a6080d329741b5837300d229641b1835b028a004416f81ab028e0ebc51786970bc6121c67786570a261184110868d047e21645b5414794ba1a620a2ca5d14b20a8c1b8869903520bc41b9836b1a962982034cc2514c500f652e827704ea0dcc1b5806914ae049401e406994c60f043ce405583de1c544a9403d94b228ac52b835b06ea01a40a081450f5a1c6402a803d005a1c4c2258548828b295c034814108be34c2034ca550a1a28ac1318a5f04de01a452b836b06c6218452c81450f32051c23a814114c227340df81c9036e09dc0348a5914c20dac1b9836310c205140a381d1011e1e141b882f10ae906fe4598a2b065e0ca411f883f0a8218dc44488930a9e12ac2c188131011051e23a81bd037e0ca441f8a61139a255a0a2c26f04c6297c13b827500d2295c0a08363060e064c52a88b3028a179c0df81470b06117c2a441478a96157c22b87d71012025411f885b16d5051652b8141092e3442034ca6106ea295c1318a5f0a16051c08f8a2b06b601a441f88ad110a225452c8a670a1a0f1c3ed8497028a2afc0f08cf105621e343d68549005a1c620f0ca53010634d406c818d0a92038c62741bb939a2962034ca5906d60d8c137826314be142c0dd83c514ae047c0a38917139a0bc40808069149a2bf4494892d12560784439848708da295439685810e4e118c6a688150e2e341a0f0ca57023e051c0348917139a04045268afd125e28ac53989ed1226295445987c90a8211b40f082090f85245e3ee88cf00d111b64e682f114ae051c08f8a4d00fe01a44678afd125e11b446789cd145608fc48b8a7308ba121c3a6858114a911b64cb8a4d101606b422b406994ae143424b8cf1011a01a419441bb94ae09bc1318a5f0a1629644e6811f1456179c3d68a550e2e22cc2328101149a06b40dd8b99156608fc4af895910162bf449f84568377295445988cf08da271457e41ad837606b466c45758d32352a285c26314be0dac1ba8785011e19dc042857514a913ee28584fb160515d616f8a2b116601ec5298a59112a2d7c38a88470aea0ab434b4bdd88ea0caa2f6c5ed17b93536256855308c5024e06280290125352e5318b2711aa33ba6a4c8d51721209641283e09a8f298446789cd113515be287856e98e731cc52f4d4594ba1a4a6a1c307034535064c282ca8217042c198852e813f0634698809e8e771cec531406f80de018c0e8434d84420c2a1a2cdf5068a0d3269fc9cd0cb534f6108830a9a7739ec1fc4d398096062269bcb0d0a8534d60ab815501a534ce1c08081061508be107822e8b0b265c2c24c539052314a034c07500d2076a56fc8e115bd34c60c6802f030934be45983529997332c0c3ca9d030d34b619b830e9407280c5314b1b92f6010c52f403790fe00dc1514af5810a0c42501caf51636280a577caef054534ae394899b116934a63c8823384662c8a693cded0e921d2c3b086fd075a177c37b8d259d1239e45568aeb1a470ce470042d385a608441884adf944a265c56f4b278f1227345d0486b964e107a433c86710d6) (ReplayFast.packedGroup 6 0x140c28d47ed94aa22cc2af47db94c6233c5c847c98c262abc52d800316f20ac23c9ca2f178d1cc652d8c950e522132393ca57031a2a1c0c7472194aa171c45787290c650196032807103a10826156877516e9068e46a82088257068c001810a821b29644e785b30d2902b6056810d025629b238cc23506660c9a04fc09f02360ac21dec54314820ef2376c8b316bd1a6e34d8a628d8711ec36146df91ea243a361c25b136d1af616a86348d4329641d4846713b2261c451469b8f0608264e682088d1b1e244d784dc8cfb11ec224845a84e709cc2f446579a360c3a31bca5f08f6010c07845e58f1212ec32d45b785ce2c822dac9151cdd165e40a890a8aeb297c4468aec8ab72e0448d83708a9f374c6f687490e961d8469289068a770194434452d826604c42f14417882e0612294c9f30cad14565fb8c75103a369226ac3391bf9030653184d509b102f605e80c10615144e38a87ac89df266c27745118b0628ca285c52907c513fe2d28ad689df22fc27744f794ae125c4e844eb889a2b5c26dc04714bd0f8e1cd83e288ef13dc27f446d94c620e45de44618b4216dc317445f835206ac139445b828225ca225c15302a2321c52a43d387a632341c58a2d18ce2a84647442394ba28bc29643b994a601141dc43ef91ae178a1ebc3d714b10b961728b6c87b720a456a4037806e294a1e3c3ef0b69053e0a6814e877f20fc4fb43918262178a1b8cce114ad0dae6888a56868b289c2ad432591a229d217fc20111850afe24f82be85d3179452a428184b632aa13cc47b150109c61c8853a84d71cb445a42698a2a298a126c3cb0352284a10bca6309b6134a104ca630cb62c4c31a41e9909226ea0f0ca5b15c61a820dfc27111dd06ee4e4872083431cc46344155905e2f12085c3451be5035661f8c06807b1a642f1869706de2b6a014c5e70e52073a011c03d06e60dac0148a630a1213643c4802314be099412f879d06ea1e44047867700f602145298a5d14ae29645178715021500f6286802314be096452a803d04be09940148a5706d60dd406a815514b2238c5128b4f15be265c52e86970d32121c2a0826909161c540d08a250e2a1eb434b88e10d32121c2a0888b169e09a468b88b3023e29844378a1b14e617b42a281cf0e4e30ca0d0c2a305be023c33b845b055a02143bb8709049a08941df88ff1629055606a8a61007a28940118a5f04b200a452b8a5314aa2d3c245804314b20dd44708997170229743cc86970d32121c2a0826911660d8c1b5886f14ce29cc279824508c61c2403d8583047e2814195811f0f2e1c4c53240d58046297c12c8a55116600f4512802914ae0d8c1ad837306d60dd452e8a610d2623544378a59139a035452c89cd144a023c33b808502161c5403d8a5281ab2814178813d01aa0244046815514ae0bc446a8a250342121c34c41a194b21c5409e89cd116615045c88a73111622641e58793149a29442ca84eb04a206820aaca530f321a642438cef0a8229cc1e5811702aa179c3d686330f2a1c5c4018247056212ac11a8b0b0845055652b813d0f26293452c879914a6273446a812519e2246c250849d0922122c4bc81bb03de07b40aa854d14a216545328b8b010a07a42c180d90fde150a0ddca530086296463f816b010a174c66c89e313de216428886f10dda165a06aca59144a035438a87ad0a9a17aa06aca250d2604f41788a59139a2354529804303761ca454987950d3215b463f8a45090e1e340428a73158a1b2406a41bb944a2964529813d05e2273446a886f024a22cc0e788690bce1eb43ca869918fe121c67780850a8229cc1e584df0f26293466c86f305fe0ca445c885d042a18ca0d0c72d19cd042e52c81250215051e42488c682171eb434a85eb0dbe076a011ca55007a008c5308bcf14b9033e3e78d21114d03164708a61150a272c5ed891315f1030e4c78822816b1e642f6405d819e05a2013c45303de09e2011c02314ba1a6a011c50d00520d8c1b9836b06ea29745178023004e03140118027007a295c52e81250a1a0d8c34c805d14c2304c46e823f083e237411f88ed108e000409c850d11b62dac1e581bb19dd017652e86990d2e121c51788b3018600a41ba807b14ae22cc01182a5007a29742c180270d32049428686970bc6121c530897b1826235402e82a3037633bc3c887d7091e2f4c52c88150169031653184d309b21e4434b8699011e22cc33b807b05fe294c3588abd16bd030e5af8a52816b2bfc4d6405d8186031420f402386e600a452e803d145e0d8c1b5805d00460a0408580b51166211c5af8a53008a2984621897b042e237205ac699007a0dcc0148a5d06d60d8c02e8023021606fc52b837306d60d8c014805d0046042c52e80b5024a062c0ab8a610d2e178c16f8b3519de1e445828793186102d646a8a6080bb0dac1b183730052017408580b511aa298205ac3730052295c1ba8a5d06d60d8c01e88b300ba042c092850d06b6051c01e837300520dd452e836b06c60174085835b016a06fc52b8a2f0f2e049428681850bce068411a878d011a0ca46268a530f2a29120d0ca2f065633f441f808f14c21e445238634828f02d40cb8797037e25a420f808d01860ca46268a5303c201ec3c982a28217295c52e8a2f024a143453184d309b21f74602879114c2246c16f808f0316))) (q (q (ReplayFast.packedGroup 6 0x230a647cd3f14c528f651e8a5e955727645554ba5991e298a510c69314b922f65d28a549057288445e439182660e4217fc2ff14b50fde41583f6966305345984c97915e2af44424c7591461a4a5e3cabd178d0c9641e832496cb1e342a4494999e631ec1e98a5b198e31d451b8b651a0a2522647ca271a91228e63d83d3074a323c6798b651806228c64b4b3f8e362cfa64ccc0316c92cfe59f8b6492932524601435186a21c1264bccc1197a180264ac3c108b52cae52d8cc70c262caa647c00b19821c6a4a4ccc119aa2522646ca5d18ff1ca461a4c75998e296c005871f0e36184c6598cbe98e32c042208286872709941c94c69819a01623d1c7910f45032e2e680ca8e071c0c52f4c559b22366452443938702097c021840281af294c1c980d6932712b453789931015180e52b85e7024e332a065cca1019517662ec86031d0d16d673785b5123a202a305c6d30c1530662b9828694ef29dc52b420784421d7c1fa42018402081c28c4a2985aa33924ebcddf074d17262fd8e6f1cf2275c51885c8935f3064531456b8a0615aa482ca8f145224144d744d59b961b4c26a4a7194b2293c53847b994b61ca43dc4a4994922fda50bca21142e119a629ca6305ce14ac26e4bad94b21a4432a871708cd29e600a800d0022298c1e88a788907120c68683c109bd1b2e5fb8bad17121b2a501c1f31719280611c8b22908b298c4228a0290bf280442f4baf939a03021a5ce591cc6276c5188bae868f0d2c1a38b029733098c295846e86171f144024115847e1ddc5cc40fd86160c4407e8114989f11d4158823506592cc60b08b30989b0e3c1be8b94830f061c0c24c19878208aa431caad10c52cfe66b8c028b1b2cfc2c64b8b8e2a3062320c6411156150a565ca5b078203ba241c4d91596120a507c1330262178a228c79b08a1212e36b8b8b109500be4598a0e805700ac017816a972f32c42e64a9395262dd20ecc1d914b52dd62848b74971b128c5c64b7585aa18a2217ca9314ad003e00a800f14c60f242174b1f972e298244fc89f14b12ae63bd8b748217350c08540ef94ae17e458280ef013d1cf64678a728e731ce439e8b891b392a965fc8351154a2ae458f4c3f94aa22cc51a8c99177930c616a8333135130b66588cd697af138c2738a6c85db0a8c1768bd68cbf28dc32f4c25945e2e52604c12514192f86518868497bb14842938a6c92df15bc4b745fd8bfa2af25e9c02100363392496ca610eb624b44fb4bc58306296a5deca55185a0ab25d8ccf3180527de4fb8a60963f2c7c6798bd897433af42688eba9737170452a44338a5610ca5c5c72b0dad2dbe1588475046a0c4c0798554881f34c44b4818c827b33ec09e813f081d2db62938ccc890b29b421d848496870cb419385990fd12cd65d88a52965b0d6423a81eb01ca2d0a53cca630a561e6c219476d94ba1ca457d46eb893e29e203ac5dd00e91b96530866b040e1bac3728a070ce51d3e3b6874f16e92cae66a8cea926b24d449c8a6e964327ac4ff821490b725ec42d48f39d023a0c54188f303ea1a4247cca590eb623e463e48bf9b2217fc60b4075917e31d2033c06700ea0ca2589c39706620caa588c3d105012c2e1688bdc960f088446244178296105a57cc193147128fe5178a3e92db11d44b68b60882f053459544138826105a576c7c310f92b8e3cb84ec8fc3024404687e114b52b765178ca515992b6e4cb8bec95af02343c64ad5857618a24e5ca6113962f6a2fbc48b14f617dc03f80b905452b1e52a84370a860244014451b8a36298a55aca630a06085a550ca61119a1ed4165875b16d12a7e28785090cb52a4e08c81930e4d17c600280210036294c168837d04322d842f88a59010a1e2438a82030caa158c52684eb02cd2a1e5268166950308441724a0b8866298a147c221051d216e58d848b10b6297a04fca5b024a34c45058caf00ce027a53ec03f032e05aa294c52914c5291e54a8a7d0cde122c0b34a0d941a295a509ca550b8e1ca439088af03ea35020ffca5b0e52171c0ff4a0d893e061242dcab5138d08ae5318505042d083e107822a856b0ad442d49c789162c6c144471d945625e438e8899138e19924fdc583123606124fbc66f15e619d243dc87d162221ea4f9cabd18a9073e0e781d700ce1e324e8c219052122f64fd872d132a22f24e4ca6113ba1d745ad858c8c7f298431d863d0c7e274c45341a38346298a4dbc39917c112d628784b4935f2de4614499b88ea2a7a0ecc11903b1261e071808301a11a9602386a502d125ce52b81971a71255e2d28966804f2b740138a5e92a728bc697493f844219ba361c3c10d8524be5758ae912530ff45834917902e0b1452f491394ba1a4a487c0831a59242e2af8437033e0b2a483cccf14b523be68a816a91c7273453048d1844229843da88cf0d11230e52981ef0086034a43bca5d10ee212442385e2917f2e245fb487790ee296453089cd12ad22d66cc851597ee14546d346bb99621aec451ca3715711f265dd87c890ef297c0d481ab089213442668a5f14ae11ec22d487386ee33ea431ce7910bb1d9467a485b84320a3a0a4ca57024a125c1e1808d0292347242cca570f2e1c9a10ec21d146921365998b68905f192432788e89047295445d82e8892b12541e084ca865f0b5423a832e80d3295c11d80688a37) (ReplayFast.packedGroup 6 0x2ec042817702fa129c3c4865503f2121c31a8a55075e18ac317417d8286179c2c18538818f160424340bb80da298c20d88e30176065c0c98b6114c22e0c53185e711aa11743608a5b011a27a205dc5e70b06050c29c406d8e2a01b452f85eb01761e5c37983108177179c2c181430a7101b61d18e910836082c6e5894d18f61c542c381970326129c3c48a611cb232c41e981770d2633cc63383a51146335c60180bb010a17ac21682031afa1c8c291806d01061e3455d8c0114aa001439681830c562e7c5fc8a5b199222644458c8517ce30646c28bd9018e1f7446688d50ad2192c75e88c712ae36444388ddf116a382427e40c7800a21bc2bf817d14dd02ee2c384a70f2e2a740c981970836179c38a858316c20c441698b830cc202ec2c384a7032e064c5b0879708362e0c3308311044205dc53087890416179c2d286af0ad21a242ae8253049625e42a98a550fc2060c4f440bb818e113413e8a55030618b452d87e10a12029c0ea80bb0c8e1e6a0bec6ef059501b6042820b0c2a1134445817d0c4a07d403684ae80bb010c02e45878bce160c0a18538818f2d845c180c68747179c2c1869c80db0eec00285870f1a0e8c036865c8d3b050423e8bc514a9031e3308715085a1134526869d018e2954053899b8c5a1f82330c62514a9129e3cb841b04161c541878961010a1854226888b02fa18940fa8ae50cba1984253817707751f660be8b7e8837106c2f3858314c205dc34b81430e2a14e43cb830d04420ea42d285690411187e0a185388837106c30f87970de60c3230fc1430bce160c29c45eb912a021430f862514a9106e0bb869714c233842c185e70fb2298463d8693074a28dc4518c671d2233cc0a18cdf1b961c5465883a919ae32ec0428c030d76207c39c85230bd6266c0cb81930f2e2d8420d8a5516b233524cdc5e70a7117ae38a83a9010a39642d68cb119e6377c66f894d18f6179c2c185390a06065c0c9879716c2266c3c484e709c61654335870114aa1db4312862d17f2296c66487e1190a04945ac86b10bd62f9c0c3812f09822a3c2068b031d7a361c1ca8e0909da3a045ec8a4299c3298c2438ba499ab1db452d4a4398aa13f23ecc5830286179c23e8a5b0e522952379ca5f112a08843ec8a60883b1654521441b883610740c3430d8e2a0c341c387890d29169e2d385e286ab29644ee83a906aa1bcc3484ccf8076295c0cb81710285333652b81430a71332e41989c099832f0c5bc8bbb157532fe6688caa89fb39bc50e8deb06721d14700874b15d6218a27ac4fd09ea29b265ec3a7125d3106368892889ab1b4c26a8e0307f60fac43149299c0637f428e83fb125130666798a57129a0e945f486bb19550c361898a8b061a294c042838f0e2a18520bfc2a30f2219fc0bf848e8587265c68042c1945e0cb41b18a3514a903ce52f848b1636271c2bd828706c60b0416180cd08ee0cb2064c21901e6032452f895d150a1f74281855497af361c62a86cd18812ebe1c08779184910ae010801b194e2fb452f848b163608641c6857b050e0b0416180f7019a10ac24e8bd71451202e34c8a2f115a2af443c453b94be202c2458b1b183101c6038853a89ff1c5427f4ac98c8603a4529404b832e012c03549d5855a2af43bd87bc8c2328c45d740d7810a184406b45358e2e1c3c29a41338266298241bc89513a904e60bd8662826720dc52d81390266121c50d8a58906f297451588370eee237409c8133090e1d5c52b8a5d02822964564851307ea294a564ca551166265c400858308f920de0998139090e29745158a3514a9182e4198b1c89a720dc41984d289ab182c26a442588422b242124baf8a5621e215ac2b514bd2c263948b088f031e245d7469f8ea61e02301c68f0c061a7a61ece8112763a0a5ccc47b17312b466ef8bca95772aec568474199461ae43a047118e2230f25c4ce6f1a4d2d9e63b8b670d732e246cc457990660b6428d44db8af2136a329c6b90ca631ec32f4cb383de1c4c2458c2a830f061c52b4cab9962296440f8a810c2633245f34a878e26322207cc0f901ce108240cca57030a15240f983470f191bce0f78a868dd3295406980dd0c8622f2280c789139a136227cc83b0dd21bcc40c8a6e856f13e428082b6993329545fc89f90ce108c61cc801b04622c2a611c8a91112221254cc94d17cd0cfe0cb8193136d0cee3c6833b067e2c0a528ca5b0f361f5250fc5030e31181e3038cb48e7b23e4504429d810a2d8205cc8ad108221e2059c0b901662a6410880b914be304c20f4299824a123a14bca5104990a5650f8299052e0a5414e84f30e792cfe0308c228e1b1c3459f4a9391ea23e438d8b2b19311b9e47a88f90e36282464c45f1803e17c2341ca9314ad17de4bd85f683ef1b9c0fa81f70dde29bc2a98682965b2cb452943df86a20f7a5b3cdb516cd2ea66da8ba88e8336d43a04a1d9b662ea239cca1d0e712f6650e8d9e8e471c8c39c47fd99d21ff2540cce917b10f4e1e98cbe946f0f4c660400b87a6002a1c5c38b197d23e61c58cc091eb0e2c00546b9946e1ae2382ca370e091d3e3a782ac8f4723d447c40ef81de296a009c0131501027e04f8a568293023c0a4445180261e8a1ebc45114c50f1e1e383d68c83190452a44338866298a5b6c4a316d9271e4bd89c68d4b293435248c38e2a)) (q (ReplayFast.packedGroup 6 0xb7c450879507fd029628182e70a0225ec06d8a2711aa02943af8833139624846658c57163e246412781c501b62354052875f12f62c7c41981e901b623544bd8a2709420f0413a850305ce120c2808a5302b208ba0f4cbed02ee1fd437c8c3714a9071652d8a5503d22fb40bb824904f61fd439786f9120622943cc859d0afe071442941e9824a23544bd8a270942160c1e08141156615fc2a48185832e2c62052c0db11aa25ec51384a105ce140c52985830702029406d88d512f6289c250850305ce160c0c280db11aa289c52981e915c21c9438b81770d2e29540ac848705f507a606d84bf11aa25ec51384a10a060b9c28081e904ea0eea0f4c0db097e140c1738501045d061626f869702862954519872902ee289c6028a5310ca0e0417384870f2a195c04281e90bc61fd446f40a594b60494261812511aa25ec51384a105ce140c2c184830282029427384e30a9206140cc879703e61ec406a8395046a2b5c19444c38286061c519854903e6065c5e784c3032e0b9c25f8b4712d20e5403387d48987243c3c6844114510bee43784c30a8105665138143097e23544bd84a10b060b9c281836906ea32540ac823b05f62ada0acc87f024219fc0ac818a85f70bec196462195fa089c683427582822e62117ca550e52294c46a897b144e12842c181430f2a0eec2c0857f0a2209dc34b8d13090e08bc31081210cfe109c0c58a4d032e09d2310ca53070225ec151840305be01142f188df0ea61f9c331427596322bf2117ca53070208ec13a820d045e0c04351427784ee1e92261c88910e2130c53943bb94a6289c52a87290f2a23544bd8bed0d2e05dc2438a7313e226443fc87f50a82237c44985e31376170406b86510c65036e52985830d8a09a43ee82e70a36294c43283cb001e140c280858314aa036c517840a81b725ec5f68a53070229543948a2f0f2a1fe43f587f501b621c43de85e305be0ffc4dd40db945e2954394897b14a618843408541008a1d4c3ad80db01a6178c04281a70f7e0eea362ca5b0ccf09a443283cb001e01ec15180230f49102e52980430e5221941e581430f2a102c36043ff854600d42d543bb961a18ca1dcc8c10cce0eec1ff83b88d83311c3c846a78b06246c0c346a5893e17a2350c0270e2a2bea34ec9d70ed224ba343c0270e2a2bea03aca8f00e91986013871515f519761e887850f4919561b78bc88c5b160c093818a8c4b32143624615870221fc1378b2e8c1b16e415645eb8a8e32aa2f4c509067e15222c3c6cb1ba5154e5e781330bc50c8643383208347289c0d144fd907a29d227dc127030d13ae2c1819b0a9105460a6815111350dfe664837e895f25345f4435186a21cf44a681f8894f08844fb43578fd61ffc1ab4477866611d40f18cc488bb28ac533444d83f2184c65441f997d207e20e7ca5b0546317408f81cf031d082e52d820b03c61bd220dc26f0bd10b9638a846705ca16542d6866b08ad0d364fb878906990fce44a8c9683eb1fac3ff81f484bf097c3d343dd907a178a1abcda706ad07e66648cd103f21ff21dfc9cd077d0f4e28684de875f361412543a38b0210c21bfcbe9197d0dee644835f808613aa1adc125093e061a1abcd91182d0b9638a83a9142e1a8213eca271066269a125cbd916cd02be02f80ae845b298c41c8b3c83f332c45f3417d957a20da023ca6113ba20d41b785691915009e0138a550c5a18ac1d98a2f1122221441885e28063010c0238b34804f009c16a82d914c628ac16888790c5a2952013c02703f20df40be803114be2a742f3824b14c22954394895714b61d8c09289fa8063009c0fc8381071e0df452f837f06be0dec1ad835702fa1e5c0ca819904fa29545158797153a064c0cb87150b061894394862d16be13fc3438a5b108e058c26d8b0b09f60ab4018832905e20234047822d0f1909f6531847706520cb411a8a550f1a18944cd422d845a0a8a125ca9d0bce160c23e8a5b0e5229520fcca2f004e0e3c43e862d14a907d66d38d91190107563fc887c82fb160c2f38b810a71009e517802682f72b0c4ea417994c6140c1e084dc825f298c4678c8e804f1c540138a5f14c207d448d8895092e1d8c4ae85a50dbe0f74350872d14a902ee52d808d17060194053406d8af607b41ac4027849602ec0fa817902fa2a740c9819700da05ec19c8dcb129a31ec2f387150b06298472c8bcd03aa1e2465883d3004e1c54097872914a904be17c878902f2246c3cb8a9d033205ec0b185e714b6142404681d103ce16541d481f90cd6169430682cb0ad21d3c4b88a550652122c352862d025e02b41ca887c804f1e3455d8b61000a08640428aaf0fb210b4101869507e6293435382cb04162d4c52d8cc918ce0e9455286ef098206a40d58c2d097a2ec475e8cf311461ce452a8bf90a461cb46428be7151e361c5ec8b670e8a25346338c8517ce2a3c6068e91093e364462a80271ba639bc6f68b8909aa382436682e500461e945f1424b94c629845d288471092178a013c8cd010a265c5a68279140e0174445802683eb179c2c18187024a296c3948a5483ab02ec3cb85e7061e0c4c10c878d19fe018c4f4872914a905f605d8a9d0bce160c23e8a5b0e52295205dc5e70b0614e45c0406d8e2a01b452f85eb01761e5c37983108177050c2f385830a7101b60368a630e2a) (ReplayFast.packedGroup 6 0x3824679812514a61a4c13883a518f6319c32f894d17d21c1447c8043145e39bc6e588f50c261ca40a1876d0f2a15ec1a2871314fa3af40608199179a0ec42718ad3137a14bc0e7424186fe0ebc6f58e0115d62ab41208e6f068a3af4115840511cd09060a18549032e0d145e68308842f122c19c8ddf14a6297c4a68a2f1cde372c63a8d7d14b6331c3098729028633443ca8ca90dc229f42918bcd0e8632c45f38c4b075e37ac70083eb129e3a440718e0915d62ab44738ebd068907d605c850303d20ce416a8ddf17ca1c140fc85830d260e9447c8c7b18ce197c4a68be90c02294c0078a5f008628bc6c88e591cde372c63a8d7d094207d4092818719e6179c0f981f11806050c5fc87230a92148c0cc81970f2e1d0c5e6896109ce138c5a38cb1183226f463c8bf11b0a0ebc06588b51bd62f0c4eb8e010da20fec1f5851d155a1d847318e791cea3a247428b871d7a12fc3ca838912d107d651780b90a0607a425082d50e0a1a4c1d288f918f6319c32f894d17d2180447a871b0b02003c52f8a5b198e184c0a181f5145e128413d851b146a121c34b41f59d2221bc34b89710fd6369c1278e590172377c19c8dcb17ca1c140fc85830d260e9447c8c7b18ce197c4a68be90c02003c52f8c751afa334437085230e86184c65481f51bd638041f587eb1b4e266451782d50f02140c2c08d911cde102c10b8487196215044c68be713ca312c6c2835713ae0fec5568e790ee633cc3b68a8f042a2f0c60686d10a3a09045fc83e0849f38241a2824e86133af447341cf893a061a085c503120e073a071ca53145e050c24580430e521e5404c8a7d08ea102c3948503042e0024517897505aa1e043b687250d2e251c2438541131a279430d8215048a30cc5a540b98b061a4c517800f0216122c071807d146a02e441e85e281c7294c52f8043145e296c39485c7077e038c00288d3088e085c20586971015042e5178be50e0a31ec6418ad90b0239647378dcb14a6003c52f8c751afa160c4a68bfd021628bc56c8581001e297c2c183bf156a102c1d1410b94b6332439e8505024a07a467984a11806061c39181f30a46050c3498bf90a92319c34b8199032e197c55e810b179a18141bf88791b0a0ebc16e874504f63a44437897113320d5c6e98ded073a3af426c84d51962139c2718c7907d101f60078a5f0b061a4c52981250a0a122c138897512f2010c51782dd0f020c2416e81250916294c52f8043145e0e341e483cb004621943d280f1027a0a8c0f7807d0f1a050c5324309842e137c41f898d0f32138c2558309095e20fc16e8781131a27bc0218a2f0f5a0e7424144af830e1274248814319ed120e0a18712873b0b743c0814303e6010c517898d0f5a1e644f187170f3e29bc1848b4701160f2c43286c084f70f0413a41f994a6003c52f838d0b0607e424f8a53001e297c1c68583145e09ec245897d10b62c6c10c80e314b614141ad85e7028615243c6808300e21e54068427b84f60eea0fcc503047a28bc0fc848b12fa216c58d8219073a0ffc52d41f9801e297c0fc8a2f0a0607a41ee439d85aa294c39481430f2a026453e816b08ea0ac4196896107120e745a343ff85aa08f424f835b162607cc0a18549168e34521eec7ff12e1038e5178a53071a1ca40a1879502d61e3404180d101c61c821ddca2f146a02e41ee43a390f21a5c55e427b801e297c0fc87ff17da1f7446a8268844f01c406841f987820a020eac4af19a1073632f8be8835b160c0c0c549039a2b8a063c7931082178a023c7c31556141a017cabd0c19003e0078a2f005e34bc52a402f801e00bc517897b1d22011c52d85051992382438288f51b9607a434b869312e231ec63383a502ee197c4a688f90e7a2fa40fc871b14aa33441f88c190e72148c5e38ddf06721d0c0ea8893111217fc4378999068a2edc75e8cb117ce089a017c047001e0f0424b8a5b0a0a160c4d789cd145629542bf858115b200bc0a085cf0f0625ec23e85490cd2179c0cb8673035a2c646a38a96808f003c063818112f628bc28181770ebe07a402389710ff222020c0c0c7001e15e460740c78c26003c704870511ea060428185ff018e3a444bd8a2f03d21a4c4b884a118f6319c1d281430fea1fe432f894d11f22fa438d8601049e23742a885e2849f1ffc6c88583146625345f28c7b0cbe0b5419c8ddf1b96294c75e8cb10a8e32a41f8873f0a461d0c1138be7198e07345fc8a1f11fa1732113c7ff1b220ce46ef8dcb1896288c63b8deb1c0224bc4eb83571b0e33cc54740c785aa146c007824f1456089c3348a55018e28d2113c97b05aa146c3c08177044e15fc52a42278ce6089c310870f0e2e09ec34b41318aa61a5c0988d1284f728ac4cf84870be621e42dc88b1126a0b2a127c50303d106060078139945e22b40bb8697157a21e206dc5c505c21aac30140a5830204e2007c00f14b614140f48125014a294c2c1824f07820f241e58865194e1a9c2f38a550b021a5c529827b144e12cc06d427b94a6199c52d424f8a0a07a416e8781024a25ec10b8a270d3e128452a857f0b021a5c1568a4b09662bfc124c427045f26b43e341e98fba235410b41c593ba1d7c462888d105223042d8898282b31df41d1400f945e294c05283bf04d221941e5800f0d2e05dc52a8a530e522af406dc8db0bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x39bc2a7421f849a296a10ec5e30ec6087c10e853a84831a641788a2f14c623542438b9114b100de0078a2f14aa160c0d885810d2e050c56c886f006e325c390824704d2294c021838d0e521e5459f840b0d261db438b884b048206a462f8302848304440f084a109f500de5298043001e05641c68a2f14aa1ca43ca8b3f0b0606c4309814317f232c416e8e911b961a4c5528c75074a1c1447c894d18ce31ec32f8be90c022ec439c85230afe377c28183390e8609040ac83391b96003c5178a550d262a945298c75074a2f9438288f9129a319c63d865f17d218045d887390a46377c3a1886f00860e343948795167e184c2c0814303622fe46588e9115b215fc73781c1198e33cc3b68be7151e361c1258deb1c020d5c5298043071a28bc3948795167e0b740a186970d262734260848700122634487854113ca085445e80910b76170450f85e30f1a00043f28171059601e401b87be86af3af472c811107d625c41ee87eb06ae36446d38dd313ae379c1fd8929155a1b4447382550d99090629c8199032a065c3cb8bcd12c22bdc26084e709c609040e488970d6212742ac424197ca319c32f8cc717ce36445298cf302222a3c2508d8718aa0f8c125824118f226f4366401394b606ac0d48c5f0f4a1e6c3c88012872714446874355930e294a184ca5307260c0e3d28a3b054509a612385c70e5207043b6871710962c84347425588960ae201bc085006d06c60a186971d2205646e58a2f14aa1a4c5528a5318ea0e945f2870511f225346338c7b0cbe2fa43008bb10e72148c2c085831c1228d41a282d5157a3af46ef83390e8609546ef81591b96003c5178a550d262a945298c75074a2f9438288f9129a319c63d865f17d218045d887390a460ce43a18e590e96140c74885810afe0e340218e6f0b06184c3948795167e2fe413487dd0ad21a3465885c1034a22f43df81b119621d2c19c8ddf0cbe372c73781c1198e33cc5f38a8f1b0e092c6f58e0115d624bc55689d711ce2924479801d07a906c629c8193032e30a41a18bcd11ce2ab45758e011bd6092c63b8d87144617540d88d9084d339643a583391bbe3a442bf8dcb1cde25342c182691cb21d2c19c8ddf1d2231ec6338dcb1cde2f9452981c1198e33cc088897107ba1fac6c88da7144631dc6f58e0115d624bc55689d711ce0d5c7408e8312aa361c49e8c87161d09a629c8197179a239c5568aeb1c0237ac1d78d7d12f617fc1ee8c771b22288a12aca5b19920ffc6798cb117ce2fe448282548363192c6634111891629ec04c8079021e06bc08881b084ab361c1258c551bd61a720b1c0790cf905660b1800f14a6056452d8a550356160c4a980230f4a1e4451d879a82c7297c4bd857502c6085c0a28696842f297c4bd857502c61d7c4468693077105660ac8a550b022fec2b4415984aa030410b8a5500fb15fc06082e70a0601f434b815884ab254c52a424f945e1c5c4bc888e84833af47378dd51bda380456883fb07fa239c72c8aac842f28bc65381770d2e1fe432a400f801e15fc52a41e982062b12085cd070d11038e11088cd008628bc4ee883507661ecc31587b50f2a291a045cbfb0bc5016652f80c1145e1a4c529858314b6008c3d282e70706140c02181430bc600f40008755047e1fd45f6848b01e2042c2f387ad0f2a32cc04c805919f501f65298a5f12a60e0c2c08043145e2fec39481430d2615a43ca85e3007a1dac11f87f511a62fb4245816b01320164480835480b30dd41b480590515003e52a8ad90b0201f44a98a53001e297c1c68a2f13ba160c021808b0efa05542f1408b8116254c2c085830fee329434b814314fe0ab41d98bfb0122296c28485e9055226fa045c2170a12008c0f4808b132e1a4c0e7408b94a6160c3d2850903d2003c52f804305ba0e3403e80c100f6022c18189c70286038a10bca5b17f615a4517872912a6140c20580c104d2134c4378843001215044f2844f0e1e2b8203dc79110ca01ea0fccb0914a901f603e857f14a907d65f2865f14a62f9c48241cf94be09e40a18289051603c41108ab117820b2c17c878d14e1048e0a0846508b218dc5b2407d94aa048c4668a53001e297c1c68583039e07d428281f903ea003c52f8123039e28bc46681770d2e2af456d807d146907e616a878107fe2b6c349814303f2008c1a2822b0a6e10642048415082613c428881f3032e1e5c5a3896d06562d6418080fb04a907e62458997119a297c02189c701e20a2c1108bc115620b2c17c878d14e107d60078a5f0246073c5298a2f119a010c1c68a5b0f721ca434981430f6a1e5416a8781148e088439a8adb132e2b64695848b12f2216c47f809914fa11a45948b60839f125c1e0827b0b02073c4d78344839f296c34b8d131569048e52a857f01722952071c1250a0a294c2c1897109421a9c55f818b0bce07cc3c6879507122d1a060c49704f502e60fc8c7b15b216046c88e59001e297c6be87050b061a4c63383a5129a197c47c8be90c0202e46ef82d5067207d424582170182294c349848b14be010c1c680230f4a271c07880e30422042c2f382d50a06294c52f8043145e0e340a1879519f61fcc201836900ce003452d812314a103064a78e911b9631d43828693074a23e463d8c670cbe25345f4860119e6300c39185230e8638243a58e6f0482) (q (ReplayFast.packedGroup 6 0x160c7488015079a0f7200ac3391c020b546ef894d196228bc3498c6718f6197c5f38cf3024a2a8c5528d851b96294c6c888b51ba6275c6f3801500462fe43d281f50f36327422886d10166032206dc2d508ea13b2064cebd1251010636d83ec806f295463d85810afe003452f85ff02b2372c5f2870511ea28bc3498c670ca623e438d8d7b0c2630b439b8bb10e46148c55283af14a61ca46c2897b1cde253434b8bf9006e246c24f8491093a125c2508c13180a1d8c6c88e9111ae3af42e08d9917ee374c6f6874900822f1c01782dd05722e8c36c844709ba396427384e31962135463c870317e22eca020cdcb1ba63af45f28a531bbe140c16a83391bce137449484e709c61b4463c8703172e33cc54740378d2e2fe452a8c7b15b216042bf800d14be17fc5298159175e372c38288f5001e28bc3498c670ca623e438d8d7b0c2630b439b8bb10e46148c55283af0e521e540a18d85129a160c44b8a33198e048452a81430b06003c44b86970b0215fc394800d14be25ec3b680370782257c0208abd11b6178c017896701b61aac35a850f03c2049c1244041806e25644af83c1001e29543b68cf3145e050c2c18897198e28cc34b8bf918f6294c0ac8baf1b961c1447a869318ce194c47c871b001a35ec3098c2d0e6e2ec43918523154a0ebc39487951b0a25346ef850305aa0ce46f587451cb238041f580c901e608f43758399133a132c1378615147214fc10682fd008103ce2c18a5304ee00346bd800f14aa1a4c55281591b962f9463386530e0a23e43098c2d17620ebc47a871b0e6e1c8c29183390e8a39646ef8deb1c020fac16a8143112e331c5198bf918f6197c2c0857f14be17fc3948d8512f639bc4a68d911b322fdc4eb83fb155a39e43b980f705aa140c1e08a53175e28bc394879502861a4c4bd89cd0982121c4c68535121e1c245b7823f00762fcc6678b3f044201e407940f79d7a05e4658878917ce2a3c64e86d10a3a172407b83e08243061c29c8127024206640ca819703362f340d28ddf025a140c16a83390f2e37ac74887451cb238041e083eb034e142c0b184e709c62d1c06a83950476174c358887f1371069e67980c8825b065c7378ddf0a060b5419c87971bd61d1472c8e0107d604b457b8d911b322fdc4eb83fb155a239c75e8ba10982058a0d2c72912f628bc64b81e1112622242cd86d91426212c49988ca82c7243c5b7412d9c120d145758ebd17a103de606844b1852188c10087c681e71e1457740c98672377c5f2865f1af6372c7378a531c120d145758ebd155a32c473c8be70ee62a3c63989d715d2398c2e48e750daa3a2c3688b8707d23a144aa8c28806f003c52a876d145e050c2c188970d2e2b642c08729001a297c4bd8159129a00dc64b8abd0e4209a446d882d1322204c2f187dd12ce036c355850f03c2049c316868b084d00de007876d0e2e28bc3cc8cf30286160c44b8cc717f231ec56c85810afe372c38288f50d26319c32988f90e3635ec616873717621c8c2918aa5075e1ca46c28a5f12f6377c28182d5067237ac3a280370ffe08f46028763188a155420f8b9b09ba049c3c48519196e234c354875b0c9900de19c8e011bbe3a4434b8a5f0bfe372c5178e6f17ca36446cc8bf71ba6275c6f383fb07fa005401b8ebd125239643688aad0e06239c12a8b0e806f28bc46a848705f5005670483451d7a24ba009c5d71251004675e8b97125e2a3c63989d6801b294c1c68043145e003c52a86930286003423d83c108b60984133879b14b61ca43ca8b3f02c62a22006c00f14a6160c0d88013001e29542c08697028606c416e8a2f0d26294c1c680430b061ca42058795006e23542b489510b8222f41aa800d192e259c04285ab01a20da457080ed0d56111c26e84e709c60044564872915b2070413481e1063e049c3f7849d0725004629c88f7168d00365298043071a2cfc18486eb00f21e3c1208a570d3228bc52c80c905aa0034652801105aa008400d8475091625ec58d8a5f071a271c14380cd0a060b02008c9710ad20ecc0488a1e801b295416a8a2f14ae03245e98021003611d45d78311010a04b45d788b309c6139c16a8a2f14ae03243498021003611d400a801118ba00340d280f312f625745428c450b2e1f740908a1f0a0608d455f8091065a124424e862f06ce0e5406a8b4710e21e743d081eb14b605c43d18bee81e703cc4b887dd119a140c11a832d0aaa0d8c07b8290834b295c34c86930ad21d8c0798bec825b2ebc4598a57003e00845178a35019208745178a35034e069452c802100360bc44058475175e22cc16a8ddf068a38246e5800506261e2410f8a4d085a1a4437d898511a608d452d832b0a1231ec3498c6717f2321452b894d074a2fa4658854709ce1e24010801b06823af47048a370c0229646c8801f157600147488a4d0f4210b4348812d0f5e1bec5f2898519e6228c2118aaf11a6300c655873f0a663324511852307422f9c63b8743073e2a3c6f58c1517ad087e52b8789034e069452c8e591d7a00540088c5d145e087c25b84b9024219fa10fc21f18f61a4c6338bf9190a295c4a683a517d232c42a38a370c023644005871b003e006c60080211576001474886130e521efc654853d0f2a30a41f88be514f60f1c5f8873f12e233cc5118ca10a46233463b8d8718aa) (ReplayFast.packedGroup 6 0x68c34c86970296298409188d502be20e452d8a550afe289c23684cd024a13240a189cd1672294c2c18159114a2bfc04881d305be0b9c1848719049a293444f858d02c2078a0acc14302b2178a0d1ca5f17b625ec609875f17e62c642474177914a18ac3ca4161891629f20afca6102461a64513869711aa11b42648839139a050c59c8a5314aa30dc2f1815f14be05642bf81ef0fca189a0afca6112ba1fd43a8415994c21d5446a8043148e056453e848b17e505662bf8b1918d61cba0a9c1ef0a9905360cb837114fa015c24582211855052e0a588471092178a0a5ca55144e28d209cccdf1662337209ac021003e2aea098c14b029a1c0200cc15302c21c0200bc01700322aea045ca5f04c6022a003c9930c8a001a096cc77193e0eba091c00f14c62e9442488470bc504466638cd114b6184c6258cb117cd043e0078a63174a211c42485e281ef211434d40f38346298a063cbfb0f520ab2052c0f714b501a62da89f680c31bfc442400f80d203cc24d8061001e117c0a081a903562a8c00688cd14a6160c06381bf05e619743cd8b11164e106c52f848b0a92043c0af815d0cda07141c0820f0f1a0be439a889b04420292063c06901e6126c0a0800f00c22a8c00688cd0b0604446848549021e064c06d84fd14aa031a088c11100d203cc030800f14a6160c52f8281071a133c25e890f0245044e5818b470f1a020c1a7830e8223254c52a40f381e6003c0308aa300d200344668a530b0628bc5428177094a1a5c2ad81430a92064c0878111037e1e6c1cc8237065d04464668a2f094a043c0a185490326156c5518a55178e036a087c1bd0386061a079c069001e01840d481ab14be11fc529800d119a0e3407981bf0f3608444e38ada81e7294c03480f300c229542c183bb14be0ffa079c00f00c2003452a8a5314be01a40d481ab08fe0482030ca55001a0254034800f14a603cc08781bf14be25ec466892d07020b741378a5b0e521ee4597806107a215fc617856f114d043e04a8a5514be00343dc8a2f01e60b542bf8a350782140c34688a681e7025452f8bcf0019038e4498aaa812b296c52a872914a6010c034800f145e1a4c0a1879501c611ec1408a8901320254087811303660e3459f81ae81c7003c52d8a5514a628bc3948795008600341c68b3f145e296c394879502861a4c02188cd15b60442045c043132e073a034c00f011606a40d5800d132e294c2c18a2f00d2297c5428a550afe038c3c282dd04ee19743cd8b270282297c5a888a705f21e3424b854881c729542bf80e31b96003c0458cf317ca1c14658838b001a1a4c633865319ae300c55280691af60ebc38687390a46297c2ff8d911b0a36645fb8dd31bda1d246918997145e2a140a08c7b12f623342ab894d14a6160c7048139068a0b545758ddf13ae3af41fe833915d2396449685fb1cc62abc3b28e7b0782125c7448b270a22225c5fc8b8702a230a466485d880d3003c04581a9035600344cb88cd14a6160c0218279071a2954034802301e61e943cd82110dc6271c5df8adb102e30e45774069945e29542c08a3500d22af434b4069801a003c045899704f206a40d5806908923252034c00f001a1a4c5528705011632c41c58cf318ce194c3868cd718061ce40718dcb0a46377c19c874314aa28bc7048c7b1b2225342c18e91179e35f41a28d85075e3af46cc8deb1c022bac1fe8bf900d2050c5298cb119e62f940e381c1025a063c31c819b026101a6664806913ae2ba42fd89da826319ec614412d8d26319c5f88bcf1afa36445528d85116a372c382838b0ca6335c60183af0e1a1ce42918dd31bda1d2409640e3801a1ea4098800d0f52022c5298a5512a6160401180e3028a04d42f140e392a604842bf87a907ea038c2f1413194be085c2f188350af904864a9857f132e09e43d48bcf0bc6038c07a408b801a265c4668a2f01160b740908a5301160e040068693145e296c466800f0086295439481430f2a030459f811115b5048652f897b150a29542bf87b90e62226c1e0856e8117022c6e5800d0d262a943828a5b0c26319c329812111ea331c38f88f9185a0fc439c8523145e36442ab894d1c1204c40068693145e022c52d8997119a294c021827914aa15fc39487b902860b543ca816b02d2066c3cb8a4d0cf6258416587890ee21644384413194be35ec09c85ff026236141d78c7b1bbe3af46cc8deb0cbe0ce43a18e5917ee38043a589d715d62ba45568e630eca39ec1fc86d50da232c43818be719e62a3a096cd2315d6275c57485fb07fa28bc34b8e91141e344c75e89da8117003452d87a901162952090c8f9185a2ec207bcbcd0572065c316804081e70bd41798a050f49032663d8be50cbe24dc5f3801d08961b3a034cbe514a62fdc28a8da51b4e2f9c48b881d17ea19c201bc4dd136615543c48015824e0104117400d94aa16045298037001e296c0068a5f0d2e005409c8abd11b6178c23082dd03562a8c4bd858300461e943cd879108a223ec3258069164e088442a8ba2802b050c52a857f001e00dc52d81251546003452f897b0b060b5400a83c1092e2a5c4af8b270a9208bc0cb82f912d100560068d7b001e28bc52a8693154a05646e58c670ca61c1401b873d17620ebc47a88f90e361cdc391852306721d146ef8deb14b604946648a5f12f6))) (q (q (ReplayFast.packedGroup 6 0x157c339802d006616641d5843a81bf10f41cd80d4817f1664195401f8012298446a8a530086050c34c8697038e0df40308a27003e12742488c13017e0b4411a833301e20d8419540bf8f1a037c0b6816b10ca01fc05f806d08da0b4c43f40df94a629540048a61144e01840e381430086007c60989cd00b21e3453888b300461f5c4848aa8803f0df4168850d024a007c3cb878d046a0864580832b06c20a4a00fc18d0e262e12004ca530086050c0e3837d00c2049451380090916007c53088d5144e128200fc01f01062914461815d0f5a063200fc061038e294c53089cd0012007c24482d10a1a049406f8197032606543c68c4f046a0e6c07040df80c20494004848102861224443848b01be298446a89cd14a6010c34c8697038e0b4452a8a27031a179c24387950a821eac6138851151503861ca83d90841007e092814311aa010c513822104321e340c6817703de1eb2004c0df14c223544e68a530286071c1be82d114aa018451380e1003e0cdc5ac80830822230c0ac84d100121eb404f40e181be29844e68a530286071c52a80610a1a0164083891b093a1244609841101ea294c021857b06fa088410c878d02da05ac3898a87152a07b404282050446301c5b180d90b32038207ac02301e9041e529814314c223544e686990d2e071c1be8a5500c2289c0838a530086050c0308125144e08643c6818d0e261eb2083c0430a1a04940118487051228442a08b0118761e2a070c0911a6d037e53088d5144e042c24584a102161224240848b14c223544e68a530286071c1be82d100c214340928427110e074c0468b7701061ac406f80e1073629b421d8107127e0c520e9c061024a042c0a1850d157e109c2458a6111aa27345298059144e103c2f387ed0f2a0712085c05900c2071c52a8a6111aa2734529804302861a6434b837d144e22cc01184870fae22143e28289027a2aa411081ef104e20742cf810a838f29541a241c594c22a0c3c68c590ce50706581885683671bac5d341b185b21af20d7ca550e52289c34b8699159e121c048884f0645069e4e68cee834b1ca461a41a38f1a05da030ca5b14aa1ca402c806111da178c2e08ace80c3296c52a8a6100131a6434b8a27139a1ca402c88b30a9a121c437800900c226344f28215086d05de5ce8c2682a7289c4e688d518262ce42e58c4e8297361c6cc8a4880ef327c3664059944e016401387150d09016602c8adf00ed02d611882b080ef289c02c88e100ee297c52a85810d2e2d3c061897f144e13bc47084870a82222405a40c581220bb2040ca270d2e1a6441c80c480ef1a6434b805911c229844e68cef14a6054c52a817700b22984091814b028602042c1807682ef29545138a5302a61a6434b8059107205dc2f1860b14c1054e0a5814302a629840918059139a1a6434b88e119de0b4452988e10976057c2458ada82bf010c47741538d2e289c34c8059045a052c53081230a42149c5298a55010223844e782e7153e050c0218383179e054c011816b0332294c2bd87f319f6023419e83650651054e4cb82788103289c52d89f50e521ee42bf8c2f000a02040f7854c810309f44fa814311c2289c2db8a5300860e0c53089cd02461ed42f2890f0f1a2b140b58a4d171d016602c869280eb20e44524059944e298446a807503de020402c8a5300ea07bc0a5869902861a5c53088d5139a048c52a858302a601dc6774153944e153452d408194be257404081250f5a1a9a040ca2714aa054c52d4077824a07b40f581ef07020b4425d8527121e01dc2488359061e16fc0428081017e0a5c624407594a6052c02c838105a2050c5138a6111aa273459c81230b0601d40d186990d2e298446a89cd0246057c2648cee82bf298446a89cd0d321a5c0af8cee8347297c60985491466065c0ac84bb0992058a0c2c019026a2fd20b0c1250a920614247415f80ea160c0a58a530086049402c838105a2050c5138a6111aa273459c812309761484487807701a3246c250842b09161fc203bc5491032258203aca53029601641c082d114c223544e6812302be01640a18a2714c223544e68b390246052c2c180751826056425d84c91466294c1c082d102c6065c6678a7d031601dc1428d33061101d634c869714c2048c46a89cd00ea1324677407580b2319c0a58e5914b62954394858315b2002434c81430d2e298409188d5144e3a4403a8a5b0e52294c1c082d1139a0b7c2e08309090e034203ac5e310de121c00083391bbe372c3298c7b0cbe253438288f917d218046638cd1089a23d438d83f102221ce429187431afa0ebc6f58e0107d63614529804314b6184c1c08e6f0d6e29cc3f289e519e632c45fc8be700ea0e9c1fd8aad1cf21dcc0b08d91037e1bac201416197ca31ec6638cf31afa296c30983391b96377c06486d10a3a15042a685a30f32085438b8c0d1049057e52f815f099205620afc1430b0629846098a3312f6295452d87290d321a5c51388d5139a2ce42bf81590976058c0cb8ccf0c5a2934020899f16822e4a0acc6990d2e33ba068ca53008618d45aa84bb099a0c3c0688117117a2b2423a40598d321a5c5138a6111aa048c0a58a5314aa11b441c84cd02be05640bb85e30e5e1fd44ae805882b3295453081230d321a5c0af8a5b0afe049451388d508da13240a189cd14a6) (ReplayFast.packedGroup 6 0x27340a180610a1a0494513891f084e027442687530bc60b7c3d6879502e22e2c151824d02b100ae0308a6111aa273400f8a53009200ac0ac84d100f500ae0048a5f00c2298460981250006179c46a897b139a143402c84270fda08ba010c50d0036008438c8c4f0b321fa2012c5e714c2273428681250f1a15240b78a4d0ce6267c16f87ad0f2a1c4c0158b8b05622ccc0818c110841007e52a834480131a4c0e382d100c2007c004808d066e0da435840098012071c52a806100b2009402b878c804b298446a8a550012018451387150f5a050c0e3812500b2063402b802509161282012c033003e050c52a800900c2289c38a87ad0a720094286812500f200fc0278053016200940c180ae80f3298452a800900c2289c38a87ad028604940c6801f0a72009446a89cd0a1a0164543816d149e169420e85e303061a14000886f0942017c39689790546040c03c807f0562075c459800309f21f5a02bc50d0036008411a8333021600e62cc8b0a803f29540048061144e1c543d681430d321a5c0e3837d05a214340928059003e023419b8b590d6208fc2cc839b072a014401c848b0902122453089cd010e1c543d680df032a015c581893f03ca029c1808484810f0634250403980b2007c19b8061038e0b445ac823f011a1ac42cc8009024a289c38a87ad0286021c02c806114aa071c34b86990286002400f833705a22d6411f808d0d6216640288a61139a02ec2868125144e1c543d68395073608ec1be819900ae022401c815719de0494126879b168e0a8c0ed82f719fd022653089cd00a20cdc04682f9144e1c543d681430a1a0494110880112d6251c49f88c50fa608a45268563059615940b3819d00de27a40568617061d021e0c6891b1001015e38a87ad070e02fc1d4806f0d8e1ca4272405192a2200200fc00900c2289c38a87ad0286071c00f848b09021224530806d11aa128200fc0bb14aa00240a186990d2e071c0308059144e29844e688d5003e0374028878d02b6086402b85f080a3298406e803f0072002426d80bb144e01640308a55038e1a5c34c8143139a235400f891b0e2a1eb41be82d10a1a049429c8051007200fc24888d5139a00240308a270e2a1eb434c8697038e021c01f8475066a0cc401c88d5139a29540048061144e1c543d686990d2e071c2868125016609fc07081590f36060c18c4087810e33bc18d847505a2143404484d10f2211dc07a867681130c6c18b82d10a1a049412f89650f36028c0ed4087807e11d419a83310072124452a800900c2289c38a87ad0d321a5c0e382d10a1a04940118cef08a20382028c1070b32013c028808902160ac404388d5139a29540308a270e2a1eb434c86970a1a049402c80b3012e33ba043c08705a2025c11d83c904bd021e236865b061a0c440f186c9010e27a202bc83900ad025e2cc8097047e200204bc79b0a1a04945a183270e52023c0ec809702fd042e53089cd0e2a0df416880050e32086404883870a8618f45bf410786561ac411d82350822103404782b10546040c08b81b7027503d6042869481c32cdc6778bdd0f36060c0ee81d681bb2984513805900c229540e386970d32050c00480bb139a235400f8c1312360df406e819703261e3411a821916160a1c2cc85731009037607080bb14c2289c02c806114aa071c34b8699028600244e688d5003e1c543cb8a7102da293c20e815914c2304c0e3837d00c203d4199891b14c2273452a8061144e1c543d6850d024a088454a82051506088c165800303c6037426881a503ad03d6011828881c302ec5308a2700b2018452a81c70d2e1a640a18009139a235400f891b0e2a0df41688a7102da293c543841d0b4a0e1c110886f152a0814541822304a6158c4a089430a62268c1de40dd8a1a15540c1831d13d1007e38a87ad05a21434092840f031a007c3c6803902b61c642f8808f0f2211b205dca550012018451387150f5a071c1be82d10a1a049402c804301c2023419b8b5901061ac411f859907360e5405d848101be029c06e81e7015a043448740bb944e1c5404183370086050c07a8a6111aa0cdc4b1808300861c5434c8697144e066405f8221101220044a3893f0aba23141148a4d0aca059c05d89e9021a02b467f40f5949e060c05d841c81c300240308a270e2a1eb40a181c70066122c240848914c2235403684a081bf190c5208064817f0c541888b4708d901b62868125031a34c42e581950f1a08d421080df161500ce0218a550012018451387150f5a050c0e3837d05a21434092805914c2273446a801f123612742488c130066006c010823504322c2c143859916b900ce53088d5139a010c38a8a270f1a05b40b58a4f14e22a1c0c1868500da10741c3822110de2a541028a830446341c12980031282082c2c48944803f298438a837d05a2063469887970f1a001411a8719043231c42108b4301220e1c42687cd0fa21cb4320875f173e1b941864009838e0b440308009003e023419b83690d61007e5298009038e298446a89cd00c20164513801f0916120424484a114c2050c1be82d10a1a0494443803310ca2e9405f81950f1a08d421080df065502fe021818d0bce1e546138ac5043601fc2f1887f136208ec05f4033808614340928427157e103c3c685e703e207cc2a48795158a02840e28a4d0562)) (q (ReplayFast.packedGroup 6 0x22d41d383fb155a0d2c28e86d117f2032202bc76d0905014e0198a5b14c22954028c697141e031a027c86d0d320dba019c6930066296c63f8a54806728bc019404b98f6197a019ce910012296c663861318ce00cc52f83391bbe28b432988f91656253463d865f17d233446548d911af62dc447a871f07e21b842ff8ca30e86012c6e58c771bd63af4679881f1b0a36645fb8dd31bce24a43688703151e32c45f3404b8066297c34c8697028a2952019ca61001232c46338a2d0ca623e45958a5b0c26331c4a68c7b0cbe2fa46688ca911ea1c7c1f881110e720ce475e8e911bbe00cc6e580490a4637ac3a18bf919e638046e58c6717ca31ec32f894d17ce39bc6c88ddf151e052c1d38dd307f6379c1fe89290da203246be8e590bfe2ab43668e79003a112c3b98bab19e900ce34c869706de2774529804300660e040a1800914c60b9c2818a5b14aa1ca40a2876d11662fec2a0807d03de152c21b856910a202441aa81770e321e32019ce910012253401940499b22288c096403f8e9636445b88dcb1cde377c0968d851bd63664700892f15d60e9c5568bf71cf200e600b81310ee62f3467a40339d7a319c51683a511f22cac6638a5b0c2623d438f8c7b0cbe2fa46688ca907e228bc704803312a62952019ccf318ce372c32f83391b22377c40f8739144604b42918deb0e86380449783a702962a3c6588be6804b023419b84ec80371a5c34c8487144e1a0c2cc8878801301842868a55068a0024513801b02860184289833f024a1c9a00dc693144e0184004801b11c229541a28a53004a00ac0a1803314a6006c51381430f5a29845138bcf14be010c389848b169d00ce0198a9f139a2982019c42f068a0b441cc8a27136e0dc401d84a309260a7c154804b065603941ac81ed173a2d3a015c38105a20cfc0cb8193096a243c05a402594c2006c030800914aa254c513802514a623844e78a9f00562f3c01980910d2e1a6441c807518423142019ca5f00860e0c1cc88e106460a6c145848b15b500ae004801b14aa254c12c808114bd006e0048061144e192c24f823d024a143453087dd084227340d8801b0012018452a8a610a1a049411e849f0c9601645138345037e0cfc4df808f00560a940498548805700ac2f387950bce023c3ee87e902861fec0c58971054217da015c49f031a050a00dca530286144c506897306d60abc51c400980122b7c0a1801a804b0b9c1758b3c803700245308bcf14be289c4e680610a1a006c0248715132e238402c827914aa00cc0d88c4d0056265c52f82790006065c01f8a4f150e29c446885a5004a23c42f1402b80720c1c0c9802b1166200201cca5f04f211d40108091011a0ac45b0800504320214101856306be0dec2a182870b3231a2019ca27169e25e4470886f139a1c542d98ccb0a8a114c44e871109e500ae38a87710eee158c2f185a506f500961678a5e803700244cb88e100c201645138a61139a14340d8803900b20184004804914c200944e68a27179e295400d84ef144e23844e681b1169e2c6c286848b0a5a265c34b85b3199620e454389e10c161e5c3cc8a070b4e22ac0488d1f1001006e2778b4f1636122c015873b098a278400d8307032629c43cc8a071156164c231401b870229845e78a5f144e23844e681b10e2a00cc00d833304322d841c38b15149a0172019ca61139a1e34158816f14e22a1c00185a50f6a00cc2f140498286289c00488e114c227340d880610a1a265c02c803914a6298401280490012265c5308bcf14be09e4513852d0d2e23844e681b114a6010c030850d00b220e430585e30b52232454380910f2e0082024c00911c2289c5e7852d0d2e2d3c4e6806100b200ac6774039811a0cdc010403384362a52015ca61139a289c28688e1036229544cb8a5f04f20e34021802b0232064c0b787130136040c3d6854d0046075c0e78aa9138e133458b821118dd00ae52f8279071a010c01581970f1a086414382c5019a00e4231402b94be09e41c68a61139a06c40218a87010a2d840018023039d00961a28a548043347c671401f88c6201c2cc8c1a80131a4c0048a5f14aa0184286812500b2289c00f84d70376050c28982d114c2273446a897b1826310c0c68d310b9626643cb8021011a2d64358823f0b320b94404402194c2313c3c68599000a08d438c84210122110c2a18b5b0ce5007e529801f07020b440048a5f00c2016401082f9011a0cdc5ac80830d6208fc2cc88091002014422b894714c212644e68b07062100860a186990d2e294c00f838105a2002452f8a5500c214340928059144e29844e688d51826310c437899900a60184092800914be2984609850d14aa294c00f86970d32050c02c82d1139a23545138c430bce00843c6897b004a152401582b100660124210823b047e266443783810f5a1e643ca8717009e02ac01a80d302e202145268bad0ce6336467c825314dd013e15886990d2e294c027813b036a01ec6774053831a34c43c687970332054c00282350e321104010806d0b320e6c1ca842101221bec1a480bf0886150c04289cb07522dfc5e983b7168e0944647404f94a60e040b2807f08050126530806103e607c446a89cd05a2143451384071666027421f884d01fe272c06a822103da04a40b88d330f5a2e2c3c88cee806729842f38c1311aa) (ReplayFast.packedGroup 6 0xe603683391b9639bc02e8e5914c2319c516894d19e636440048ebd1d22377c52a8c7f13f231ec1d288a319921cf40308c0317f21ce402485231bd61d0c70083eb0072050c02e8a5518fe33244a68c6718f600245318033007e2fe4642806d19e60e940308a2d0e7a300c19c8ddf1b96228c39c85230e8601f46588be714c2396444a88b3009237ac70083eb06fa0494737871505ce364475e8e91010222544bd8955010e16b42d2860f08ae01fc2f1408792aa3a04741893d15ce038c44a8715029e2e7c15c87cb0d0a0ea439681f681031d841f28e891cf22ab41fd83a702962a3c66e8cdf02722de45dd86f108ae0204001829d029d02063028197010100e65f18bd50bb600e40a58d7d074e0fec55687cf1a4239e415c885c8073396419c8ddf1b9601246f58e0107d639bc01c8d8500f5020638a87ad0d0a0634013891b100901fe3a987e280fb396466483391bbe372c0248deb1c020fac7378009129a3af47488d7d0072361403d8cb117cd01ee72c8a611b22377c54788b519ba337c5dd83a70de20fec5d5886280db01740298a5480c32534633806080bb2fe403d83391bbe372c5298a6100da2f3c52f8c751afa33cc633894d17ca0024019803f14aa017460187230a461d0c72c8c7b0cbe050c60c80491bd638041f58cb100860e0c46689971b223af4748802315b621bc13c807d138e2aa44bc80cb0442052c1d383fb155a0d2c28e86d100322f0c6648da7104234ac392859f0eb101f652f804304f203c45548bc117e901ee529806d007e29540198a6113ba2f3c52f8043070623344cb80231166329456d87a904f2271c2f1828b044204843d98bc115623184231406d98ce28b447a8be50ca623e438d8e5914c225346798d9100123af47488ddf1cde295402e8c0307e20ce40368a5f1af617fc3918b7119461d0c6588c7b0cbe30646c28d9917ee2ea46f58e0107d601f40368a5f00f6295203ecdcb074e374c1fd8de7155a01e473c87030ee60f947448e811d06255449e8c8717f2032a03dc57d106a20c42f1407587ca00742258c6280db00240198bf918ce2f943298cb1067225345308a5500ba28b447a88f90e3633cc60183f11cde39646c88ebd1d22377c63d865f18321ce40368dcb0092148c6f587431c020fac03a8d7d0bfe01f474880091d7a33cc633894d14c600cc01f8a5314aa29845f2805d18060ce46588bf918f6197c3298c1900da377c51688f511f21c6c1f887391b96148c3a180751afa39640248deb1c020fac4598043070239bc17385091b221ca40a1876d0f2a1e7c34b869900d61d841f28e891cf22ab41fd83a70296032c6068c0b0c9e01ec1998719046a0cac0e487e906ce02e203dc01d14a61ca43ca814311662fd447e878d101e2b14081807b0b062ef43b5863080fb33240fa814b074e374c1fd8de7155a01e473c877307ca3a247408e8312aa24f422187c9190e1b3203dca530e521e54205830880d722cc529804300f61ca44598003032e29f415c82830b761fb431985830c9201aa03dcbcd180215fc1aa8a4080eb39646ef8dcb009237ac70083eb1cde2f945308d911b0a366401c80cb181a302c00e844b0c9e0ae430e876117ee0f941d38c1c807339646ef8dcb009237ac70083eb1cde29846c8814b074e374c1fd8de7155a01e473c8039178501b652a806d0afa20d403a406d9b2233cc633894d14c22f94004803314aa01746018c7b0cbe194c6588c19144628b447a88f90e360fc439c8bf9067239bc72c8ebd1d22377c6be8d851b321d043a1806d14c227740048a63006600fc5298a551166010c1c082e70a121ca45fd814300fa1e543f485e314821c6446b875506aa068a036ccc9003201b45e58dd51bce2ea46f58e0112520fac1fd8aad1cf21dcc1f28e891d023a0c4aa8443127a111464387c90686174203cc0491bd6310203ac8310bc5006663d8d9103ea2f0c09a8d911786032400c87c880db2f94529814b17ee06142ed405d945a194c47c860118f6073201fce5914c2319c516894d19e636440048ebd1d22377c7048c7b114629541d2895311f2372c19c803f179e35f402e8c7f1992282460187230a461d0c3a58bf9190a0dfc0248d851bd638045758aad06962ba41d388b519622f9a02ec03f14c22f3c6be8a5512a60ce46e58c67145a0e9447c88a318f6382472c894d19e600246c88ebd1d22377c5298be50cbe2fa43008c030e46148c3a1874b17f201740248d851bd636647008aeb155a0d2c57483a702962fdc0c2894d18ce32c4065403f94aa254c19c8dcb18ce28b453083a511f2228c63d8e091cb2253467980091d7a3a446ef806d09ae31fc6be8a0918061c8c291874300c200fa036cbf919e6319c5168a61074a23e44a68c7b17ca197c5f48601180639bc52a89530672372c4518e091cb200246c88ebd1d22377c02e87390092148c6f587431c021d2c02c8aeb02962ab473c877307ca3a247408e8312aa24f46438cb1019501861bf8bf9190901766338c7b0cbe306202ccddf1c12254c65e4053945e2b3441a88310bc500ce5da803300a6297c5e78a6080a7296c0298c7f14a9014e0048ebd14b6331c0198c67129a0ce465880531bbe33cc516865311f22cac6018cbb1582372c0248deb1c0231d439c85230e8e39641f58a61179e35f46c286131b223a4463d865f17ce)))) (q (q (ReplayFast.packedGroup 6 0x2954019405d80720ce46ef8c67145a2f8c329873d1806253463d865f06fe372c6be83af1bd638046c2801714be186437387390a461d0c6648a5313f2002475e8e911cb20fac02e8e091cb235f46c28a5f18f62f8c00880170012298c01c82d50a120ce46e5894d18ce3af47488ddf0732008c4cb827917f22b542ed8b790bba1b2c1d383fb155a0d2c28e86d1196224da02ece591bbe2bac556834b15d20e9c5fb85dd17f2176a019c7cf006500fe6ef803e80a714240d581bd05d901462178727032e014201cc00914c60b5452a800914c60044284801700a6017452a803912a5017632586eb047a0f244a9803d873206fc5b540398286014c53088cd002e06fc1cc800914c60044284803d0022002453185090072005c1cc81a900b2047c178805314aa29840338a5f00862334517869906de01741d980910ada00a43c68795158a05343c3405d85e21a641b78a61163a178a01ec05d0bc600f4000810880cf093c4ee88cd145e2a145ed80c30d2e2654495869906de308c3cc8a6e80bb0b7c06283b280a729540298a5280b30234033886880a30cec2b840398012298c16a8017145e295401c86970eda07bc63f8a530d32050c0048a630022142402c8a5500a2298202cc49f047a04945308371084a2be403640398b320e641a9401180ba38240048a6300f20ce46e58a5514b61ca451780750f2a050c72c8a61002e00e411e849f0c26331c6338a2d129a3af47488ddf19e631fc63d8949074a197c47c8be916562b0460187390a461d0c0088619008601ec03f806b1b0e35f412585dd1bd62fdc70080588023319c63d8be50cbe0ce46e58729145e1e540a1823d093e253475e8a631bbe297c6bd806b00fa36141d7807b1bd602dc7008bf91816004202ec0170012298c281823d137e024402e8a5b14aa1ca45308c7f001e2b3a03cca5500f2254a03dc11b0142109203cc0170012298c1738503133a295452d8729145e01d43ca814314c21a6434b879700d901d652d8a55145e060c529405d80f60ce46e580791c12296c52a80390012005c5178e5914c239bc6638c67145a253475e8e911bbe33cc63f8be518f625241d2865f11f22fa45958ac118061ce429187430e9601d403d83391bbe372c6798c67145a296c52a83a511f22cac6018a2f1292253463f8c7b0cbe2fa456087390a461d0c0048a6305aa01e470487290072005c02e8795028639645308503047a127c3098cc71d7a3a444bd807d00d621ac08d87dd096e10940508445094e02f203aca5f1afa18646c283af17f237ac700892f15d60e9c5568bf71cf217743b98075161d020616a81430a0608f424f8a5b12e6036c23a8091065a269465a8985072e21f40c381890ef2049c0898c9b0a3101ae3a58c7b0672372c3948a2f0f2a050c737894d18ce377c0408d7b071a01fc6c3824b1bd638045758aad1cf201ac42e40818e9631ec5f283391b9628bc737894d18ce377c6c283af1bd638044978aeb074e2ab46328e79151e1dcc1f28e8912aa30a45fc86be80ff197c5478cb117cd01f64a6807d1af60ce46e58a2f1bbe36141d78deb1c0224bc1d38c65151e32c45f3407d808606cc026825d0c8d01ee03c895314a901e652a8a5b0e52002453180170286140c11e849f07320b9c4ce852106ee149c1b9836d18fe024403c8a330b062b3a03cc23d093e2cb4159847480db2fec4ee82ad0ad21d540bb8043008a2c6c2ba405d945e060c5294033945e294c53088cd019e25ec5f58895116e038c57980c3132a1ed431f867509fe00ca01cca2f007100fe3b48deb143a1ae45d4403998ce28b46798a5b0ca62a4c47c8b2b180600e46be8723002e297c30c8e59198e25346ef8c7b0cbe2fa45608d8517b21d0401f8c6718f6197c6798613129a2fdc2ee8a8f19622f9a01fca1d007e37ac3a3876907d500fe679894d18ce295452d8c7f0ca631ec32f8be9158228b447c8b2b180600e46be8d8517b2294c39487950286297c02180170c3239640048ebd14c63a446ef8a1d1bd61da401f8a5514b60144530403f874e0b541c683fb155a127c11e850304ae276c5748e09073206fc12c899d1676100c15a879703d20c1201ccbcf14c100ce3a985e2802f2ed45178e5914c2319c516894d19e6377c02e8039179e35f403c8dcb067201ec52a8c7b074a228c39e8c030e46148c3a18017001200fc5308039179e297c03c899704f2050c658837d008600cc01180f114aa0a2c5e087c9119a2b6c4e3822112f221bc19c8ddf1b9601744518d7d19e6319c516807b074a1cf460187230a461d0c6c88b7118f6332472c894d1d7a3a440308bf91b0a321403683eb17ce22d454783a707f62ab41a5851d0da22f0c6d388210b3e01f200bc65f06fe36140248deb1c020fac4fc8a6117c631ec66483391b962f3c6be8e59129a00240198d911d7a3a446ef8bf917aa176c45a83a707f62ab41a5851d0da22f0c00b813516f632c41f4407d94c2233438a87110d0a1cb43ac407b80ba31fc52a407980ba2b7452a406d929a32c46648d911bbe0dfc5f38d85116a36645d48deb0ed100e602e8e5918ce28b44a68cf31b22002475e8e911bbe39bc0368dcb067200e452f8d7b0bfe31ec1d288a30e7e148c3a18a5518fe332439e8061180636140248d991bd62fdc7008dd307d6379c03c870300f632c45f38bf91909) (q (ReplayFast.packedGroup 6 0x298446687df00d501b62c1847c80d71eec3e089f680af002401d814100ae06540f884f680af298c16a800900760f0415f823d1626140c012851f0a4a125c1ec806b1972015a035cd090561015e21c8a6c8083298400483c10c960afc49888cd05aa08f45898017024a05044bd84f710b227dc5a38aa6803f298c004801f14a900ee6798d7b18ce28b447a8cc714b6184c38f84e914c600242958e091462297c24b81411d7a377c19c806b1b9600ec6c885ff0e7e148c3a18a550e520e94459872500ba1a1447c8b2b18062dc463b8deb1c022bac1fe8a611cb201046c288bf074e2ba434c869712b200f461f85971cde02942f04041958232c465d403b80d6298c52f8a550012296c51880170a561ca4342872514c20b5428f85250782140c24b845512f6257c02e803d136a2d1424a88b3024e020443e804102ea1de402b803b01b6058c0488789130a08ba01ec95f12b229844bd8a5b0e52014401e826b0ea6141c2f185c10f6e1ab4685406b8012298c00f8a5480a734ac4598a61119a28bc612897b0e4a2bb43dd89f680a32864071404b802e0024531850905aa05041cc81bf14f2006c30a80530095013e23c827080970f3c219403399e628b447a838b0e3613a4531852b1c1228c419c8dcb1d7a36442ff873f0a46194c3a18cd719761d2c6018b7118ee37ac7008aeb0bc22ba41d388bf1b0a012c019403d94c223344ac89f704d6011a01cc661024500c60d581a90a12014c1768b8d037a070c02840298e521e5200fca310a5634ba00dc2d1073234242178628802f002400b849714a61c540a0801b14be11ec00f8a2b0a2e179c2e58a550306296c286812510ee00a469885f5011e052415883c515e2110458084490519007e5178a6314a6005c00d8a5f05aa00241e0849704ea140c0a087150d0a179c52a818314b62b2c0928149035206ac20781d10cfa12e434b804f19fd006e5178a53003629543768849108e178a00dca6314a6005c00d82d500120f042818a6101c6050438a86850bce009c52a81831a421f3c45984d70e5a296c3eb852b152e13dc22b8467164e26b40cd866b03f619e200dc0090782192c52d818314a9005e00b8a63145629843ed8849108e178a00bc913145e006c00b8a5f14a600e401880090cc2298446789cd0266296c28482d508f6050438a8697132e1c744a786990bc6121c0a385a5052a0244010801f0f2e0dec0cf82d716fe089433740318672377c3828c7b1906330c47c894d18ce197c5f4860111ea1c6c6798c0307e2006c6be87230062372c29187431cb2005c6c88b7100720dfc0968deb1c020fac6c28cc914c2155c52f8ebd19622f9c45a83a707f62ab43b2803d1c12297c0608008807b32c46648a5b1b96396419c8be318f636445298ddf15d2398c73d83f90daa1b4452a8bf913f2176c1f48bc302722de41a1403994a6060c52a40318012006c52987150b66297c018847b14c2294c00483850f52277452f88cd009e098c1be828904422ac452988910e2a16cc0c88a6113ba340c34b88cd0bc6253c0b981b90eba0b2a00dca2f003500ce65885ea8037005c0048a5314aa22cc33084631022204c019813309de006a019ca530012135c29582d5019e1e240bc401b94a61c5428b869703760e444af85e3090e13fc10985ec802f244c00b8a630d2e238434c8cef139a298200bc0090282126c52987150d2e005c28b85e70d3225cc2438a61139a286c4c68a5b0a1e10bc4db801a802f005c52987150eda295200bccf314aa294c4fc8a2f14c2155c4668e5917c61c1463d8c83198623e44a68c670cbe2fa43008c0311ea1c6c1f8837f0e72002452d8d0919923af438a8ddf129e005c6e583390066148c6588599073213843a1887d17f2382452f8d7d071e176c3a5825b08f636142ee86cb147a2f6401f83a716f62bac57483e9155a398c36887651cf61b541fc40338012296c6848a2f0282294c38a87ad0d05005e5308a531122340c2d7863d0f6a2722008c2a307a2040c08040099a8a050c00880170012298c01c82d5007a142411e80330c96127c0928425162600941b88b3300d6127c1b887dd14c225ec4fb869704421d4c34c82ad05be1e44026835b0a9228cc0f98b47145101ae52f83ff009a1e4415782ee807b050c1d28c7b19e62534633806d00ea396401e8e0900720ce46ef8dcb006601ac52f8c751afa33cc6338a2d074a01b439e8c030e46148c3a1874b199228bc1c680170c3229844668c7b001200444a68ebd1d2236141d78deb1c022bac556834b15d20e9c5fb8b4d0bba216c24f821906e22fe46588b7b0c4901d62b3837e80db005c0088a550e52002453182d50a12127c11e8181035a22cc157874c807b28bc019806b14be0e340218a61119a002453182d50022142400b8399067e008c4cb8b4d04f2216c0b78aa915aa0844081829b007901ae5e78a6080cf3034605844b0c9e03a41da405d9152222443e403399e6002453180390672372c0088c67145a253400b8e911bbe294c5f18653006639bc32586eb1cb20f2452a8bf907ce27e463f837f06a2332437387390a461d0c53182d5093e33cc28480251d7a01746008371028501765fc823d067214244a68ddf18f6176c6c3824b1bd638041f5876107ca3a2473c8aad15d638241cc8b6b009a04fc352403399e6294c52a8c7f00ba) (ReplayFast.packedGroup 6 0xae52f837d13a100966c88e911b4e23945e18e6f09a9008624f83710285006e026835a802f1a6464b40118efe265c34b8b73141e0af455e82910eae255c2f1400d921a202411f8a76801319ac3728594800f001c513800714c2008452a801b14c200240068011024a143424b83c119da15ac11f8017116620044ac4021974a212442385e28037298400480071a1a2e9442488470bc50046510801114aa001c1a24011800e289c00840178012050400681230a2601b2008ca55002e0e04004800714c2233c4e6801b000e2984467897b05a2009400b8a550022265c006892d139a277c0048141024a143424b8799005607bc38a87170df6048c0188b6915fa1d4c52685e305be00cc4cb847908e6221c0108091159d00ce0b48023006a2bc4237401b94be11ec02182631552004400d402b85a200240a0800714c2273400681250a1a125c3d6806d0b9613dc698847500420244046878d046a2c2c2cc86dd12ee150c0ef8b7e80230b440038a61119e273400886990d2e33ba012c009000e298446789cd002e343409789190066298400480071a1a04bc4918925123227b44f0845514aa00940a088cf139a003400b8afd149a05bc3cc802b0e12220c55584ac80670fd449f894e804b001c51380248063247448a898110010096004801714c2081c00388cf139a332c48c89f7129d006e459808b104e324a008c017070206fc1cc800d0046001c28680250012126c0a08d0d009e2db459780a900620dc400d83d107a62dd40f8846f09c60044239823701a900566bd8a5f1b2217fc640400d800e289c0048007002a295401984970019005600a8a55000e0d1200ac009000e00cc0038009006e295452d8a61139a235459c8a5f12f6060c087849707820054168823d073206ba01bc009000e3434019c95f0d321a5c0d38a60801b09ec1a24007976a298c00483c1000e11ec0068033192a098413382d507ad00ce531800714aa0024292803705aa00340198cc9002e147c72c8c67145a32c41c5838d0672372c24b827b024a050423d8a2f008615ec7048c750782140c75e8cf31bbe11ac63d83a519ae300c0308bf90e72148c3a1874b172a00e40248deb1c022bac01d8b951166253463d8e5914c2382424b814119e625ec26b87c50f9a07d43eb8d8718aa160c2bf83a70a922ba40cb8bcd12be01a42f0403b94d618dc554803b0972057c48781ef0f1a1eb40c6403b94c6125c45982d50782140c0a08cd300760c0416380fb059201643eb851116c100ee27181250782125c0a08b4714da062c2c187d70f8a123452f84710516041416685ee8073050411e82bf1a12009458983d90f1a0ac404e816e806728bc00b8183006500de0048a63000e125c13d895314a9003653180090282001c24b827b145e005c52d8a550e52060c0148a611512293400680330a4a1b0c04a869912b21a5c61f40338012050423d8a2f00520b540af87890086026453e8475071a2a24526816b0e52140c5a383890f1a2d840028235186202144d2898518f900365308bfb13ba29844af894f0e16178a003c00914c60f042818ebd1bbe297c6bd8007001a29545308e5912f600cc70480370066254c52a40379b960ce455a82d5154a06a40d58179164e32c46c284e3006e002400b804f05aa0f0411e8a0304e62c4c239852f008100de45f83a715d2398c72c8e091bbe33cc6bd8c67145a23d41c5871b09d2364452f85ff0e7e148c3a1874b1166361445f800914c205044a68017145e309451f83a518f6048c66b865f0fae300c40a880f0f762f64557803f15d62ab473d877307f21b543688703151e2f9c664802912be014c5f98b6916322a5a019c009000e298c00683c11416218464a847308f20b9c52f8017028229e452a8a61164e140c6298125092e01441c0804b09c622cc0198a6112f600241e088cd0072265c231892d02a2165c40086990d2e2a844858115055a1cb437d85a10aed00ce1e1887f134226ac1cd81c0801b29545318a5f0012001c530897b001a0f04281849705aa05e43c480159166296c3948a61145e31fc3b6895f0e4a003c4ac88050b2e2004408823f007a107c00a8428801b296c0038a5f0012298c1e08503047a29844bd8a550e520b54006800714b629543948a5f14c201444bd87b9119a00e469588b3159e27142e089f70ea6178a006c00d0006257c01b400d8012298c24a83c1092e2d1416a8a550e5208f42818475147226744d289a909c200342a5401f926227da003cd7b14be002453183c10a06125c6338141129a3af46ef8a310a56382401d8a611cb2014400f82d51962015c52a88b309ae0174258877900f200cc2f38bf914c2297c0048497028223340338815102601d403584eb0fd61f9c48c892b0f6a196400340679cb20ce46ef8dcb19e635ec6338a2d11ea32c41c5871b09d2364452f85ff0e7e148c3a1874b17ca194c66b8c0316e231dc6f58e0115d62ab453085570eca233465d8009092e05044a6801708c6160c2bf854918f61aec0cb8797190a32ac3028d8512f6265c45f806716960e9c0e58ae91992398c1ae8d3a806739bc5928033047e3a0c4ac85971002160c0b0407994aa015c5318a31001214ac52f84b100ba22cc00f803b196229840288e59024a35ec1e08497028225346338ddf00da1f5c40a80751cde00cc6988bcc80eb))) (q (q (ReplayFast.packedGroup 6 0x295465380171112266402880f3008a015c3cc8a6f13a6210457f84a114ee0a6411f893b00121eec4888456801318c42bf87c68007295400380030012235c4ab85e28013007c517886f000e03cc02580450006018434b8a5518fe1c5445682dd0702050c38889570f5a2bec34c85e30e5a009c64b820900021dd4254888b113208844b5891b14de172c01889d3001209942c582908007001c00f80f30096011452a8023005a332446a8ebd11b22fe4679870519620e2c4a68a2f18f6320c5fe8cd7180631d40928505115a36441c08dcb1d222ed4633865f1832012439c852303ea052c6e98ded0e92000c00e8bbb01063964029869912a2004c1bb8c971afa01a41854003800e007c079804b008a33cc3828cb1071625345178c7b19062ff466b8c031b962ed4633865f1832012463a87390a46364452a8bf9004600b466481f50296374c6f6874911aa3af446b87dd1d2200641bb8069009e39646be80028033001c00f80f300960114679870519620e2c4a68a2f18f6320c5fe8cd71806372c5da8c670cbe30640248c750e72148c6c88a5517f2008c0168cc903ea052c6e98ded0e92235475e88d70fba010c1c08e911cb2000c6be804f003216042f3807a8033235c3ee800701e60b74027858300d2160466685210a4e15a43c6834712ce086457a4003996236446e58e6f129a001c00c84d51d023a0c4aa8c01127a321c0018aaf002500b6025800700f20ddc02d4023800e03cc025802d10ca01f402281250a0a28bc1c080230106014a011c00701e600b41e5804b008a008c432804314aa28bc1c0803f0bce1eb40a187950f3e1a5c34c84010d82259c2c182ad0102017201fc007003e03cc016804b008a008c03e804314aa04942828a2f05ba0e0401f82db027e1e942c18065123612846538b4909521a5c24582ad157a2aa457f890880cb06343c68b0101f200ac042896700ad00fe1e48a2f05ba0e043c88b8100620b7c25086970d3200fc4e3405d8eea01aa016c04b0702001c00f80f305ba00b472c8083177600740228cf30e0a32c41c5894d145e31ec6418bfd19ae300c6e5869318ce197c60c804918ea1ce42918d9114aa2fe403e8cc903ea052c6e98ded0e9221bc0928505115a3a443cc81430d2e1a6455e8c9700a602ac1bb8069001a1f141228d7d00263af453989e313de12ac503871709421eb401880ef098234f2029cb7711861eb4032402d80862954022801f000e22b4025838101e600b41ba837700d200340408b8100fd00b600f8a2f0d26010c0228125000e03cc282804b0702014c2f387ad02861e542b080d105322afc050878d005a0ac2029c007003e03cc025804519e62fe403e8cc9145e253452a869318ce32c41c0812500a6010c517805d00ae179c4b385c30f2a021437440539afa00643cc8705071631ec6418bfd19ae300c6e5865f1832012463a87390a4636440fa814b1ba637b43a4886f008614144568e6f1d22021c48d849d0942050c34b8699091625e4068842b157a325c2bd81ed0f2a1e34396861f1cb2014c2c184d5001a3af412284ab14e5021e6788b80810322b42f387ed0a961a5c34c89090b86015c147820880ff22b40068a2f0d26010c092850500ba33c448d84a108562004245878d047e2aa40b7811d0ae500b6016818a80fb007c5178693008629540228125000e03cc28288ad00960e04014814305d21c842c1806906aa102c1bb80d110060e4a03dc5690f2a10044b34079808628bc34c80290ad210041704061800e1a6401b405d994e015c3538137009f22b4517800d0f8a221442085e2808b296c52a8c7f145e295452d81430052001c2e38729115a012c1c080f30eda1a6439287170d2e325c17487210b06043c123837306ee262c022804b0702001c52d8a550e42007c5178029028622b4174810f06ee1ccc07985210b061db434980430ac2102c20080ed01d600144b3849115360fbc27a80d0808b297c4bd804f05be0b843c885ab0d56035c00280450d1e078448d882f13fe27ac0fe805d095a249a009cbe518f6372c737894d1962032426a86d31d023a0c4aa844502560d0c00940578d2e015a002ca5b0b8e1ca445d88231772261428888030e660ac400288d300c101d61e48a0080cf019468c405b800e2b8441187150245007e025801f000e14ac079401f803e001c1e080f2803f001c03c845d0096298c16e807500b601e4033897b037e298c00f83d680eb298c03c800f14aa001c3bf899700e901e600380f300b629543258069092e2c1411f800712b201d645d880080db179c01840678096019c52f406b91762022034c6a10245019e00380c101e5016e025800700b614ac079406183c2111c0938abe80bb296c17f872b1269016e5178a5b000e295402e804b0782030452f897b00960b740038a551176296c394882303f22ee4091863b0c121c5402d88e880bb03dc2c0882280b7296c4b781fe801f19840074059915a1dd4406401f8782233424d823904da32b4110801e80af1a64027405395ce30f4548858e809f2af446d82ac80971a640038697157a28bc51a8a5480831e4450082a2807f0884104403d94b6302404f804d0f3500ee4578a2f0d2e1a6455e887880730d343394037945e20dc34b8abc8067297c41b883d1082178a018ca5b0a0a04943cd8caf01de027c3c8805b01f1) (ReplayFast.packedGroup 6 0x12a44ad85870da621bc44c888b1236251c0028045176e29bc2e583eb0046274c1a1866b127219ca015c05100ca295c657809114b614140928c5b145e00cc52c8a5314aa31ec66489f917f239bc0238be3158e1394320863b0e5a18745db80228037294c52c8a5d145e1c54019805100ca296c02d822b00560f2c17187ad003500ae5298a5500ca295c52c803300a2296c282849f008e29745178715024a08ac01a83cb006209641be801700561eb452b849f14b6049428281d718b6004c00d82b100be028c1bc82a7084900c652e8a2f0e2a295400587ad0061016e38a81a90356012c00d4031945e21ec3bc8a5b14ae01d424f8013009a00c40a1403394ae2964019800714b900ce52a8a5314c220fc4578a2511aa21bc4428a5d1132222c034805a8047175c011803280b7235402d800914dd01a639688b880cf003c0ea400586720012032ca5314aa323452c403393fa00ca01ac6990d2e0fca019cc1f0ece007c1d6801d00663a2c01a40639d1200d200fce91003d018651885e70e0d00c60188a568033006452b400b8016297202ec00f06a1015650a8054807f00fc52b402587e2009202dc9c313c6270202bcabd115a21e202ac89912f21992029ca5d0d2501460288a588047175c19c802280a3014452e80f314c100e66c885db198200e2007c00f14ad014652e8a57000e2962025c5e715f5010619c8c908037295c00d8040808f294c52c8a5f009629745178699008d013e52e8011145e0fca025ca5d000e295a023c01102f9011619c8c6c8087295445785bc807f2a6401ecbe31932294a01ccd9100ee0fa2015cb010055000e0018a5c806f298c41f8a2511c214a201ace910ded00ce72c894a805f049428285f9157e01ca016c4f9103620ea001c00314c100a634c8036801f253400740259b221cfc64f8722804737f428e402191ea1c6a00fcebd0df9007675e85de8033127c01e40178042295a00acab90559004e1ad8a5680231a5c52e40098e222972001c009000e000c52f869914aa28bc34b83f28007007c001801514aa0024003804b002609641c080030d0e004200ac99717d5004e517800300121c5400382c3004e1a12007c3df17f90026001800700120fdc34b869908622952004c007003e03cc02580030702295400c801314be010c12c800906ee003c4cb877f16e609e45ab40098032012c1c0801f0006005400380f314aa06fc0098a5f0086096415a8a2f0d26005c245885b05760a2c09e821103de07ac0f680290f360adc00482b102861eb42174017803e000c4668a2f1699004e5178007105603cc16e8013119a25ec19280510d2e005c2f1888912ce1e640238a6f010a279c4fb803904421abc19083108033000c00f800714aa20ac0258381002603cc4668585179e265c3bf8a5f19b62fb438482790086003c4bc8a3102861a5c64b8abd06e60914546828b0442167c3cc8758802b001c52a8003003e1a5c00980151462296c34c85c70e521edc41588af0eda325c2fe87170d5618bc36b85e304861dec42f4015800e03cc0078a5b115e0ba2009c8cd12ea263c5f6400b945e0f6a004c07110ea036403188688007001c001877d14aa05542f140058a461d12001c00701e6012c1c082dd145e000c0df849f000a002452d80750e2a050c3d68030801331fc52a40058012236446b88d50fba28bc52a8003093e012c0df800701e60b7400980090fba28bc52a8003093e012c1c0800701e61ca42e380290286181c51988230e42048c1bb88030e66002c002401394b6141403a8021164608cc3cd83d705560ddc1ad85e702861e5434c85e31466325c4b382b100e2035a005c2330561002600f8a2f14aa001c4578003093e012c0df80f305ba0e040048a5b00ea004c0258003037e001c079838114aa002452d80750f3628bc0108505093e0b740218b810062179c3d687950015004e52f897b00ae0f742e1814300da152a005c79f08061e4469481170562020c1134009803e28bc349804b000e208c014814307ba048c245897b06e621ca001c00911b2235c3ee8007145e000c0198a5f14aa03cc0228505115a012c16e83810016179c0f881f30f5a1e5434c89510bc62af44b385c315fe02142a58633174601a4183852106ee0154399898905620f6407385548017372c0018007003e03cc0228cf3145e00cc382894d18f6320c5fe88f900121f7446a8cb119ae300c00a8a5f0bfe36446bd800b0e3613a439f852314aa1a4c633865f1832361445f8dd31bda1d2475e8125115a004c6648be70032002400f88d5196228bc63d8007000600cc52f8a550d26319c32f894d002633245f38dcb19e61c146418bfd11f2335c60180150bfe36446bd800b0e3613a439f85231832361445f8dd31bda1d2475e8e6f1d2220544078aaf151e1c0c00e884115fe0ae426a8e58803b235c2f14019801a160c2bf86a7199a1dbc0cb8aaf179a2a3c0128e588027001c079804b145e1e6446c88d700a225ec45682dd07021a643b6802f0ad22af44a88967184606842cb80850d6a1acc475893505d2160c0348ccd06ee065406c8527033203f4110864c8013000c52f897b000e28bc0198a55008a0494079850500960b741c0805709420b7c4b38143010a03e400488650f22036401a85ab03de00a43d680668013007c517886f0006297c003897b0d2e)) (q (ReplayFast.packedGroup 5 0x1c00082c28013294c52e8715004e2bea000ca5d00160024003800100221a6455e88ad0c21002e0008a57008e002412d847b1929002600380370009000e0018a56800f296452e800714ad000652c8a6114ba28bc005869700021a6402b4001801a295c52e800b0002294c5178005119a2b0c34b804704b20df45ff86990bc6009c0bd801504420a4415e899700b1000652a800d008e002c52e8a2f000a1a5c5298009179e233456d848b141e27cc12c8a3d170200dc38a89570f5a178c0008018801b002c5298a5d0e2a001452b82c3004e2bea005ca5d000e295a004c37d0ef221ea002ca5514ae2974004803b000a014452b80c1008d00260038a58800b295c52c8005000e2972002ca6114b2294c52a806514b6295c09280510a0a011c52e80110e2a28bc00482d5000a131c25c8be10096016c4ab8143004e1a642f184a90ad2313448d820919e201bc534400594a6295452c8be30e0a27e45fc800f11f20194504802114ae31ec01e805d07e2296c664806719e6253465587390016372c52e8a2f115e00cc73780131cb23644024805318ce176c5ef8005001a297434c804e801b35f400685870bce0114021841707d60ae43b0801f075a00740318b7d196200e43698040801b294c52a8a59001600cc0328a5b00a2141452b8125115e29745178013004a1f746588caf0122316c0eb8dcb13f22fe45f18c7b007a0174664806719e6253465580490e0a003c47c8a0900420fc439c8d9100a6319c2ed8bdf000a396438a801b1cde011c6be80170b0e00e456384e5001a0114369863d0c761cb401683eb0c3a337c011402594a6295452c800b1b96295c03289f917f22f8c63d803d00ba296c664806719e62534655801300921c1400788f9141200841f887391b2222bc52e8a2f00a6319c2ed8bdf000a396438a801b006a21bc6be80170b0e32c4022803907d61b4c015401b93b2015200bca5314aa29640058dcb00a2004c6c8806514b62f8c5fc89f914ae332463d803d00ce33cc4a68cab0a0a049452e8a2f00a6319c2ed8bdf1afa161c0238033196200e43698e5900ba0124382800f11f2282401083f10e72001402283eb18b639bc2c180270afe010c0a1861d031e008c0cb86048027297452c8a5300121c54030806514b6005c52b849f024a014428281d718b6004c017804d086a1e42004ca5314aa29640058dcb14ba28bc38a801119e600cc52b806513f22fe45f18c7b007a0174664806714b61c1400788f9141200847378047003636440128cb1007e396454080490d26012c57d800912ae00c40148a5c8063319c34c85e317021cb40138d7d129a176c01c8569192e) (ReplayFast.packedGroup 0 0x14b2000c52b8009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000800840000044800040000000000009000a000000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000800840000044800040000000000009000a000000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000800840000044800040000000000009000a000000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 85, 87, 100, 103, 154, 171, 174, 178, 202, 207, 219, 235] 0x8000800840000044800040000000000009000a000000410200040000000 hsat ?_ (by rfl)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
