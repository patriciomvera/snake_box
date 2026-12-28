import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x121892)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x109145) (leaf 0x1be36c678cb)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe6dc6250)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c440871)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdbdb024a)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xbdd742e6)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf55e3258)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3746a895)) (.fork (leaf 0xda1ac2582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba15426845)) (.fork (leaf 0x15e2b45582b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e23bc738af)) (.fork (leaf 0x19a2444688b) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd45a1246)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc2a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb4d62234)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde19c2782f) (leaf 0x114621440))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de39c578a7)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a625c49883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe0dba24c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce38c53867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11f80e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfcdf225c)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e636c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a452889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd0d9a244)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe95cb252)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1bc35867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17e2dc4f897)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1a224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e80c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f891) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2f45688d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2444788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd7da8248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8d6a236)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf15db256)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021c428831) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc5d8b3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe3dc037e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043e861) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x120810)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xffdf83ee)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33863) (leaf 0x131832))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23a472869)) (.fork (leaf 0x15226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xced96242)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63cc6d8d3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x148860))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe7dc8250)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f637c6e8db)) (.fork (leaf 0x10a16d) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3345688d)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x11018f) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdcdb224a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a839) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbfd782ee)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x6704e)) (.fork (leaf 0x1822844f899) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xd618c2582b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc5588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c6786f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd5da4346)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb6d66234)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14227c4d88f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b826)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x108a0f) (leaf 0x115623444))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1722dc5a8b3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe2dbe37a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc758723e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xfedf625e)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea35469855)) (.fork (leaf 0xf61bc3686b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da3946686d)) (.fork (leaf 0x15626c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd259d338)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb2d5e2ba)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xeb5cf252)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f636c5d89b)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e634c59873)) (.fork (leaf 0x16228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xdf5b736c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c63867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f2fc)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1101a1) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfb5ef3dc)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b899)) (.fork (leaf 0xe21b435865) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda1ac32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3b472865)) (.fork (leaf 0xee1cc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023c460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12c8a8)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xea1cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de39c678c7)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1288a0)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c728c9)) (.fork (leaf 0x14622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcad8e240)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x101dfc260)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23a472869)) (.fork (leaf 0x15224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc214427849) (leaf 0xcdd94242)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe75c7250)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023f44087d)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e27c4780f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdc5b124a)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x106a0b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11d88a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x5702e)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12d82a)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea35462895)) (.fork (leaf 0xde1ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbe15c27847)) (.fork (leaf 0x1762b45588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2b44888d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd55a3246)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb5d64234)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1622bc568ab)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2644a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xe25bd24e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xc658523e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12f8ae)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 10 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d21e434867) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d22c454889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd1d9c244)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb1d5c2b6)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17627c4d893) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xea5cd252)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xde1ac3382f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee35c5b897)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e638c698b3)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdedb624c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61cc3583b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfadee25c)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19e27c4888f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd8daa248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf25dd256)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1d439863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da394668c5)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe45c1380)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c841) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc9d8c240)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xba1540e815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x130830)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d239454869)) (.fork (leaf 0x1922a444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x122814)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x129822)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe21bc3584f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x10413f) (leaf 0x1be33c4f88f)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021e42c839) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc0d7a2f2)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x79072)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf85e925a)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be35c63897)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x133836))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de33c5786f)) (.fork (leaf 0x13e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe615429813) (leaf 0x124818)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e639471863)) (.fork (leaf 0xea1942a835) (leaf 0x125643484))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb7d68236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x110a1f)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c436851) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe35bf37c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc7d8830e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xff5f725e)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba35462895)) (.fork (leaf 0xda1ac3182b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe214426811) (leaf 0x123816)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc32855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11a804)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12a8a4)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe05b924c)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de39c718a7)) (.fork (leaf 0x1021f43a86d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc4581300)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12620c09803)) (.fork (leaf 0x16629451883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 13 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b435865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee1cc33863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63d479873)) (.fork (leaf 0x13e23c4580f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12589a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbcd722e2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf45e1258)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1141dd)) (.fork (leaf 0x1e61dc39863) (leaf 0x1378be))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1a233c668cb)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe65c5250)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c72869)) (.fork (leaf 0x14624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcbd9031e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1025fd3f8)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1d432825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcd593242)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe6dc638a)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b43584d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023e440879)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdbdb035e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c848))) (.fork (.fork (leaf 0xda17426845) (leaf 0x11d80a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x4e01c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf5de4258)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61bc35863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd4da2246)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb5563234)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xeddd4254)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12781e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de39c63867)) (.fork (leaf 0x1021fc3d85f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11f88e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x12222408809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12f82e)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c69853)) (.fork (leaf 0x1d21c434867) (leaf 0x106605262))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722c454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15623445883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd159b244)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb155b2b4)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe9dcc252)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1be35c4f897)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12689c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e88c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c48821) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12e82c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd85a9248)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21dc33857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e25c4781f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf1ddc256)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba354668c5)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe45c124e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043e841) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x120890)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1005f93f0)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 14 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce19c31847) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xde19c17827)) (.fork (leaf 0x1722a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239464869)) (.fork (leaf 0x19226444809) (leaf 0x140850))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239c728e3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe7dc838e)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f63746d8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x17e2bc4f88f)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb2362)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e434839) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc05792f0)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x7506a)) (.fork (leaf 0x1c22844f899) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf7de825a)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b45588d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de39c5786f)) (.fork (leaf 0x10f18d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd65a5348)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11b806)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f636c5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c436869) (leaf 0x13683c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa25449815) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe35bf24e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f87d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc758730c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xfedf63ea)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235462855)) (.fork (leaf 0xf61b435863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3945686d)) (.fork (leaf 0x1962ac45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd2d9e33a)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb355f2bc)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12a824)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f636c6589b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da394568a5)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdfdb824c)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x104a07) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc3d802fe)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11620c05803)) (.fork (leaf 0x14e29451883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfbdf025c)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43584d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12581a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1dc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbc5712e0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf3de0258)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10f1dd)) (.fork (leaf 0x1e61d439863) (leaf 0x13783e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe5dc4250)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c728a9)) (.fork (leaf 0x18622c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152874))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1025fd260)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xea1941a825)) (.fork (leaf 0x15229c52889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xce595242)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe75c738c)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x10616d) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc4087f)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63dc79873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdc5b1360)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43b839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xbf57723a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x6604c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12d8aa)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac3182b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2b44680d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd5da4246)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce39471863)) (.fork (leaf 0xf21d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb6565234)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4d897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xeedd63aa)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2ec568ab)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe2dbe24e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc6d8623e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfe5f525e)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1b435863) (leaf 0x107607262))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d22e454889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394668ad)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd1d9c336)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb255d2b8)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeadce252)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f636c698cb)) (.fork (leaf 0x1de1bc35867) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c4f89b)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e638c69873)) (.fork (leaf 0x1a224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xdf5b724c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c638a7)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f23c)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x340380600a113826048020) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfb5ef25c)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd95ab248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ea3a472865)) (.fork (leaf 0xee1cc33857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda14426845) (leaf 0xba56d236)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f460881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12c828)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8c5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x128820)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xca58d240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xea1541a815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1308b0)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23b4728cd)) (.fork (leaf 0x11e23445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214427811) (leaf 0x122894)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738e3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1298a2)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63746d89b)) (.fork (leaf 0xe21bc3582f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de33c5788f)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b3364)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc157b2f4)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f891) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b45288d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x114a27)) (.fork (leaf 0x15e2444788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x124898)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf0dda256)) (leaf 0x1a233c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c436831) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe3dc024e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043e879) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc8589310)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xff5f73ec)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba35462855)) (.fork (leaf 0xf61b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45588b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15a2444688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x123896)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc32835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb4561234)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xecdd2254)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2dc578a7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe05b9370)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021f43685d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc4d82302)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x1c62cc51883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfc5f13e0)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf61cc35863)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdb5af24a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee19c2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xbd5732e4)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf4de2258)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ba36c668cb)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe65c5388)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x121812)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x102dfe260)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdce32f866313b10dbe4e387a314fa1e821b3c83b13b10d9670582631c190d86349869104990d7e17f895a86bb262c1adc6030d590d66347868d04990cd63bb833482e705cc4e24357911a21821a3c64f14ca19421a0c7d50fae276219fc9c90f8e29f43e2433d8e7625cc45f43398e5e1e8a19ac807110a219a199c68b13161ab2198c80f04990bd617a89c8865f1a2c4e6432d8486089a195c9c502621154149432588aa115c3274321931a1ab218fc60104990c764e285ff0c9d0c6e0c3822686330e3c1c5824e85c7186c171431782da271218ac7c914f21f32181c9cd12c62a244af4301938601dc11680d285ff22bc458824c85fb1f643e9825085f726244e642e7938e14943ec87a685c717fc45885e081df03b4077824e85c338b471e42998532328a16fc29919410b7614c8c9e85b70a6464e42d98532326a133c26717850b5e1338bc085ab099c5df42d384ce2ef2168c267177509c61388bb4859f09c45d942cd84e22ec2165c271175d0b261388bac84ef09dc5cc42c784ee2e5a162c27717290b0e13b8b92858309dc5c842bf853a2cda15ec29d16690aee14e8b3285730a7459842b784f62c5214ac29516090ad614a8b02852f0a5c57b429f852e2bd213acae7053e09d456c42ad853e2b5213fc9bb04fd04664dd8118811726fc04542ab8b3a269c37542a98b9e17444ec42a78e6e23e446142a58e6e23e43b940918122092a150ccb5196e0a463ad829113910a6664b800119310a4e0b489c484fb0954409806d00cd01e65868079161d09de5c68257171d09c65d48605175509be5e28bc704d3053431089c484cf2edc12e8bb881b7036c5b1400b80162dcc5b1826900160a6c14e8b7304ce2c9c59b8b4900162dd45a98b5c84d32cec5018b3c84cf2d8c58e89f9163d002e150826f053a2ce414d8b2b05322c6c14a8b0b052609a4138827704fa099c0058e3b1c722a6a005c00b1551099e1338ab684fb09f4560427784ee2b3a138c27115bd09a61348aee85270a4c57e426f853a0a6c13d8295052e2d345a78b3d166e2c9c5948b1f162e2c1457b82a504ea09bc56b8ad915a62b1c0ae8ac4854b2b9c2d58ae285432d4c5b0429f853e2b0c1298ac4853f09bc563429d965a0964597429b84f60a6458c427b85360a7413d827504de2ba45758ae315ae2b645698ac702aa2b1214ec29715f10a6e14a8b0685330a6414b829315f50a6614a8b08852f2bc40018af2852b2bfc12a8b00852709a413d8aec84d309c41348adc84e309dc1388acc84ef09f413b8abe84fb09f41498e391c6e2a62149c00b154d09f61338ab484f709a413a8ada84d309c41348aca84e309dc1388abc84ef09dc13d8e371c6a2a5a13dc00b154909de1338ab284eb09a41378ac884d309c41348aba84e309c413a8e351c662a5213ac00b154509c61338ab084df09a455c826f04e238c47178a9084e3002c54f426f84ce2ab2134c26904de38cc7188a9284df002c5504269955e099e4df8aaa801726ec54e40098012291c00542658012291400542638012290c005426180122904005425f801228dc00540078012287c0054005800a27a4003425d800a279c0034259800a27940034003800a278c00340018002278400142578002277c00142558002277400142538002276c0014251938226f44ea424f937e26ec4e9424d937a27044e8424b937626fc4e7420f801626e40044209801626dc0044201801626d400441fd912a002a0fdc76f000d07e63b3800683eb1d9400341f38ec6001a0f3c7210005074638c800a839f1c5400541cd8c2e001a0e1c615000d07063088006837f183400341b58c16001a0d3c609000d06962c980068347163c00341a18b1a001a0cec589000d066e2c380068333161400341958ac2000a0c7c55d000d06362ad800682cb155c00341638a9e001a0b0c54d000d057e289800282bb144400141558a1e000a0a0c0070a1a001209fc0070a16001209ec0070a12001209dc0070a0a001209cc0070a06001209bc0030a02000209ac00309fe0002099c00309fa0002091c00309f6000208fc00309f2000208ec00309ee000208dc4e50011044e2718008821b137c004410b89960022084c4c70011041e2388008820b11bc004410388da0022080c46b001103fe150800481f70a7c00240eb853a0012074c29b0009039e14c800481cb0a5c00240e3852a001206fc293000903561348000818f099c00040c584ca0002061c263000103061308000817f097c00040bd84ba000205cc259001102d612880088163050400240ad827e0012050c13d0009027609d8004813704e40024099826e001204bc13500090256099800481270434000409182160002047c10900010226083800081070414000407b82060002032c09d0009018e04d800480c30264002405f812e001202ec0950009016e049800480b302440024057811e001202ac0650001014e02f800480a30174002404f80b60012026c0590009010e02b8004806b0154002403380a60012018c051000900ae027800480530134002402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x378c2408dd8879f0f3c6f64435886a37842408dd6886b0f3c6f542df85be120c6c342df8772364a16ec2dd0906361216ec3b91b210b6e16d84831b010b6e1dc8d8c85ab0b5416d82a119810b6e2438cce85ab121466e42d385a60b541508cbe85ab121c66642d3890a336a166c2cd05a60a8465e42d3890e332a166c48519b10b2e16582cd054232ea166c48719910b2e2428cd685330a64165848f190d0b2e2448c9485870b7c161848f19090b0e2448c9285730b7415c848f19050ae62448c90856b0b6c15a848f19010ad62448c8e855b0ab416a80a717460b32156c26f17990a7e14f82d305960b0c5d0429f84de2f2a03cc2b908ea01e415a829f055a122a217cddb071a3772048c9cb135210bc21a81530121043e12b8147025a043a27fc0010efe1d54392406b84aa01ac0334471800211c21ecc25707b1097e12f883d113d0e76004839c863708b418d42a5800a0a92171c25705c513f61c18a29070901be0578255010a0c9c0c9806e89f7217c52b886689f3087c5068222813f096404f44f78caa271227ac657138913ce000872489c31f144e4426584ca1382069c0d31385022e2c0808a84d7000413544f18006157a277c7ab138d13b63d489c6862b0c544e444eb8f9e2722274c7c91391139e12b810e878f097c1e344e584ba1862239c25500cd033606689c281af035c4e140cf819e270a068c0d1138500b6129802c82df05bc4e242a3800a0a8a0a1c25d02850986130847282d705ac4e244338866272a216c42d139510c621889ca89c710bc4e5425b84ae1782003c00704b50bbe17789c889bf10d44e544dd8f42271a26dc7a3138d135e3d389c685ef0bdc4e442ed85da272226ac95f1399133e4b189cc899b00244d944cb92b62732264c9651399131e4b089cc898b25744e644c384aa158a24ec00909d10b1648b818b117d0a5e29389c6814f0b140538b8117062de45bb8b53138603d45b18b6716ae0a5c15dcb3b0b422cf2053c2bb16c612744e18b5316ae0a5c59d80a7167912e615782b1049511a64e6898b0d1611a225bc9c5028e04b414944b590ba29fc43144b197ea19945fb44af87aa092a251c00909a613a2250c2530ef214fc28e448b89162b9215dc2bb16d511fe23f8e00893f11fc6ff449d85762db203cc079162111d623a8b2089371e944e34499836e281c0dd44979aa620d46aa449598821b246214493922e1eaa248c2b310bd123e63e871118f512366278c41143a310a237cd0b0fb6343222fc581010e1ab2213c001064611c21c6c45f12522722041c08300f60a4a179c2fd08de09420b8c17113890af62bf8320856f148c3d1429d8afe16ea14dc9c50c06109a13dc2f3139109de129851c8127024c063824a84e30e341c489d684cf342c1898d0c81b72184541885c80171234247826704e20a545d38277057a0adc005827b05360a745c48b7717162cec5a980db16762ddc58680b31385036e58a8b2901b62cf45bc85a7163d036e59b8b25166a2d2c5ae80db16dd0ade15b8b4516a62d6a15ecb53057a2d745b8800b1715123e1378bd0891b2f4c5f042c784de2f3a14ac2c7091a0aec5b88295057a2d7a246cb8705762dac5b18b8516f228145bb42bb852a2d4c5ad429784ea2d0214ac275056e2d1a13ac2bb091a123c14a8297091609d2247c0791625123623a8b228917122c570854515c5122e4e4848b15c6150c570448b938a2b8c0258ae0891332240038c8a890f330c0028cc4890b33441598cd2890735f41d48d7e8903374448d8dd288ff37f40c58dfa88fb38741328e1e857f38940048e26857b0adc5a582bf08ea0a6c59342b7857a11f403c82b688fb11d4592447b866209343bf885c88f3180c38186b488ef27341ac833112b511d658e8581163d05b63018703066501be037806682d327344b18965101e0d6204bc9c502d2025c0b6440787a609cc203447185120abc1354443939a1fec221446f8e6a1eaa236c7db138d104e2b985bd03461aca0d3cdbb082636f20c7c9c50ca6069c0c78250834f271421381a70ca511ae4e2870d0bfa109a234c9cd12b62a144b144578b3a1c1c2dd4447808a0bb20c5c977139906260c4818b0495110e4b988a112c9110625381df036d10fe05480ab049510ee4e483a905ed10de3f487f304a10ace4e58783056627220ccc5bf033216ea215c1dd049d10a66dd88fd1b79109e32789c4884b272c2198a2d0859108e4d388110b4621721d9c66f0cea2762071c9c513920ecc22e837505da05a4071841d812e093a198c8110661106e3bd824c8833203c3bd885e882f1b2c36289d8880728240b744018d9e2762017c02f13850bc617889c887e72fec60741e19882078462143e9949a17121f3c45307a10f9638685790d1e0d721f1c9c502e6282c18b43e191d629e447743db8c460f662f385e087af272c2158a39085d0e7e4e58453073d0f4621589ca879f37941308de68797286410f43c58eee21921e1cd53072235521dfcd2f1a7d0ee66c4825f1b150eb670383ac876f269c3bb88608767272422e82f086cb0d9470843ad86ca383a1d5c8f711ea27621d4c893077e27221d0c3a10b810e9e1108a1504390e8652585c2873f0f24215439d9346261c38589b2872723a454788ec86b7264c1ad437b86ea272a1bcc34f14460d421bbc65f0cad0dd64e2845d062d)) (q (ReplayFast.packedGroup 6 0x132a360c68b0b251afe11684f88d7b262c30186b48d77157445083e08d6f17cc0dd46a191421574462469f829608f411246799b7619e46de469d847e0294111426f80f210bc12a83f304de12c45f2469b885a28ec271469990de217a34bc52d0a3e09da34ac13102e11a2611e82268d0b33fc66f8ce88cdf19bc5fa46838ae61ac2340c45d139519f603b89c2801710bc5e9867d001519fe6ca88a71b2d10be5cd85f317390b8621789ca80f301e414b82e08c2b18544e346138c26270a33ec295014d130e2cb8579098519ee2cd85390add00ee01d802f005919e6486890b04a119de1d283af13ad0c7e2b984130d5a14ec18f46718a0a13ea2c6c6370b1a093a336c3a911120e1a333cb7901ea2dda0fac1f511dd1996023888d1391198e4e3873709de07ec45e465f8e5e22fa32ec5970b3609320aec50510c905560ae81550b7505862e081610b75196e0178039005919663ac88f28caf052c12183a683f3126c0fc84da85170a2c1354347868e271203ec755049901a603e806883eb07d447345cb8b9617244ec45ef938e0bf42f782508cab271c17e82510e6e13ba329c8a109a9023604684ee8ca30c24127464f8872275a2f8c23d0be1060e5fa818317ed193630286b48c9331043668c428c8f12c45f282ca84eb2d4c13a4643852e033a320cce919fd18fe5fa866b17ed18f62bc824c8c7736ec4868dbc806b034c01a80ce8c6f01cc1c783788737354c1cd8d54838727142fc88ef038613d231ac6d104a1183e4e2829b0c06183a318cbf50cce2fda316cc350c47306461046218486088212fc1a30d8e0d0412f89d88c3331043688c42836b1acc0da86ac88cb11944e246178322064c12544e98a6a13a230acca50e7a329a309cd71076235ca308c98d0afe0af40da86b28c1f058c27a408d949213b2045c08d011503e65bc8b7701f203f4127460d84b60932305cd3b0c13352c6ae406980d211ca303cd5d1ad117c60a5821c89d7272417e82510e9a13aa2f7c73709ad0b9e48b82e68bd736cc6e045e9829627122f2c483086a0d9424f82ad075a0b3a2f0c24513ad177e30d861f049917766108c348ab7156c4e545db893629cc26b45d9939611542e745d7912215fc2a085ba838322fc0e088c68a43148413b45d5839a06fc35a45d18e76059626d816509dd171e2e389ca8b9f272c0a583d08b8f052c22e83d08b7b180c2bf89930d5916d63c8878d118d16ce1c6845d09c1169e126858704ed168e35a86b30bee15cc17e45938982132a2c8c5fb0d69163e2c080850b75163613c838b06a503762c080dd0b75162e1c6845309c1153e17e86cb0a9d16264e289270535161e314862704991616395874709e5160e11e8228831f138427481f3031d15d63128623049915c62b986c70d5d15be29182768adb04bc273456b8336068c2e045698c460f622b2c25105fa1d3c275456390da21cc1d5456191462294126455f8e5e13ca179c2f3138d06260bb817d0631043e1258189021d157647c88fb04a1100e4e28403062d156e2168a0f09bd12be1e984ae8ab30a34135455784e609aa2aac0770695154e4e182970a0a01dc0674551915222ac126454f86821b1417e450791521d4c279450590ea271a281c1ef036103464e180d713ea0342280c9c301f201cc06942db9b3235d416d448f9aae3592245cd331a9112266998d44890f3444693448599ca33ea240cce51a0111fe244848488fb311c62d4475988e31821edcc1d18610f0660e8c3684df09bc60742d997ae2fba0cfc19f17d10b2e5eb8be8856b0a842478d1285430a842438cfc85430a8415a82cb05b232b2150c2a119cd0ad61e082b50a0e31ca1e0c2d10a0a3172168c2c90a063122164c2c90a0230ca164c2c90916307a164c26f09023042137c25505a22ff212ac19f05922faa0cfc2c104de2f62033c255015201b40cf8066853f095c455869107b50a061e08280811b0f04046427584ea2d9c14f847d16fd0b0613a82c108ea2da21e7c3cf08fd120e241847e8a9b36dc6e2454b9b72370a2a4cdb71b85151e6cf8dac8a7b367c6d5452b9ada0b7a294cd4f1ac1149e6a88d5e8a3b353c6af451b9a5e350228ccd071a39145e6848d1c8a2b342468f451385aa33c214ccc670531144663482988a1f30fc629450d987a314a285cc3f18a90b5e60b8c288017002c603427585ae09d45a142d7967e2d6215fce15057d0b3e70982be858f385470c42ad9c263862053c0a717e1002e053800b17e50a561568bda814f142c16382d7059e029c14a8ba48a170ab45ef4509855a2f7215fce17057d0d96704836488ff37dc23f449f9be6127a1e7cdcf079d120e6e683ce886b372c21a42df9af60b7a16ecd7905b90ee66bb83b90906360a1dcc3b91b1d123e67c84878542338a16accb305a90b4e65882d2859b32bc166448599560b2a150c2d9090a121c65482a11971121e2438cc6890b121466a429998f20a62161cc7705850ae663a82b8891331c415a42d98a0e0b642448c6f091e31fa244c4891919141e62c8505988a140e61785019836122e606848197f20b465f382c984de2f52160cb7d053d09be23e826f05a20b245cf8b7b058109be1378bc888fb2d9423acb3f16a901e6569807885c32b4403c42bf85c20afc23e8e22857f0afc71542e185c211d423e8e2088eb0afc71443cf879e) (q (ReplayFast.packedGroup 6 0x176a3e6c4ad03651f2e0c581b289ef271429b84f68be31a7c4ff85f08ec727143c087628ce72fd43398bf68baf1c342eb47c99232271a3e3c8e7151623a23e1c8890f851f1638686030d71099e6858d0d04ce19423e1c65d049a1df443247c18e220c823dfc00504a11ef622984108c37047c099861b0bce17f43d547bb91560f6238bc9a70e2d077e0ef81d913ad1ee64e482f713de09ea3dacd0b086e3432230c9c908c2012417647b38c02096a30ac329099508d6636823518d5029e30a80a70f5e2fb2053c0a718051ebe5fa8bf717ca284c5f147ad9a460ca469047ab8aa218323d4c8bd151622fa3d3c18b12e60d3a2e9c5cd0ba60942232c46507a10c263ed830913911e960c584ce832b131c0ca85508aa7135c2a984ee8f471c4438283a682c315fc0b047a1939a2284370479f90de141439380e9069514863be85208b33230453a88c48b2b16542cc824c8f3b093c215807500af016c02f8057013d0f2e1e582208f371684198885c8f2727142a087928b07061c2c147998e2208f435947979ab2356c24b8d4309111e56116843f043d0d9e41c83668f272714386829a837306e44fb81ba82f305e40c083188f23201c444885c8f1f31040f58c4286a70d444fb83528a1f0ea4444831909f9142e287850b1882310c61c8a1d18591e2e19484b48dc327342628a6f09911a2634484d913951a264d3821e8a8f052c344453d9a1634343f889c684bf1b3c12f45098a12151a16fc2df0a8d0b3616f853c85730ae41664615814e30122a3c6e10a8d0b563708da885a70b4c30a82d519e51d4e1698cee8acb0b4c67642dd9ad60b72232c38d1395118e23189c9125a119211ac23513850dd62b289c881c70dd4071474b8e961d4a3c4c9cd032e1bc234cc4b9049612bc34c47698156270a2aac4ad0aa919ee30f867a8ca7194c4e646d78dae2732283c80d0a0d155e4e68973114225721e6c3cd051a155a249c493138d1c261578768882b203c38440af8a4602ba0d3cdbb1b7a069c20a447187a60c8c1398470828f0f7c0a3416b82d6271226fc4df1395176e2ed89c68947116c12284a28cdf19bc5fb42d9885e0b623c3c4d913951cc639888288f0b2634263478387ba0f7c125477392e627323b8c55109a91dbe39d89c68edb27343fb89890ca51dae4c483028ed30f7414547679ad20b720a4c1490ecb011c01647638a7e063a3b0c1f504a113de33084f68ebf08b40db475d8a1214f22a1c30d08da275a025c04b0a86271202bc05700b206da13fc72304fd1b8e6ac83b98dc6359c1dc475b920a36f20c2cbf507662fda030cbf5030a2fda02fc05f00ca06da02dc05b00c206da375c7050dd51d5e01080190856020404f46079a96181c16e446d9a1611b468647538ac21cac279430d9a1a342c1868751939211bc4e3448f9a1628bc6864311861a0c444eb446d88da0c444e442db891e0b6a1b4c3691a85106e3be841a8e6727140a587328e9b22342dd452d8a5a174c37440fb81f6093a0dec4ad00ee06f2160c9c316a60b023a3c6b114a21ad2215c1db085515f64e180a506010c862be868f06411b4e4028809049912566208c43092a1b4c4ec47459386029407080d08e8716743a0464f887a193a246cc51091a30b461a421d844a27fc10e4741900e222425a473f830e110239ec9c904f62894178469985120c8c2ab46498ff61a622acc3dd0ab11286324861904a1105620a89d6815f187c2504085815e021239cc04d00a20332042c08508e51cd63708da68e671174149472980ee1c9a2b6c2790e41051e0a3856c8e4f1414437834e8e4b17cc45e4383870628941c047238e7a271a390c35313ea0d3238fc50510bd1c76148828f0e3723c453088ea86eb27244e2804108ba0bc402983748e33230452d88c68e2f1a2c4c589668e2b05b44e24713822a06ca385c75709e51c2645486fa8e0327140b789ed02e11bee3bd855e8df308d40d94029808600a40b7465f849a154432f46f78a0a21bc1a546f5849a0bfc3ab877b09e503c638886b4800f03c400346f38b4a0cc2378c98b09951bbe48c84e28ddb27344c581688dd316fc52885c2813b06cc04e81b68dcb15042df412581e203cc4eb4111822204942734545922e271a025c04b0a8a2722364c06100b606c21afc9cd13160d7a160c2750582199c5b1433f8b32189418ec53b0add01f64e489c5124e0c7403e833e8cff1cbc16245e58bca0d22309c0770d9212b42f2ca31069514ae446859d10b9144e12e825085c30b842f245098c2614aa16dc67f0c260b6a1dcc613077110be217850888ff185423f42cd8c2a0b32169c61505a50a8630a8512852b10bc14a40a7885e029a03cc42f0c2a01e415042c9885e01e416442b580f210bc30a82b51a4d067e03c842f033d0b4603c842f05a2316a12ac42f00f20952160c42f00f20b0213ac42f00f209d216bc00b05ad120e1708482879f0b841e7443585c210d22a3c67f0a8d14f633f853c85bb184c16e42df8c2635bc16f46e38cfe366a370c67f1b390c6e11f831a828b05140a4824a8dbf05440a9824a89bf10c450884de8dbb0ea4446888913920a3c1be46db9002200c12646d79316194e4b986528dab03a4127416b82d6283c0b9414f939611740a783d089c327242a0892709c11b2e62081ef18851b2603b84ad06911b0e4e6868b131a) (ReplayFast.packedGroup 6 0xc0a03ec7bd09ce23f408083f50be601f4461818b00ee1c8c3af85e5021614140868671074a2184222832913ae077c36e844903ca022a06ec5230fb609da066cc4d18320f6a05dc0770f9501f63de84e711fa17cc2cc404f8e86272a015c02b0e86272a015c9c90176273444680dd1022271c072811f00fa039412b843f0b3e086410d820d139202ec4e686910056013c06e87fb111a271c1db83b10652272c0ff85d908aa02f403b80cd06a21c140ca804b0a82025c1f18043063106564558257087e02f419487fb07620d2c0c5811f1392029444687770e9a065446a85b5062906564e68195099d01f64e287070c4e150403e40e5939202ec4e680dd138e1ddc408880f067e093206ec9c9111a167c25a89c68177269c4e6404f809e269c4e6404f81522724446859f0176039402789c704ae12d4437843f065209cc2aa40bb815202ec2828215043607fc10c859f138e037407f40e58b3e086410d89c701ba095c02789a7139903764e680b7139222341db40b7939612e41cf406388ea08d2027c9c9111a1f744e3833f0f362732015c21b00c627144e587430bb20acc4e689a70b3e086422a89c70c9210cc01580b70166013c1fc83fd0691013e10d8063138a272c3a185d9056627344d3859f04320834027802b016e02cc10a81ff01ca062c3d380dd151a016c04e8329018a093c29586c1087e0a1c075828d139103964e688a10436018c4e289cb0e8617644e6821908aa10cc3e4802b016e02cc10a80e5139a269c370428d825e1ef2072c0e50e4602f445f843f0be6051a0c7c9a7102a1f42031c063139504ae1d4888906fd03fe08a87cc81cb0ca43fd835081bb062c1aa83490652208c42f406380c6269c4e64063939a271c34587e900c6203c30d833080c7167c345802b01ba2724031828f016e02cc25a80e50cda262c07ec4c7151a1852072c4c106e21e9c26340638d16272414780630e8600ac05b80b3043608642cf80e50752222427e837f065213042c98a8d098d039634589c9051e0394211885d0f22036c194834f0702062c3e885510fd2271a072c2b307a103760318743014a1c1c01580b70166086c10c859f111a150406e80ff023e04cc09b8257139a10fc1b0828d0bae03f407240ff814a1c1c446859f0a8216ec2bc89cd101222344d3879b0fd2271a07ec2b307a103964d3888d0a56036c194834f070213042a887a480c702943838453139222342cf85410b76063c37386290c4e15e4404824d0b16079c295402b8056269c4e6402b88ae2074031820d0432272c3a1812b01ca04ac4e5874308ae207403180a50152086c10c859f0e0e18740c783d10566271c3f48325051e12e43de8257016203fc33d802b01fa1b9417787e113990c9603189c9111a1b9407e80ff08220a4427040e5938a013c22a80ff02e210444e380ad01c9063e231845508a6272444685410b7606643b1818f0efe11aa095c9cb0c0a04ac22a8453138a2724383861d064904ae22b8099041a08644e380e50436272c3a18219138e0f441598457013219ec03180a5015208342cf812b01fe00ac07e804f0e0e1fa437289c905de12e41d482570f362732095c21b13961d0c10c89c707a20acc22b80990cf6181440e80a91042095c09789c50fd22734095879a9043273425c829f0256272419f879a864b150419240e580c60394146828f049e10fc4e689c9009e095c2d080af0662223425a46e5911a1b9207fc0ff0162093a027c02b009e0f8a33dc06300a203ea31ec3bb0939115e052859f139618f4231845308aa27244e2888d0a821c1c30e84570332063c3b1877f08d518f64e58743043207fc10d82150166208435b83d10566271c4e6863d031619ec10c81ff041a085405988210e861adc412812f02220c6401588268cf7271433d8825139a095c19887a08c7b07fc10a80b3036d11ae235863c904f013c0ba48258d160acc054843f097200044e4888d067e108c3cd85750c021eaa410c9a71399207e2bc8808903b207410a84c1102a27344d380b30ebe22843d2481d843207fc1068215098220544e689a7071612fc3828063016620741278813013a1ad447087a4903b2734260802b009e0f8c40e89cd11562a3426383310fd2271a40ec593101e186c23b87e9138d206e05681ba8e870f7c1ee843e8257269c3a183a9111a0ae42c089cb1392114c3de82ef025600ac18c48198c92272c15983e6902b1a2c4e6448f99ea123c67b448d9c0626547024189987612320bcc18902f209c2409c1ef03d6093a406cc09032e302a405c7351b6520263bf87810499200e18c834c88fb23e4463408788fa11fa033c087064e019a3ffc48905b51ff647c87188ff30e144fd83868fef1f2427147f3849a1b4c27947ef8eee0acc2e389c885830aec16047eb8aca340a3f4c77d0cf51f9e2bf882e8fcb052c2c145bd8e1a16f2289c397107e144a3f1c2351896317a3f0c3a90f351b16191824a89cb1b14272437d815a093a15cc37d14620dfa11ac235057111fe11a847e858708d41614511846a144214cc235053101e611a8078856b08d415a47df83161322289c513049d1f763bb89c6831f2724446818e8e2b04c4208412b825204ac38a47db809614e414947d18982133a3e7c33104ae1a6224bc4971a85188e246862281e308841e580f08bb7271c17e82f30a4a)))) (q (q (ReplayFast.packedGroup 6 0x21a40d880ad013205aa438c123023a047c3e1470b8e5e1c2a435c6cb02f50bc603b89c285070ac44e4403f8f720bc401f8045049e0a0c1254869812a026c0b54865806a0c62412c72304e6209445f48578ff609e441f441d80a6107242ac30503bd13fe17f824d066213fa429c2b308611bd640386f48cdb03a406f866c90432464218467b871a114c22e88e70bfe2712306c5ff0c19176e4e387770bb5188e0f981fb11d503b66108c3b0c450196493867a80bb019402e834c813f093432e856e80ff0e3c03f80ed013d178e08f85e2894b1294410484d8aba144c29a85be9097229c26a48498d8e153a423ccdf0f590bbe4e482ef145a0bd2130c30f04c1060e3aa855e82f72fd45fb84b1138a060c0bd46f1939a1a2c3784701812a026c38048438d16132a420c32909f520fe194838b0e4120f618c8720907719340b74839832e1afa34ec22d030e1a7241bc78f08fd1fc64e389170edd0ece44183b28ca31fb43f843138626194241ac86f1067106c27d483185fe1eca281c11703d606c2051c0a3005901c60388502904b245c4e34469904a11a2262c36109891a1e3fd86868a3b0b4428e482d8d9e0942415c5e7114a22fa093c127049d20a6215830b03bd209e31f867304a120964d389cc8bc308e42f045d18fea222440c40cb8ba2271a064c0cb0191015e2158057049d032606481b08ec327344b987609047245c2f388ab06791e164e6868b0f0905ee0bd824e856f271c3be82b68463275c0ef8231036d028605081b0904307a40d8481f911a202406d481d8f9210c2046c08d138d07a60f681e9049d075e21581d6878f03cc1e344359b8e10d23f8c7f113b11d6e3ad8dba864b17b447d88c2856b0ad419241cd81be039c13d405780e2015a0dfc1bf039a1aba289c8f511ee144a305c04b009216ea170c2e10aca182a40cc86f0836219221dc0df01ce10ea323c2d90a5e191c072417d81be039c17c417782ee05f41274469939a2284234481598960b0a406c6cd0f7e204a36ec5650db9182e681860a8f57078c0a145e38bea178c3d547e18afe1aca1c6c38d13951f7668c80dc8fa311bc670476f8ede136a307c8a10c1d07d635681f50d691eb64e48cf508de0f62307c98b138a180c1ae86bd0c1e07d60cd81f48eff099c12c87b48ef31c441d341f591de07d42ea82508ec7185c3ca474d8a821d323b0c5510dc10afe250800306fd06560ca82be8e97272417e83750a6a0c5216ecd5905b91d0e48788f5118d1c5e2fd82fc8c531d4c681460b9a32182a313c6270f690a6e4e287030c5214e414d460d8b0e18322b0c5610df60932343c9730d0d0b3e21b84dc83871684446886482db2714383816d0c06183c4c5857303850ab615682ce8cf7180c33d46e7903e1d322e9cb790ba62dda372c27505951b7668186c19a32042a343c8a10e2d19ee4c987590f8d033660c8c2107820332164cd4d1ab90ad667b848480fb3064164808700fa0ad230dcdbb11fa36f2288c1370d1a186a16bc123026a1d2a169c51105a50a6614c82d28543144415042c785320a820cac195058d0ab60ca82ac81bb037416b463181ba34f2085c0dd1a75029e053810a8587319416140e59802039207ec0fd13990cfe3bc833e8bd71a1c45286010ad10f3619183cc823317cc08c457b8a6616fa23fcb7916ee17ac07c42b5856a11fa031cc4b00c50b866d78da108520b82146c28d07810e862bd83a08c1703743058766821b345c086451b96f22ddc28d80f889e314dc278462784ba099a2f5c0050ba516d616a8db2873333fc29040cd819a078462543959aa635541ca839913ad165612e824e8b27318c161458b9b7623f46de452f97fe0392295c6310941020604081d68a433454086451b84ba174a289c2a90ab91386165828c898301640328382893f21bc27d431b814a0c6a246c28d1845121e14683da88d7342c686853d0fda27621cdcd531aaa0e6c235447599d633fa235c8430a25118e68a810d1a6d115e1bf8005094103366118c2d186a03321fccd470dc508d662f82348387070c3b042e18a921cd42f582e087eb36ec47e8dbc87e7165412683e98a7609da1f3c52f0a410f8e03c8cde87b3121419243bf912215fc2e0425b8d1a17f412d43b785a20eda115c239045608921dbc51d0eb90eb60c3869e872f0e6c1278d53072e35521cfc13b027a0dc21bfcc411026310a1b8c55d11e20f843a785fb04a10d962fd83e086ab096412843498c020f6201bc02f006d063e24f818e85772224432426f901a0aec13742e1891a0b82192c7ad090d0b5e3d6851a85a31eb41df42c985762034164419f8576067a15ac2bb101a0b4212ac2bb04a909d615d8274851b20341f94287901a0b5a005c80d0016305c6154195891a0d920c7c48d075904363d68d2a8217203460a40e5901a304a06ec7ad1a59022e1f485c0806f00dc0164079901a1eb415d8079090e123c15a407d83c230b2027c18b00ee1792015c219043600ac027807d05660f9c4e5407d80fa269c4e6407d809e00ac0548215041a086c0ff82190b3e272c22983d1138e12e412b89cd00fa20540458a8d0176164c03d8811101e0cc42ba80dc811722840c7407d8b3e086410d802b009e272c22989c7042a02a405289cd10320f4425c8425041a07fc31e89c70f920a3c450807d114201ec345898b0176) (q (ReplayFast.packedGroup 6 0x86c10c821503fe21a408787230e32230c2f980bb1385043e1e989cd1142086c10c839d10d2100c408832901b6269c04189cb138a0a442cf826b138602ac054843f021e095c2f98809118a218428282e0880727344d3859f096a271a06dc39d139a269c45080830eaa167c4b980db0ff61e0426243b7918a2344267439d8b3e27344e38083134e12d40f388110aea0e7402585eb013d0e764e689c9138a272c234859f041a086404189a7096a079c4e1807701522044194868104361ccc04b84b70c0a226c45e843f053e100c05f88cb063214141a843938f6e1b9a149c04102e902ce5bb85d3016605b2066cda11846062415080cd0a320eda041c0830b3e271c4e689a7082a12d408ec7e906c20b8c1984083939a167c1c982930106095c4d389c7096a1ddc2b7833081070e4c4e18083134e229c2cf843f01aa02fc1ce811f023a1e0440f88610a0a0b844c5840d8d16133a1cec3931386020c21f80bf01aa229c2cf89a700020d842ab89c706ae141417089a70dd90b860c5807706950a4e4e58393138a0864106859f00960a4c1c9853b134e167c30289c7096a0a7c19842938e660a4c4e3877705c10e4e1c9821b041a27244e589c508ba18f44d38083114e086410a81ff13161a2c34389c3099e18540c580bb00ee022421f80bf0bca1c8440183af02f222021c9c9c313960e744e48083134e265422188a7132a01dc4e2845d04320854106868b0e0a1e940e7875f0006010443f81cb0aee0e4a201c9c51392117400c801d0082100c20e873c87270e4c0cd855c873b020c4d389950886229c2068219042a08344e180770d161bc438287a5039e2044407875f0006072c18f855d07260e7443f440d814a270a1cec8a7071a10244784393914e181420688ea841308242e48512839f229c03b821503fe1e9430a8803036602fc044843e82ab0eec4eb4083810627140aa89c9124e073c2d942ab8be61c9454688c2839f00ac4e14155939a271c4e5821b04321be41e884530106271c4e689a70432086c4e586f907a21194450859f02aa1df425a8331131619ea0aac9c702aa269c2cf886082db228439b82a708fa17cc3e54155882a269c45089c50b3e21b44398a7f1386029425a84230b0e1c1c1ce816d02aa0eac2bd81990a720d8419882ab0bfe073c27a41558e0e0e4c2ff86ab049a05542d346f9810627142cf82b3055e108c20a89c3087e095c2d385230499119604189c5043608642cf846505660abc2118415138610fc12b85a70a4609322d9c9c50c061f1c4c589cc8107020c4e3457b8aba144c2bd4083939616cc10d85c7055e11743f780830d162732041c9cd05e20854106859f134e105421188a10aea270c21f82570f36027c3f4804b0106262c43a86f904c916ce4e4821b139a269c4e387ef067e17ac3cd42e1934e108c4e485eb0b6503366f780cd05c11b9e38286e68b6711ec404853b0b65236e21184fe8da7093420d86d28d87012c302864b0e6519264e689a70d8627321eac9c919ee099c28c4027818e009c12543d38c92272c1e983d5087e270a324c9c71386238446f89c90b3e22341ab8505015219244e688e111be272446d80270566184c139824b04ae0cfc3cd464991c2236c159859f0c922732470c9a71399237e4e188db13960abc10a81ff087e01dc07f412782f2049a46ec09b012a1baa46dc2190436271c21689cb08d208542cf81ff095a0bc40d980ff07f6270c05580a9139a269c30986990a0a27241abc77706ad1646366859086e72714383837309e923560f488d503d2078c43248d590ca079412748d394ea126a466c1990b7e0634128463394ce18ca2abc7fb0aad232e32e841b10c1066e35a819b0d59231e29187f09183047420d856e917f0acc2b789c6873b24941ce48bd939612e42e348b5939612e41e846eb938a05c44f8817286ab18fc1aa817a84cb1a2c375422f845e09921c0c38b070122c6388870304411b4e369807e85c30b0c1704803813a200a457c5f505f913b624d8a7509d92196227845b13ad14c6432834e8a3f262c267446193920ef4147846089d327243ec84e884ef147c29882768d431a8412848ad8e2215fc2dd48a3832e132a417c22d0c2e089a2c4c711048616222bbc6050c061cca1b3c57706ce20ba44fc3b9113b0f0c6ac44c9817613222b7c6250add226e25c806713850c6e34e8a110635053e4e582b1029d0f7e4e583df07a11a564e284550d29138619889cc834b0b04270419d834a06743574899827e04f42e945a7849a14e42d3460d823e1832424c0a717a60a52222c9c71232111201fc03f1391049e09389c4813f106c04f4831823e20c241fc7fb107d1c2e10088488307228c0c1407f91461c2a039c07300fd2036368880c912f007400c817a912b008c00f817a91270a5c067403385ee00cc176488b939a262c23b484390862732262c4c513990df60b8887f06f90bd64e482f513e20bda443c72306dd18362ff860d116a23ba350c5ed0d4122060208316880727140a5845d047a049e20181710082049a43fc17100620a4a43ec88d01b501d603a838f069d021603680848f0b1adc25682c48d87201c3c28a8d0d8521ee2a889cc90f30ca43fd835290ef092c0a2804702e90b8e2f382e290eb062c26748698f9210b2270cbe3138a2f4c25884e0824b112c228812482d7) (ReplayFast.packedGroup 6 0x11f423940b1864e1b12050c0b10141188605286208447089c50882228cfb115438a45078e5e141a33dcdbb121236f2334c7b5138d099e13387508c9312c4323c6e5090d18e61aa84868c671b04085848f19fd14be0a9803a8583164c3f540e5858214bc07287af059517362e685c0824f049c4e24631851a1f8c11a860d83c2167a04bc9c50092090c04b438f97a609d2093c38f0716049a2ffcbd307b511864e484b908c1178e46389c68ba71c8c15b45c9914227322e3c28f077a111a2d9c5b3061e10aa2dbc593042916ce42a8828888f272425c84470495169e1658486862f1cec43784ee825305e40b88317025200f418c459f985a121a272c8fb0cd2139213ac2750a5e03943d786e48b1313dc047404f850e013a085cd1b021515ee68d863081bb346c06e44238ea6108a2bcc7531a0915962b284228aef159468242c3989a0b0a11acc4d046915be4248c248017212400540a7814e30922b4c0a7184d0f06053800a84df09bc1e043db84de0f6a16cc26f18450b0616082d8885f0b04217427584ea0b6208ec80f02390c7e18f824c8aaf1a342f140cd900e03321cfc39f138d0b864b982e08aab090c456454f823e2302042c3270109151634688308a3f229c45145179392223404145158ef6201403f404f8a16013a289ca8906ad013e027829889ef09d421744f5909230640058c250a1513662f987a8898b211c4e344b793860ec4069449d938a249c27b449b8a4a126a20ec41d1391124e1c5856c892306c40f586b4890b271c26b849b0e461bda22dc45b093911f62458796880721cc4cd88608757100c4e243618a7e16244e180a506c1082610483aa88f709d45e98646837b045c21581bc88e734c4245889c8883029432b41838eee203c0c1440b80ee1f3217bc9c9060e0bda204c9a713520eb44e5410d8a420434247848487a7021c1e2c8970ce6115a1c3c70d0bfa0af21c2c5970af21d3206dc88901b50dd64c987e686e7271c48b85ee866718cc31c42ed93920bf418a89270a6e0dd214dc88d078909ae4b9874284cb0bfc4e6421b80ee110210cc2ad09b20652106c409041908562118cdf0ac9083620582ec83ff0c1c42a41cf86620d7a035c61700d506964c687e0819b0ca41c783848167272414482af05d9023e4e28be309620e72027c0ed0b2500ae225845113ad009e4e6859f04360f4c10c86491a8600ac0138b53138602945b18083111a33dc6b186871a6201dc1e189a711420b0421780a7001608540ff8dc7084a1f24047818b013a30645e98c250c8e142c027821503fe270c04780bb0be6269c45080270432086c408880f034a250449a857507a2171c3d9838d053611da027c1cf0922271c66f80b30e761c8c282804f138502ce19280b30efe09bc06641cf811e25b44b480831106223c013821904360f442e3838d138a180c30e8372811f086c10c89a7114207fc106808e834b270c40788110aea272c0548083041a28b425c89c704ae047404f89c5009616dc36185b1096e0cca063c1a507b5009e4e6802b131607fc10c821b041a0dc4013838d114e269c04786f11022203c4e5845d138a183414d8476804f009c05489c2804f269c453821903fe083410d8027011f0dc428f4027804e030c13589c2804f07fc10c821b041a0dc40138995114e269c2218303011e270c4ca8083075209ac0e780c70065023e4468082804f229c2cf89a7004e09943788811101e15d2013c64901060ea42398387111a269c453847b08fa0864106859f004e095c04783310fb622fa23ec03306321b6410a81ff1316133c0c5867d013911ee45386f088e7269c45383290de100ae01589c288cb031405e86f68847145428b848f1a051076024845d05d9106613683b68807249c3c944019396117445a42cb85820b2a1f9c7d70faa1c2c200854e876f008c00e883c873f234c249439d97da14ba1c0c0df07010e661388720872701dc0db87de80db01b42394371832e1a2c1124361845a088a18fc7490e561fca14fcc39189d0a76282855483cf272467a846f0731036e386829c810727342cf808301b6079c4e3427792e6013a0f3c9a7096a079c08e410f914e10b206dc9c30106043c4e4875514f21d3c4e680db0d16262c450859f014a00ac13b81330726108a13bc70513920e7c18f83710a6a233418a85eb1011043e08789cd0d16262c45089c50436086410a820d0b3e07fc4e5845d134e270c054827707a222d415989c704ae1e6c14f807b0fb6230214fc9a70d16262c45080bb099d09de05f826b099d03f619480fc821f270c4e6859f134e1a1c2f5810f009e262c34589a71142133a087c505138e218c20c88111195036e1e989cd1142020c2cf839d134e036c08782b310ba2184194850504ee270c17083610d22179c2b488d7053d0d864d382b30f360cfc4e3429f8b32271a13bc10f017a1c8c4e682b301060e743aa84230aea270c21f825707e6236c29189c6821f0e744e689a71142020c3aa874f0b3e043c46b88d111f60a7c4e180a506c2269c2ba847b101209dc29d82510e0a06621b0c6931022132a1aac67306a9043e1e989cd1142043c1b08723017e1c6413589c286c32734201832901b60e741e989a71142020c3aa859f138615144e38357067e14141b0833105c2179c1db426b842a07fc21f80890175043e4e683d31142))) (q (ReplayFast.packedGroup 6 0x272a06dc0db070e19721e3c48105b21ffc1e3486388a622d23e0c56505b91ee6229828f0f710e6e06e8d431102218c3a4839a878f1f044314305860a0f1a1bbc9c50dfa0dda440cd430a42142c43188050ecd0fe66a183c307f121f65f189c517a612c4165848690cf1d9c431c9cb0eba0f3a42fc5a110f90aee2d082ba90ab067c2ff484d8d0e0b02138c0770732129c13848498fc60b72385c9170a221fa432f464796c62f4c37286470bfd0b766a189cb0a3a123416e449f89020432175c7fb093d0ba617582e90ff117fe5b184870e1617fa3eeccf51392002c2b78d630786350c4e589c719be11bc21782c70a320e7428e80ed0eba164c1e786dd0fb9211e24687e301ca177241ec65d053513ae3ff875d08c61f041e7421999ea13ac23a86350ffe0862405c429079d08663ae821887971b7c1e543cf901614a41e747b38786350c29088050ece0b7c23187b2906310a437147d18aae16d236bc9cd0db61b5a373c4630c7304ec09f837f0c711b8e28685b485bb1d7437342198a920862168c2d11a8e18243ae86e305ba16ce28685b28dcf1524402821988b61d9c37382188f67351c37188310f0e15322dac2d5079f10d41e787b28b6710a42d9454d8b6a153422d87d1032916ce16a85b2906316d42a6845b055a1f460c7842908691b9e146818e8b67116c21a85b2878b1f8c1e281e08b3f22844e6428d901610d2005c56f0015078614681e10b3e08d21bfc13b0e920dfa2b4c7d10c81125e67a89c908ea20c20c4c42f0c3e15a45e98188868b0d1469842d989021b9a06ec2d9092e0372418c5210fa204323ffc3c305b11f764028766840304e409f82008af7273408f87fe879f37041e744359b8210d22bccceb0af1116e6e3845a8a171f7428540dd81ba142a168c2d10a15149e3ee852685b30374293418985b20622086c10d0af51d6e0868d38863b1d6c4e241bd804606f209bc77d063904ce0998136905b164c027854a84df2f4c137482987ba1762094c12913891dae4e688a10ed520166a183c30c11183e1c6845d0c1d1c966a187248de3273440284ca8a7b1bc44e64417939a228444542019a16343429e8201082e20b44ec4805951a131a0e7c1cf13991f0631a87668917122c44f463587860b22318c7370555020e04187e48c3b1b3431a436591f60d921f1c6cb10090f4e5e98cdf138e0f8c1ec88950c7e1dfa130cc1917a630b41ed83d300f906062ef87c10c39045608a819109cd04c60c08260810312fc0c3823d02620774040425598322f4c0728c2104de0954318481f808e185a318c7e30d96306431887e3100b186439547f3939611740a587f29003065c2de439b87361d9a02dc05b049d1ffe099868d06bd1fce25c83d68fcf27143868603068e14cc0fa47e180de1a6230ec61d04d20e9a3bcc537010d0e1e34683868c1b1b04239813b0e920dfc3f1453797c614dc4e245a7902a1834161453797a612c42d344eb89d634da24ec9c50a6e180c24e87df04d21de23efc9c5124e1f2e30183468de3228437845579b4a155a3e3c4290a511efe4e28603124e150438683468f6f10bc04744e99392224427447b584f2184a3d9c18f04311d36386874c8c7b0d8c6a1416191120582233c4670c791e9647b88f50b8221323adc17911020c6231ec2450c7909c6138867706a10cb6052832c8e6b19741ab46ff887e14ba154c2a904a11b1e5e980e48b8315cc2e0467b8dfe1c3c4ec46798eb619ec33c89d90dfe022a18ec59b06391556448859b0a7615521cdc39b0c111a6e14b84da8c3f2f4c13a45b3831e0ab2286cda30a19152e67a89c90a321f442b241e7938e337c0f342d585aa152a2abc2d51b6914a639a854a8a1b1cd46da450b9a9614a2143c2870a190f061e0850a8017002c2854483850e142a22dcdef09050f3e6f783ce831f37bc0c741fd90ba07f442f4361934e2732124c61f06c106f600d81bc841f092422d41ff83fe16ca100c20f04021fb43638417086d04de09b855689531344254452f856214ba272c5ed09c9169634d89ca84df0b64137454f8b4a153a2a2c1330a890b6607282d880d301a4125475585a2149a275c9c719be1d52274c4e909d51e6e45383d083cf33a40f38d368863246c21847978f9210ca3c9c525090912a621e84a9045f0ebc11747758fde271a3a7c4a713ad0a963a787d305491dbe28283568cf31d6c33d82a90cf11b7666f89c7139233d423786dc8bb7271c43785da8c7318e4043475599d2079a22dc4bd08b513962fd84e48e5718fc339872a8ea7146c12a473199ea272431487308ea3310c3668c408277008c0108266827304e409d8668827f04fc0a086688e93006400d82668e631b043e8848c862f0c5c4e3472b8f7e05ea392cd3107861ffa38ac50510c119e66dd8dbd0eb619e448485ca8b0b1614128470b912a11fa2e0c5cb0b81191e5e9863f0c8d1be64d3833110bd192e02586050c9605ba373c10d1a6d1486290857a881f103c6d746338c5211ca1d1cd5307463552246cce90c650a36246828c8db311ac1ec46338af218ca362c02718ad1aae28288668a0f1dd42834685900225cc398462d985a18b2239c685021507860f087e2877311cc1dc469181ae12dc14b876e8b8f272422985c68d0f3064076457799d215da340c8b9117613ba240cceb090111f60cd86ba88e7) (q (ReplayFast.packedGroup 6 0x11740238149103a1cf414b82ce80d310fc0588068855312b444b88950632273417a84170652215c15489cb0792114c116807701fe11c421f84ad112e225418c85fa85531ca40bd89c904b21ddc339863f0551105e4e6898b095a01dc11686f1032e1a3434787cd0836101433885e485eb0bd44e688a1131608b403b80ff095a225c44a831917ee0ca440788570e521c840bd872304e6101421f840b00d2065c1298417122e0d541a486010c56188c26e42f5939a22844c5822d0de21e843c4857b0d1e02ec20d840505e917ee19488570e4205ec1fe80690562137a2ecc9cd13161bc4346868f10650cd669889cb1ac627344e487ad066a122c39287d08a27144c14d43d384aa120460c84f7014e0e3c07685930af2043402784230ffe34c416c86350ece0b7c2d9848b07a61eb211acc1916c60e3c2ee8647046916ae19989c9139a271c4d080a5111a1ddc20180771396262c0a587230b5622844e645ab8606065c26585a904e61e9438c45a993920294116843f01fe1e9438c4535804a033a199c9cd1386272454489cb058622e44e3829b0a0a09dc5468969031621b44568d3100ee1ddc3c389a71316223462b89a11336306405583330c2e119413980bf030a173c2ec8da1071a14d41b285730e9514d64e486790e9a27145f284551b5e1f72199c9cd1386272454489cb058622e44e3829b0a0a09dc391888d0f0e08b44d0899b0296132c05d8405045a273405d85f3151a27244e389170f4a230a161c9cd0f0e269c4e1822d075a22e462b8a891342266c0a585a110b6213c41c82211ac609be4e6898b0b36165c2a8830312e634c45a9814b138616843d18b6309ee30b43fa89c9111a306467a89c719be11bc16385190a6a15042d485ab17ca2de43cc86ad036a0ccc161826f07e608d43f586810c823684275860111ca158229ac9cd1392271c4c58413062a0bf41f985fb0d6906364e48535111a1ba40c689c9062a1ddc4e342f198320bc21d0c889074117de1f985a28be308d43f1866107b5173600680150ec513ae2908daf085213aa265c7110e0a0872221c7110e0e0872041c22d010617c202fc34f006a017c36a42c396c60e3c2ee84f7014e03b440a82c30f1e11fc199440d852e1372199cb6310a90bc623186390a01046e2b985cc821317dc36686b4816b02d4084811b13ad073e4e6898b1085058e20689cc80f7110c62b82f11396245c4e688a10996095c0c8868b0a7a073c30a861b101e270c31285230a9e1d7c11680ff036602740b685f300f60ccc32281630c3a18c402586c50e6614c43cc85050b62232a318c1371391132e4e688110d26132a2b4c7e90da5127e6d7889c891f16842ce8222878f127c1e3410b8d82042c24785688c1f350c40283c30a3a219a1efc45307bd161e076882c881b262c206455d939a25cc36d87708a372734345898b0ff6269c378425b813e30b469883c3138e146c04f89cb138e315c616878f18322d8c27b80a7053e164c1298d63078608b403b898b032e06440c9825b094601442ae820505ba12446d7455d939611743f481708a371fa45f283e7922e0f9a23cc09b10350f9e03b822d013a12b46a1851d18ae1e3c60c8b6309ee029c14f8593091a20146b1876705be14a444a802308b606540b6818f0a3610d428683f905b2021c2438b53033d096e0cb818b0605027e450809e8423154440886f0813f270c4d3898b0d1621d44e5809f138a1c0c12e8077045a02744218217030e06441088193101e204425c858704b60cc437982530d32271c1f384910c1e180c23c87f7033607ac128855d0c6206c2248c78310c5096e4c585fd0922096a04cc099012a06c2251c0950132186c0d8409f93861a2c4c58077134e08b430d809d013e272c15882af0c2d027e3458077134e08b44c5861b013a1c4c3458705134e08b42518051013a262c1088789040e203c4088575013e15143008490813f222c4e3809f0fd2012c1bd44918be61242389c9cb08ba052c10b879a8c37228443a44a383b6061c0db405181362302026c04d00a20342233c6170e26092a089c4670226128a042c0a501090f3e13a89c517c612c445142f589f60bac1d8861281f7368430d83ce80670bd401980fa8f57029c076829f10d60e720bbc023003e05dc3d543e9849a19741f448c588c60fe2034c61700d1230605681b081b303cc1d280d8917f08b43bb82eb11761a223b7c76f138d22ee3bb87fb10de070a424c3c31396315c2a38593185a15942ee88488f8309542c987c091731e1c4d384408f63061c2a346fb938e245c3bb85110e1a1fa41c283310aa2093437d872f0f62154a41bcb63183207843f1819f0cc31d4441b44f18ea2186422b82fd0a4a198427840ff832203fa2d3cb5304c10f8e60c881507c6169a45ac08705b20fe2448c0e50bba30623fac3c11832029a324c7110e06088a119c077046612ac0db423f8e2208fc35e45cb8fea20622dfc633091e1b02156cbe30c9227120cac2ad0f0e0652003c23b000d140616c8cde85cf0b9c4e342a9922e1952105c5cb055107de388820b03ee14042df4085810a2242456c86f053519265e986488a6710a421a43478a660d1a1cdc39b02722202451c6e503c1227e2d0874083ab11c42e341d383aa074c1c1489d878636841fa82dc913714442ef809e91231b7c10f486390c6) (ReplayFast.packedGroup 6 0x12c44e240e98f4e03a417041858c061c342b986ae82f705ec4e641698aa205a20bdc19713161bc207ec86d10e6158c0c2859901ef25a44e6406380c6272a071c807139901ee2ce85a1045a062441c879880c7270c1d9814b00c2225444b8319138e01ec1d780e300c603dc071806306aa05ec1d989c300f60e941d789c7076201dc1168bf717ea05fc03084d3139a275c13884a703da1c8c0d880fd01c6018c4e1822d076601dc03d83af074a01845fb8bf502fe134c4eb84a702f607b43af89c7139a0d540d885f30426064c0cb898b04e209643bb877d039e272439189c700ee08b4238846707da0b3a0e7c91704220a9a07ec08d03f607a448b82aa81ef03dc15987770efa1dec3f789c9114e117427183d7088a112414089cd13160d6443a8721017e09fa07bc0e300c60d541d989c300f6271c1d88bf70ce207a448b873709b618bc27781fb0cc6230c49f89cc81c7270c03d89c7076221044e6877d0ef60d644c580fc80c7038c010872b0766270c03d83a5075e271c0a58bf517ee19d4335817f00c2018c15987770efa1dec4e4845d01ee272422e800500ee08b426989cd13ae09c4131873f04da073421d804b02b2011c2b983591316185c1088413091e133c38785c312da082a07bc7ef114e273407b83591316216437840f7939a2724159857306b2262c23b86f110ea095c4288419107e10fc0e687a30c15018e66f87af1832002c2b780e316c60e3c07682a117a61b94010872b0c322fdc5fa866b112a270c23f83b300f6358c1d283af138e0ec444b839700ee08b4698817f00c203dc4eb82710e7e09e46168da10bba0f8c5a985650bfe018c24685770eaa1d740e7859d18ae098416c82c90ece0fd444a88971396358c4e683350452273440385d88453270c1fc83190a9a16d46d7850d045a01dc2298da1095a03fc1e48471087e17ec2ec41cf84f2368409d8d6306ae218467b866d0c8212cc27540f7848a270c0a5822d09a627341b880f6831316842ce822081ef271c4e1807b0ce2273448b898b1022203c1d88bf70b3e186c267883f12da25a4391832d09b6232c31586010f75038e1d989c300f60ebc4e383b1045a052c5fb8bf502fe018412180a501c6273407b82b30eee272414282c281ef19c407b8811101e271c253883f0e46245c15b84db06b20cc42a8862b069103de33b84d30452195c30b859d0bd6094c37c40e3939a0294191826d083209c40c584d30cae22840b1407b912e0ecc44a8319138601dc4e6807b032e262c21b407b831236bc1d989c300ee225c44a8319139a01ec66f822d1a6230642b7800b17a603dc66f8c190016225c339806117ee2fd40bf84b11386225418c89c700f602c4191843f01c6115c2b78c2d053e0a840c483291b5e052c335847f0a7a315c193859316c615941c785dd0fc615dc0e740f7869e0d441bc818b0e4636841da83f51142209c1aa861904da10fc07b814b02c60c9a07bcb63071e03b415080f7047a30b43d08163100e107207bc1630445038e03b822d029608f410d85470b06134426989d701c603dc3ab40e38b3a1e2c1d4888d0cca0a0c07141898766270c03b8897112a0c644e6898b0312065c21b41898766270c03b8897112a0c644e6898b00f6271c1168bf517ee19d4337891711420624154816d06aa10dc346868f0836131c19480b110821b84129887310da25a42b0832d030a19ec47184cc898f273445089c7122e262c1a887a70e4609b43d086ed0e3210fc15b88cf044621142b18711099910de4e6861b01fa0d3a20eccdf18ae164c4238d630839073e6b18cdf138e270c1d98d310f5e0fd41548da10b4e0f1a0c4c9cd0d16058c07e87a680f7064403d8daf028e17cc4e689c3045a01dc07f88a103120ca44e3891704ae262c3d0895b12da25a413b868f0e46106c461832d11b221742cd856080f70ecc4e689c3045a01dc07f88a10312358c19489c70322245c0b688270c320fd46d0825719be34c40a58c190ade002c4c587a1039e256c03d896d12d209dc193868f058e1c8c5b1841b065a0e3c42e80ed0b42166c37a88488313225c4e1822d076601dc4e3819101fe245c4e6816d104e186444c83f5001e004c44a8319072e34c40a58c190ade002c5e983510f4e1c8c0c4822d00ee03fc6d08cdf138e3064096812f131630b46d78d630f420a7c03d88070542164c21b4189882e229c3c18daf138e08b403b80ff1b42064466f814b1832002c4c587a102c601ec4038327058e2d4c5b18d6303121f0221bc847083b1594307441789b2139a1dac8a10ff90ece4e689730ff61e8217ac98b05e90cb65fb8bf5111e0eca193c22d06590bd61ac84c682ab0ed40aa42c393920ef420e41e985ea27244e68077095a07a425889c50bca141415482c30a250bd6116807701fe12b444b8895063207a439083270962271415487870fe507a644b8077112a273411680ff095a2fdc5fa872304e609e421f817b04b201a40068153131612c44e2806102fe07a431f822d00ee03fc139827902f601a412c843f0e4612b43bb82fd0aa6023428284b7019e1b2401282a907da1e1c43441e993920b3c158845d14720fb404881b105ea07a4194858d0cee134c3f942f587da147c20542cf82a618fc25889c51392117415880470e7a10dc11682cf103a29fc2a942cf9392054c258863f138a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ea03ac9c7058e148c48b877d0fd20f545f2838f0f5617742c981570a0a232c0fc83a9057e13f43f1849e80c70c6460c8b6309ee029c6d0811f1022203c6b183c31386350c67b89c90652271c66f89170fd20b1c5f2838f01da17742c982150fd61474306875d100a1d9c0ac850f119614145a98879046a1c8c32081c10efe10a4231815a8067094c08f89c908ba01dc11681b3022a064c30b80c3012602fc4e386f700ba1c8401988ca80a7014c0c5855100c5014e0d9832913860cc412b80531392064c25c845d00ee13441d785cf00ea0d2c05f817f0dfe185a029c9c9032612e40c3819708ba052c1168511019a014c6d0817f0f9e07940f784c103da011c05a40cd9832061c288856f0016272412b8193097230b40cb845d0296358c4e18077045a33dc698832919be014c18c817f069a1b2c0f2805903de13040f6829f054202d4023804904962d8c14480bf071e03342e784df0bba0eec0aa8205020a040440a85430dd636ec10a87eb0d82103c30740b5938601dc18c834f074a14444c58257045a272439e818d020e19dc0aa80b509a602cc21f85eb044106361bd816f0e221932029c98b032e2724020873d0616014c187837b02de081410382030bc218140f880f082ff01dc4e48319049e0d3420c881f039900ce1d4803282b70fe437141599b4236bc40541579ac61d2466f8cf7003a13dc60c89c70fd22f943d585930fd61b0440287671b42350c1e180190fea0b1c1ea851d0eba270c4e4804108ba01dc11680fb8e721cf41578035087e03ec0a38dae81fb11740a589c300ee08b40c3823d01fa072c0e481c703660e0c255831902f20a4a0a0c98b1396270c4e487fb0652229c4aa861b022b094c22e814b00ee08b40d981910326185c25c8401084e10c41098723056e14142984113938601dc11681bb0362065c4c5861a81fb12f408940d58e221c14417406393160d64267406180c212c44e2406199be271c4e18c190ade002c11680630f0e225444b8bf717ea19ac339806101aa358c08a8c5701fa0b1c0cb86bf014a02ac05485a116c60e3c07685930aca273420488bb139618b44e48cf7095e1e0c22b868f0d1a1f8c3bf87eb1b4236bc2e8864107ea14841cd411581aa11a207ec9cd01aa0184453898b12e60c0a06ac9cd1386272c0f480630f0e08b407e87e50296358c03b89a713362684544868918ae08441d388390322035408a82b309722724446853502ba1414137411581aa018c3c389cb138608b407e87e51316052c03088a7134e20e4181867303d22fd41d3815b02b226844cd87a317ee19ac33a866f138e1bbc016829712d22764196886d022a1cdc39782510b82066c300865c822b271c26e836f0229035603187871396270c11680fd1316052c3448061114e269c41c8303031601dc44a88970c2e035405f8319069903f666f87af13863064005856f139607a45b1838f01da0a845fb8bf50cd6225423f8d631a620184339822d00c6225c05580a9095e1e0c6d08daf139a0fd44d3840918ae30b42c984570bba15943f18577078e2d4c13040619396273403189a700c61e1c4e1822d075a052c07e800f00221e544e6898b01560e9c1228bf502b6065c220825318ae30b43d78c190ade225c3398457053e164c66f8b63071e17745e986e5078a15dc00582c708462fdc335889508fe084433a817f00c219bc4e387ef1336268454488bd08660f444e48cf51ac61f24237888d0c822d4c290839704c2149c262875b05921d9c16f8141111a271c437825f0bb505066988077091614d4282867702ba098c2cb82ff0b660d0418186811b410456328873c81fb27340e1814b03222fd40318787138608740ab84e70be6271c3f7811500c61e1c4e1822d075a30b460c87af08822d8c1c785dd18ae2f4c37283c50ade225c3398457053e164c66f857717ee2fd43358191138e01dc1148d310b7e26840a5821f1b42002c16384230cde050445080fc8283018c54485a11ac62fdc5fa866b19be271c4e18787112a225c15d85131a8605044028cf7072e14743bf82cd0ece190446285b2828327244e380a5139a0a6c44684b5131606341998271139227344e385050b560ccc4d0888d0eee100c03b89cb0296065c4a784cb050627244e689c71176184c19980a5111a1ddc00083590a76148c48b819906e6050435042838b521cbc3c683590a760c52138c8a1060508a65448257138e245c4378973067a05b42f1865f129e09442b384c28387270c031878702961d8c00081151b4211045b1822d075a084462b89c7139a2a2445e89c919ea070c43788231079070e5fb8bf50cd622544e1847f112e19cc22b8c2d19be271c03187870f5e358c5a9826107a504564e180630f0e08b40a5821117ea04543b1822902b6070c0a581151386018c3c3876300c61e1c4e189cd1316065c0a58115045209145fa815b04222fdc33a86730cd605fc03089c70fe610cc1e889c90f9210f415980bd018a266c4d0888d04e221bc12f82f28387087c3ba89cd138e270c031878715121fcc1e889c9017a031445f829d0385097e12f85730f3108a64e180630f0e08b40a58211138e08844e681890fe6272445d85130a0a09cc30941159386018c3c38bf5032204540ab821c8423270c0318787002617320fdc689139907a64e18063039f22e44e6406380c6) (q (ReplayFast.packedGroup 6 0x20444e640cd929e2732061c93b139902fe34689cc81731a3c4e640b58ff62732057c8a1139902b64b689cc812722ac4e6408b93422732041c99b139901b62b9806d0d6501ee2b9856b0d6501d640383870f85017e04e805e804f009c28b406d8346022a031c2e70bdd0166111821d02a210fa02bc22d0795014e32082f08033006400f802100ad00ee04d809502dd00360c384d3041e0ea404140038066000c3bb89c68007000c05480ab0076095c125811f1512003401985a10ede2044116898b02d202ec13b8213017e100201dc807045a0ca401d81870372076c07e89ca8077272c1988c2d00a6057c0198003014a2a242d08b53001a1fec3b786c5007636844088807101e358c19489c700b2018c11a80af17c9018e00180a516c613dc60c80a707821b1466f82c7185a1e3c14f85930aca162c198803b1b421fec4038a891142096a02cc98b0d8a02a405580a500ee01640cb81910426185c25c845d0b9e02fc30d85e480b32d8c27b8c19014e0f0466f82c7138e11746168b53001a0f0c6a18d3100c201640a38783049612e4410870904da1c8c07c84d70c3e1f4c07685dd057e164c3f18565091a1474402875d0ece177c5f2819f090e021c16c83f9106101665b18cdf16a636bc214861f0c5a2d8c27b8c19014e0f0416380ed0b2615941e18d3100c2177c16e8be5106d014e1988033026e271a006c14b1395000e408880f151201dc11680330652000c0068015032601b405d888d131605a408f87810b3614ec2c7876f01aa224c0a683e8800720444078a8900660ca400189551282252434688090662058c129822d13961a3422e814b032e01dc1118839064e1c44446865d0a7616ec3b7819903ee1a94449803501a614b435d81470f0612e412584df0e1209b43e485950bdd000e5448077045a000c0c881b31316186a001ca8900ee08b403a898b139600ec4038a8900661fec194800300f6085c10284d309a2315c30d8723138e1ddc66f89cb00ee08b40d88059011a1f4c3ec8063131611740a58077045a128c028805302e2012437d40638c3a061c616842f0fea0b1c60c80a71316272c22e814b1b420f0c6a18d6300ee34c40308c43053e164c2b2851d0eba018c38685a280c72f941ce85dd00c61f8c05c8577021620143b38bd3063a0564165834f090e0e9404381a705b2056a03dc0030e4600cc4e38777030e262c4e584b908ba052c54487fb00ee08b419484010fee229c05f855310ea185c3ec81b104a6011c2978149101a0cc414b851106de063428280ad0a6101d60d9898b0c35018e37586050e8d01661168077138e262c22e814b0a0a1c9c29881790946014c0b880490df5000e4e381871316272c25c845d0296203c54487fb00ee08b401983290006061c6168033138e10bc3fa8c19014e337c4c589cb007636843fd88071512358c6988329042e081462b82c700b2185c3848daf0852186c41f872107220a9415f829f0b2615943078bd3108d000e20087f7114e21d441f81b10dee017439083910006124412980470a5e0cc4409824f0a2201440c64003938e1ddc4c5814b045a0d9415280750006195430e806280eb204c127809f01e2180439a406393160d5c2b9807a80b3052c4088a890ff601dc116832904a6011c297855110ea20fc0d8805d00a6093a01dca890ff601dc1168329081612b407f8857032e061c0c981b10076064c116807701fe018a01dc9cb0fe61a6425c852f0076017402c406384261fca02cc98b045a01dc07f84ad1026093c4e584a300a2016201dc7fb151212b4116840b032e262c0c98273028a185c023820500a61c8c019814900760a5c19489c70eee12b42c68505122e136a029c077045a272c251805108ba05d2019ca89100e271c4e480530322272c0c9803313161fec4e1822d00ee065c2518187013e315c3c78023003e11740a58811101e358c6988063031606c402880a103d636ec02c8da119be01d460c8c2d050e262c4e4845d02960f0c6a18cf700c21c4412187990d6a2d8c2b9864b09ee189c053829f0b260b4c10a851d0eba1fac36088050ece226c5f2839d0bba1f8c320846307f214342da407586fa05d4025889a80c7014c4c581971142133a02cc45d029611c434c8877008e1c4435e816e80a700cc4e4809f1396052c4e1822d183206e419381db16c630b41c785dd19be00cc3fd89c9013e315c3c789c3045a06e40ed8c2d1832272c0a5832716c613dc053829f0b26102c6d08d310fea0b4c10a8811131601dc0d9818b02d21f8c4e3809f13860c9c2c583c30fd22f941f340339396204440787fb138601dc116811300a6044c4e58811101e1fec4e1832900660ca43fd89c91396044c07e8c2d0282052c6b189c3031612b40d581631b42315c193806300b2099c5b184f70fea306405389c30786350c67b8d3100c2162c4e38cdf0fd20b1c5f28519071e147407685dd0eba164c3f5860d100a1d9c294845b032a063c21a850d07f2118c3208b53106d018e19487fb1392272c08980fd185a06ac0a589c30282062c0b1832716c613dc3fa8c57095a20444078d3100c613dc3fa84ad023e358c60c8019003a337c03a8cdf138600744e480410e92006460c84f7014e12b46d0845d1ac601dc11683c31a8633dc19d89c70fd22f941c787ab009e164c1ea851d0eba1fac36088050ece) (ReplayFast.packedGroup 6 0x184c37b8439015e0e9433b830311aa178400480f7015a1a041be83410dfa047a016c9c3045a02d403b8029022e12b419484930036129404c80510142050c04e89cb0952052c01689c3095a08b403b8029013a065c28181bb04a6138430086b114a21ad2016c61704e6101c3098439074a23542f081748053270c19480b5045a01dc07f84ad0926272c0a5803d005e00b44e18329016a00bc01e89cb029612b44e3822d00ee03fc16480f101fa06ec5a9802908e2223421f88cb017e101439083190a5e1a6430b827d0c020152014c9c3016a12b4194849301f200a44468258805b272422e8471087e00b44e1822d00ee03fc4e589c908e210fc22e84a9095a052c0138041009a14bc39e8763105e107c269823907ee10140988398805b0c64127872100d21c8c1f683fb0562011c429881d0d3600b2017c9c3138e08b403b80ff095a141437b853104e610fa014c9c3007a0ca405a89c7139612a42568493029601dc16480f101fa009c11681bb014a188419380ef09a606a406b8073049e00bc021888d06ae05ac00388cb0b5a16bc1cc82c5089e18142fe8028807b270c05a84ad0652124c07c89c7139612a40a58077059203c407e8027045a06ec001803308160174127888d16a600f44e18329016a271c01980e3095a124c02e824f16a634c4001802718ae306421780a717a6039434385930dba20146a183c319ea11bc66f8c2d0fea0b1c28c851d1ac61d9c16f8777045a102c07c807701fe1c8c139843f0c2e00d4017850501a2023407787d316c60afc1ed8255010e1314038403d8c261c8437b876f119609641218621007a16b42d784d3058a05e430285fd02e509664e180b501c634c40138c571832271c21780a717a6039434385930dba20146a183c319ea11bc66f8c2d0fea0b1c28c851d1ac61d9c16f877716c60f6c12a825904c2021c5f287510c320bb212cc3c31a62350c26280718852034a02ec9c3016a08b420581970652271c019877700ee12b40dd82590c6e017403885050e4609cc046861705fa094c27085f50e8d08ce4e18c19052a029c61680ed053e09d46208b6303520c9a108c80d0361083e6d082ba83f3079c1fc407d9386021c330807c83bb118c168418f90f621d2091c9c300ee07743c2801881b7048c29c80da82d7270c116807700de09cc233411d89da271a013c32f06c206ec3788027138e04744e2414d938601dc0db83b70392072c1c041338f06137a069c5010772122416a82db056e063a059c0ff0fc1027e0ab84e080b7027402d4027865e06ec4e383610de203c401385eb0835009e19781bb06c208444e189c70266153c025832f03760d8437880f101fa15d42ce86970a46094c4e5851b01a6272404f845d004e08b43828329122e01dc298850510c208cc0fc85b10166185c3af861d0d721e64361413386c20cbc0dd86f10bd61382069c9c3029a0cbc01381bb06c21bc407880fd0aea167411687050652271c48b80770eee0cfc3b7888d112621ec27080d310ea04cc08d826a829b270c4e3832f03760d8437880f101fa15d410784e10a9e012c0a68243045a106c28d8211065201dc4e5811d0b72009c0b587150a610c2e1fc82ba85ff270c3c383610d390bd629080dc85e718d413b42f198321b9c28042eb808a02c203ac07513990b8e44d89cc847f08fc4e640db81b62732170c70b13990b7623e89cc859f1a144e6411d823a2732166c8791399024604889cc85932a244e6427d84fa2732162c197030e1ab206ec0dd04e108c603b830d08da04ec3a482308587245c24d42c18582183215ecd4308a6116412f83950c0d0aee28687c70a66063a15bc55708690aae3dc89c8819f00940674053983217741e28052821b3064290863902190aa627b80a70c3e03b210ccc1904310a966168c190c8e0982150c0df01ce0bba14ecc2d17c62714343829f0a560e72130cb63010e19841304293830e1e1c34f89ca851b30640f08052850712343aa42779b421d9c166825f9b5e3684214825e84e334c41e1875484332f4c07282cb043109be11680fe83b706cc019817a837b01dc0ed809d037a1adc162423387521674430405d80ba06c2118c42b046608c202ac05501aa117a135c2fd0909098e2fc88fb0b92196212fc549051a063a10cc5dd078902164e584970431017e02f834a80d708b40424015815200540354013802617320c7c18f08b5096e27589ca84531b1c41b42218d42273210fc491139505a60dd8169139903a603b80e91399087628989cc842f227c4e6421387be272a108c61b1399083e4528348840f0bac4e642038652080a003c22d000d080e391881706a507de0708b6283d730642b7404f81da013c2db41e98e1a17a43d1419597a60f3a0c7c18f0329079660c856e8007000c4e640338066273204fc09f1399070e17a89cc8377262c4e64181830227320d2c1a5139906e628389cc8307060c4e641a784d627320d1c2ab1399066613b89cc831b0dc44e6416d82da27320bfc2e3139905be2a289cc82c720fc4e6415f89fe27320adc6f5139904ce09989cc82b31e9c4e641578a2227320aac7911399053637989cc828b10544e641418e82273209bc3211399047e35e89cc822b18444e64113867a2732085c2bd1399041e1f289cc820b0d744e6410186b2273207ec80f139903ee45489cc81e3))) (q (ReplayFast.packedGroup 6 0x6ec37880bf0172106c62b801d19be01dc6988667183201846168bd300ba014c02a83f9077222143558b530afa07dc03c405d9386272c0528027045a000c0bd822304862f4c14a808f17c6315c6988061185a33dc6b1805d1386272c0528027045a000c0bd82230486271400181bb0de202fc05c856880bb0fe4165828c80ab30b460c8bd3052a023c2ee87e319be0b6443e808680a7270c052822d0ea2186422b84f105fa149407a84b7023901364e189c900de01dc4e5822d01fe0752024cda10575010e6168c1900c20a541ce85dd004e315c24682cb078901066d7854c807b28e41ee8276807733d404383d901a500e64e18003045a089c1d3878702f500be4e180a509a6091c1d3402d804e315c61682188053270c0138c571832002c14c8061084600465a9822880131fa404f4003938e000c4e287e902ae1382001c9c30012271c48b8cdf0022368405a89cb0296038c1e18d311a86009c62b82c901e203f46b18329037630b4001810109c2063c12b815703ca13d41638029005e01bc193824b03521064620829f0b26159428e8039005a270c05a802f0052272c0a58027064e06a46988c5703ca30b4620829f0b26337c60c8bd3108d00b64028277005a118201cc24302961c0446e858b08aa1b746d7860e805f270c014802718ae337c004800309c2055c27a82c703ca2f940dd82c901e202d407e8101031e36844e5814b00ee038c1e18d311a86358c60c822d00c230b45b1838f0d0e17742c985650a3a00bc3c78095013602743f18bd3091a1b94402848704ee021c22a82d902e20814168402f96c600e44e180091b42358c0718d43016a34c41e1802718ae337c00184e102ae13d416381e517ca2d8c1c786870b26159428e875d059203c40dd80fd0202063c0088077065230640308c2d16a608d424688050ece00ec01e89c31ac602d4071802718ae002400184e102ae07945f28b63071e1a1c2c98cdf1a6230b45a98235091a20143b38da11a860f0c27a82c70aca14743ae81bb059203c407e8101031e0ca460c8061083203e40cf8487005d00f64e180290352271c3bb800309c2095c0dd82c901e202d407e8101031e245c00889cb029601dc194822d087e0354125805f04fa14142c086b3036a1b4417e87930ca900ee620875f0c2e106407c819f090e021c16c83f9057500e66b18009000613840718d43016a34c41e1802718ae337c0ab84f5058e07945f2838f0d0e164c2b2851d185a30642ee8cf70fd6183440287671b421d7415d83f900a62f4c372402f801213842f380f110f6271c48b8cdf1b4202d4698802718ae038c6b182a705760afc45a4029800600a2016c9c3139611540a58077004e08b405282430c4203bc26984d1096e035c0948297110e1c82001c9c319be271c0048da1016a272c0a5807701c60f0c6988d43004e315c1648d63065230641168061185a1fa42cd8be503ca13d4163802d000600cc67a846f085e1dbc5a98519073a147434385dd0eba164c36e88050ece0aec1fc81e70fc608a4620878f014a0c9c0d58530805b270c2f989c70012245c03b8329005a31040d780af054e0afc0b1879f0ba500b64e1802718ae337c4e387e909ea0b1c0f2859b0efa148c0048917002202d44e5814b00ee038c1e18d311a86358c194822d185a0a7c2c985650a3a00b45b180a500de090c3108327105e134c2688191035a06a42428073005e115409484610e4e0872017c277100a1b7422e8289012e0ef402484b906260be2016c0091b42358c0718d43016a34c41e1802718ae337c4e387e909ea0b1c0f28c2d053e164c2b2851d0eba2f9460c8061071e17743f1848d100a1d9c15d83f905b2021c2438bd30dc900464e18027139602ac1168011044608e438884f909a2134c03b81bb059203c412980fd0202063c3af809d09c2271c016802f0fa61f6430e87990d6a15cc457402f9392117415880470e7a0c4c0f68310805b270c4e38917002206ec16480f1016a094c07e8101031e02ac4e5814b00ee0ca4116802d05661ddc53f865b1392200c3b28723081900b64e189c7122e009c05a89cb015608b4008822304721c4427c84d109a601dc0dd82c901e2094c07e8101031e1d7c270815702960ca42a984850e461cdc292872110060e6430e81790072113c41d40118012094c270815709ea07945f281bb059203c405a80fd0202063c6d080e3078634c46a1802718ae358c1948c1900c230b44e38cdf122e0b1c00881a918820a7c2c985650a3a1d7400786dd085e20141ce87670bba1f8c0f383f9057500461298028801f270c4e589c701560044007814b00ee117415880470a5e1d9401d8119052e0c6409087270e420a04391827f06de0732014c9c31ac602d40718d310006009c62b800909c2055c0f2806117ca271c019842f073a1a1c2c986dd100a1d9c6d08d43078613d466f82c708de33d428c851d0eba30b460c85dd0eee245c2f381bb059203c407e8101031e21ec03b8329054e0aec1fc81e70fc61d4430c82bf09420bf43cf82c28013270c03b822d037612b44e3802904ba140c08b809d000600cc0cb8777005a012c00482530cca138418a86010d060bf2004c9c3065202d44e38029022e00cc3bb84ad045a01dc04e8197013202840bb84930036129402881430a06272c00f84a9029606ec30b8273080e) (q (ReplayFast.packedGroup 6 0x16f4307404d804e272c01c89c51ac60192011c9c3045a01dc05280d9185a3064002878f050e009c4e5801b007215bc14f8c570b260b4c04e800302f61e1c6d0819301320284698802b0046054c36f8bd30f060a5426f808f055e02f406080c50bba358c2a586dd08221c843f1839103ce355431e82d08047270c11680a5004e1d141d3401b93860014116807700a20264050809d004e272c011801b014a000c08b84a9094a140c0a181e3007205ec4e28787009a014c02a805d1386001411680771396009c0298055005e02840288099022e050c0f1801b004612941fe84390cee179202ec407085a10cc30b802b004a036202ac9c3139600141168077013a028408b81930dbe101c21083cc80a7270c00289cb007208b403b809d000605ec3c389c50a06065c05281bb023e180c05788b109aa054c45b83e101662722026c9c30326065c05284af02a608fc1d34005800a272a01cc9c3014a052c12180388093000c0244045817e02e4080872d02b5001602289c5000a055c02689c3138e245c03b8027014a08b40cb80b90446106c0708690809b000c00281bb0ca50126083835e808b270c01380a50296090c01c40438ee6000c3b081350385010600181bb0ee6157404984d4807f055c126403b983230b429b403782ae245c19c824c805b041c03a40059386001407789c700ee0294001822d096e00b43c38037017e02e420d84fa806f00b43c3800303761bc2016c9c300de01e44e5800501de271c00181bb006e0acc25c803b0002008401686f08077270c037807913960294013822d0dbe1d8c01280d0806f00dc4e189cb004e11044e289c702ae00043f48107049900de4e180a500de01e44e580270882271400286df0ec601ac1d38037032e093c03981ef047d00b64e189c9004e11044e280a5045a065c08086490a7e1f7a010c9c3000227244e5802708822714010819704920402010c9c3014a08b403b84b7003a270c052822d01a100764e189cb0116020c0138441052e27244e2839f0fae0fcc3ea8003037602bc08f84d50dfa03dc4ec400b82021bc2002c9c31ac601043c38079003a162c4e580a5004e315c66f8c19039e002c163856f138a022c0418005138e01dc6988003037630b401089c31396029402081cf138a1e1c0138c57071601bc0028d31095a1ed42b683230dbe01ac0178039032e00b44e1823b04f212b403b89cb000608b40dd88a707e20fac42583c9036222dc38d8603047e0a441f081f1054627241838676805b00b40218bd3052900b64e180a51396009c037838b095a15b419186df007208ec020878700d6065c017822d00ee03fc05887b5074a073c4e2802d1386272c0208787014a009c1c584ad0ada0c8c0358197039e2714116806f0dbe22c46b1801d0b1630642b78c57078604ec66f89c700ee34c40dd8c2d085e1ddc029808f00be17743f1803b138608b403b80ff0162094c0ab81b9049a180c09b403b9a8620143b382df007e270c116807701fe358c60c8c2d016e21f401d403f924e02bc301849d03e900b64e484b9008a109405183ff0c9e08fc0f880c880433684024859300421594217877700a6023c02f85dd0eba1f8c2468065005a270c2298285077a02943bb81cf0f0e009c62b806f000608b40dd84b9007e054c36f8055016209b4038403f83f6065c10f8863008a229c17c817d0146135418482970332141408e402d83ce18d43b385b3015e180c0c18927093a0fe40c0837704c6094444287590cb223d41b340219386272c0138c570082073c02485931b42008466f8c1917c6002c163806f027634c44e48cf707aa1fac01f815302a21b7c05884b904da156412d802d0c8100fe4e18da11a6204ec66f8cf7139602940138c57138e01040e780490b261fac36083c30042306400582c707aa149c3ae89c9050a0ef44e281570f0e0e2c037822d03f600bc01c88b1032208ec25c804d00ba0ebc33b84a7007e039c39083230162111c1298069057900fe4e484b9077a2714177803f00960e343e5405d938627241de838b00ee0234255805d0e9d02364e483bd0716272c2f2834f05d60a8203cc9c31396009c00b819100d501966988daf00ca183a038c55905e501a63698603026d017618289c2809b272422682f6809330642b787b701d901064e189cb014a009c62b813b000a007466f89c700ee34c40018c19045a06ec0bd86f1044607ac05f80b90486106c6b180410ece01244e1824317c6271400181bb0de202fc05c841b004e07ac62b8cdf00ee30640308c2d085e0a741ce85930bba014c034404999ee012436087eb0b2603b42c481f7096e13ea024c9c319ee0294013822d000605ec111824317c618d4231802d0c8101064e189cb014a009c001817b03d608b41118243138e06ec37880bf0172106c02f8d630a12271c02089c700b9010602089c3000606ec378838b00ee08b415d8da1095a03fc2b680b104a6060c08040418092013402040439832029c66f8be3053a164c5e9804280d3090c0138c57183230b43f1848d0c6a0b64063808680bf270c0138c5719be306424182c717c627141e1813b000a008400e89c700ee34c40308c2d00be10bc14e839d0b2617742b2828300a61f8a02fcc1909060b1c67b83d50eaa1b043db884c80bb270c001817b1ac6272c0528027045a088c1218be3138a) (ReplayFast.packedGroup 6 0x1e1c4e5870d002a094438681bb0c0606140ce81a1059d004669880110072337c0138c570092186460c800516c630b44e389c50fd200ec08080c7010e0b6431a8be30b12177427b80a70d0e164c01482711ac61d9c16f81570172106c017808301161c3400181bb00fe1efc2148603030a350c67b83c30ae21b3c36c80d2809300144e2870d139600bc3c389c7122e00ec0cb80cd01861fa408080010e5e00540a281570172106c0138c5718322d8c27b80a70b121a1c2c98cdf007215dc5f18c2d0bba00a4698801104e2012200ac9c300ee009c11681bb0bda070446480ff037e1e542c081530dbe02c400a403b9386009c62b8c19000a2d8c27b80a70b121a1c2c98cdf007227140ab89c7122e2f8c61685dd005234c4008827100ee00bc3c387e913961c346b18003045a06ec5a9803b000203ec39784d5031601342bf8d43100a0f0c3b382df00a21754084863b0bda1d7c0d888c303260fc41ff86df054a10943d680d280a300140268573138e271466f87e9005e34c40088be3185a30645b185890bba009c62b84f7014e1a1c2c9802904e2055c01c8577007605143bd870d0093000c0248daf11ca0b5c471834704a101364e2870d020901264e3872f01f61dec48b8cdf1ac6000c3348049138e1cbc07d877b026a001418f825102c2213c0b240498f66190467b82e70b0900ee083824c8073270c0028c2d18322d8c2c485dd17c6009c62b806116a608a2008c9c319be009c62b8c19000a2d8c27b80a70b121a1c2c98c2d0bba2f8c0308011091900be4e18005138e27143f48cdf17c630b460c8b630b1217740138c5709ee029c34385930052000c030802f032e02fc05c8101106a106c6988b53045212341388bd3055a009431a89c31ac61d9c16f800309f619c403b8001045a06ec43d8917099205143978393035e00e44e180771ac608b43b4821701520fe4233820e807312dc01a805b0f6a00aa017c9c7138a1fa4024402b9ac609dc46c81a2804b270c0028b6300c208a403e82d8804700145b1861f19ee30640028b6309ee029c61685dd0d0e0b02010c5f709dd007600181bb0f361352003c0030376194a002cd631386272c01380a5045a0084111824317c6315c002878f1832018461680070fc617741ce8bd30529001e4e180a5000a272c0038021045a271c01180bf0172106c0128d31095a129c01382230476091c25585431b42337c6168c190f1e0a1c62b82c703d60a7c2c98565048627140c58003091a09c43ae801d08c618d43b387a105761e1c1fc83b900761b4c0438249056900964e18077138e08b443783430c861fc2011c0070316000c0dd80af09a900860038003031606ec0cb80af09a9007e6988345066e0a2a00ecc2d18322f4c14a808f0bba1f8c240887d010d006e0c881510221001e4e18005000e000c11681bb0ca6065c03b809c800f270c0138c5713960014001822d00ee027400d8da1007205ec0458083003a00840038027139600e43df4007938e270c002822d00ee02740c9800302f61e1c0c88d6300a2001c0cb8099014234c466f89c3078600143c78c2d18322f8c2b7829f0b2601845e98295073a17743f18cf70c660a1c1698423139612e44e28dbb00ee007c00181bb0c8200ac2e382ab051e0f7419181030f7a180c05784b30976135433b80f702b20d8c6a182d108c6189c23586fd033500864e1802718ae00143c78c2d1832272c00d80390ade0a7c2c9828705a6152c69886dd04e208b403b809d000605ec3c38da11ac61d74011401d938634c4002822d00ee02740cb8191032602846dd801b1b42009c4e58039000605ec3c3802100a2001c00e83a3004900ae002878f185a30645f1856f053e164c0308bd3052a0e742ee87e3091a36bc14382d30846014c4e24025804e315c002878f185a30645f1856f053e164c14382d300c22f4c14a839d0bba1f8c2118787138a272c6b18cdf091a0a0c3ae8023097200946d78052804b272c229809107ba137a011c0050f1e30b460c8be30ade0a7c2c9806117a60a541ce85dd0fc6337c24689c71ac6272467a81e708de21f431a80870ece0f641dc85b2800f270c0f18006804308bc4e1401d938630b460c80050f1e0a1c01389cb003600e45f1856f053e315c2c982d3045a01dc04e800302f61e1c6d080a11b76064c0cb8d3100c2008c01081530dbe2f4c14a839d0bba1f8c211801d1386272c0108153000a08b403b809d0326064425c8d63004a114c09940259386009c62b80050f1e30b460c89cb003600e45f1856f053e164c14382d300c22f4c14a839d0bba1f8c211822d00ee36840508dbb1a6236bc66f85770ef20f1a00ec9c90e6201343c180250566271c232801c804b270c4e584df08a2112c09286770af900864e18023000a08b403b809d000605ec3c38027139600e40c98191032e06ec01580f3004212e427185a5021e0e343f34021938600141168077013a000c0bd8787032e01742d282b3004a271c01086168057009c4e5802f13ae015402e802b0b4a10cc012878280bb270c01389cb007227244e280a5045a22c40dd8603093a0b72011c9c3004636bc1168077185a3064002878f050e009c4e5801b007215bc14f8c570b260b4c04e89c51b4202846dd81971a622f4c14a808f0bba1f8c2118cdf091a358c0294055939612e422684e280a7)))) (q (q (ReplayFast.packedGroup 6 0xde4028767057607e2017cb5317a60052010c9c300521e1c01280230022052c003802718ae00145b184f70fea000c60c822d031600bc4568d310552164c1698037138600145b184f70fea306401782a9004e315c2c982d30006001c4568d31031600a43c380251b42008c008814b1ac608b40dd8039138600a43c3818b003a00440028b6309ee1fd460c802f16a60aa40138c570b260b4c0018007115a34c40a58013004a36840118d63045a087c00b8191028e337c02c84cb0be6159401082710eba00ec00881b90aaa04043b5403b900a1d9c15d83f905b20a945f2838505c100e66d780af030610a426a818d0202155401084230c1d00de2a58271006e06e401a876a806f358c6d0875d100a1d9c15d83f916a6079c5e98014806b06342aa8100805f00440a58029004a008c01789c300521e1c0c589c9003a004422e8cf70956129c013814b002600946d0802318ae30b40028b6309ee1fd460c822d0f06087c3cb8257002e06440a3812f19be016411584cb035e2f4c16382450a86310413a82330a3217742c987e30fd6190417a802b1a621cec20b402f938633dc25584a70316020c04587871b4200440138c571ac60014001822d037630b46d780af085213540cb80bf0172063411582450a8600bc698803504e2183c13b86d30c6a2d4c06d846317ca08d41528474806b009c62b8c19000a2d8c27b80a7009e2f4c13a402f815e33dc003802718ae358c60c800516c613dc0538c2d0fea000c39d81a70ba220646a18805110609dc24a829f0b260b4c10a850b0c521f8c23d85dc8057270c6b1875d004e315c00284630c6a1d9c15d83f907720f645a982a517ca1fa4034401d9386004422e814b004e02ac1588839003900a64e18007000606ec37880bf0172106c38f802f000600a40c587a08053270c3918d63004a36840148023000a2d8c27b87f518322d4c154802718ae164c1698003000e12d4446821504e21d740dd86f1028220143b38d3100ee004411681db05760fe45e98917002a14041528be50fd204040158144805f06643d04025938601dc0038003045a06ec01a89c300ee0094008814b000e009c001878700261fcc4e488ad0536141430989c30022009c11683ef04e60ff4017855a806b05ec3788029017e02e420d84ad0e3e102c20285e4805f1d8c21f80ce804b09bc4e1402396a6008c67b802519be270c5e9802718ae3064616800516c60aa42c986290c821484086813b027e1d4a012cbd30029008e01089c3004e315c60c800516c62d4c15485930006001c23788ad1a621b042bc82a517ca041c0c187e9007d00865a98bd3002b270c0138c57000a2d8c60c8c2d112217c2003c9c30022166c00180270b4208b400384f90f0e06ec3788101138e060c4e18011004e1684116800709f21e1c2cd859702d21dcc69883c318ae337c0128d43004618244e18011004e1684116800709f21e1c002859b0b2e00540b487731a620f0c62b8c1916c60aa42c984f70fea0b4c66f8565004a350c28e8003004206ec3788101138e1cbc43d855f0176245c01540259386004401385a1045a001c27c87870b36000c0dd86f1020214544e340219386004411680070b36000c01385a109f21e1c0dd86f102021dec4e34015938e270c00880270b4208b400384f90f0e000c2cb859b04ca1b840c5857b14ae20d420d86ab00ee0c043da803500b5001e2cd85970006065c1af802f00422f943c3884f10b6020c0458197006e270c0138c57183230b40028b6316a60aa42c9801100422f9411a8cdf0aee272c3c381930322065c3f984b91b42001c0128015054a1202012c9c31ac61e1c008819303221fcc6d0802718ae3064616800516c62d4c154859309ee1fd4169802117ca08d421189cb032e12e40038cdf0aee34c42df82710eba271c017838f0bba16840f4884f10b6020c045824b17a6191c0a48025052e0e7c31a83f30ece069418540379386009c62b8c2d000a2d4c008823519be271c67a822d1396052c0c485a103d2166c2cb8003037621ec02084d51a62079c01b8da10d020fcc35a87990ae61c5a01bc9c31ac6009c62b8c19185a00145b18b530552164c11a857708de190429086350ece13dc3fa82d30846037416f85a1139607a415d83f90372042c300865c805f270c0138c57183230b40028b6316a60aa42c984f70fea0b4c008802117ca08d4211838f0bba1e1c2d089cb03d2052c427885b032606440cb8d63139233dc3f984b908ba18a46d080070fee34c431982710eba271c66f8641002a092c5e986470292009414b863509b61d9c39782bb0cba0fe4300810a802b270c698802718ae3064616800516c62d4c154859309ee1fd41698011046a108c4e58d63105236bc12d8647002900864e18787002208b400289cb029606240b381970322064c01089c90972001c69884e308022d8c27b87f518320aa40138c570b260b4c10a884f0b2e358c4e38cdf004609c401789c70022213c42d859b0b2e16840a48297006d00be30b8001007a01d440240218f0e272c2d081e9109e216c041808b032e06ec0ab865d138e245c39780208053081c3be8042802b009c62b8d6306fe0fd404383c68023271c00889c50fd2055c00a81010dad005601789c7028a004448b877b062e07cc4e287e9026a01040cb886f019603ec000873b0ee6) (q (ReplayFast.packedGroup 6 0x315c004804f1392272c041808b0f0e20ac3d487430e32197412685f311ee06cc10580131a86201413b83dd003e077200ac1010f89004e4e18003004e001c17f822d05260e844e240118006270c00389cb0f0e009c21f8056801f00244e4800d8006270c013822d00ee03fc00389cb0f0e061c03384710dbe1e52005c0031386001c4e580270f0e168432e800100ad002600189c30012009c003822d05260eaa004c0031386001c0138787045a061c1348293138a110c2a087de800f270c001800b004e061c11681bb13960c6c00885a101520554004885d03fa0ea4447888d1392003c00680130006003c0dd86f10d461a9c35481c5038e072415c80af0f420a4414782890e3a239c05686df11660e3410484f30b8a1f6c0034013815e0e4a007c003138606ec0c3822d039602bc1c9400d8006270c013800b139600442d0800910ba22344e489c5047a19c411683ad09a2003c05580b1025a052c22e887f001a000c0c3828506da0dac0eb400d801a049c0dd8187025602bc0e48392801f00543d040099386000c0058027001e272c18d80110b4205541e18d431ac630645b184f7014e3684116806118ae0ca405a8d310026272467b8009138a2f9411e83ad0296003422e838f09a203b402781270b2614743ae8bd30dca078431988050ece006c4e18003002627240138009138a00cc0088019087e022400789cb08ba002c2d081550652003411683ad09a208f40a5812703a61ccc2f983a905ca21842188505002a080c3d4401b8ff20a3c12f40199386000c01380110016272c2d081550652004c4e48009138a0034019845d045a0eb4268823d0296049c2f982890ff202bc1d488610a0a005441282cc801300244e34013804e272c00580110b42055419480190026270c001822d138a08f41d6814b001a1174268812703a60ba439940199386000c00885a113961dbc05480ab0026006400189c3004e272c009831b16c62f941c78c1900c2315c00d81e117a61b9200dc0031386009c008800b0b42003c4e5831b085236bc6d08d6302aa02d46988c5718322d8c27b80a7071e161c076859319ea18cc3074019897e270c0018027045a27141d684d1001a052c11e8077030e1e0c34a832b010205e423c8031059a093c06f80eb0cf900564e18003138a052c11e822d030e086c03b818b01d2056400c875f071207640e3886506f9004e00489c68023270c0018027045a272c3d889c5002200244e340119386000c0138187045a01dc4e58223038a06dc0c587a0801f270c0018077030e08b424c81c51396000c4e18027045a01dc07f800b030e088c2d080ab015210fc2578273084e27243b7885f0c25002e00189c30376009c00580b5139608b40c3807701c6019c07880fd06520acc4e3877d0eee106c08081691392095c0c780bb013a05343af879d0be607140e581c9001e0e0c125816f07120a2413482b9044a0eec26881df03fe113413d812700960b8a007c9c3015614ba005c9c70efa1dec003c1bb001500164e18003045a061c10d8241046e08c425585428007272c4e389c3004a368401180770022001c0138c571ac630640028b6309ee029c11681bb00521e1c0458083004200bc4e48cf717a6245c13a804f002a000c00980ab0562011c297814f003a20e40f48cdf0ee603dc3208d31041a0ea403d83c3001e19a4272846a801f118c1688d4306d215fc0b0835b034a003c10840139386000c0178cf7004e315c60c800516c613dc0538029004227245e982750d0e164c00a8629009e00440a58787002600940118077043e1e0c12b8191028e006c265875f0be6337c32080dd1386245c6d08077045a06ec057816d022634c401581390efe04f42c880c30441000e00a8c19000a2d8c27b80a7005e009c62b802113922f4c13a804f122e33dc0128023015e00b439183250006190466f40039386009c62b8c19000a2d8c27b80a704ea1a1c2c986291b4201dc6b1822d185a037413b8635100a000c698825b05e21dfc372809d10022f92016c9c3005e33dc0138c57183200145b184f7014e00845e982750d0e164c00a8629009e009401180771ac630b466f864101ba09dc31a88050a2a000c69885e505e20ec4372802d17c900565e98b530029000e00181bb10de194c4388044805f270c0148021006a245c6b180251b42000c0028007115a008c0138c5718322d8c154859309ee1fd41698787005e108c138875d1a621ddc446815d08de01dc1168cdf0aee00dc4e1800516a6009c62b82a517ca1c342a083850fd2055c171872f02bd00de16c84810c6a096c3b382bb07f202bc3ac85e506ea1c8c1c88325069e0c8c01b80ab0602224c0f4811b00c500de4e18005111a009c008814b0f0e004c041808b000e087c30b814709961e940d140359ac600946d08003000a001c4568023004e315c60c8b630552164c27b87f505a600bc21182710eba34c401b89c3004e315c60c8c2d000a2d8c5a982a90b2613dc3fa82d30a9633d40018007053621b44568d31004200a4041808b0f0e00946d080770022052c6b1822d0afe175c33c8be5046a18a401c80290f0e001400880070006020c045829b10da15fc0a581b90076270c008822d006900ee3b580f70eee06ec388879900da0efc08a81d109d2247c4ec4039874e0894055861708ca20a41528daf0109) (ReplayFast.packedGroup 3 0x2d8c11682931832315c0ca8641138a271c3f4806700220c8c00089cb1392358c0078da10ade0e3c07685930fd6013c041808b0852004c391873b0e1234c46d7847304b6183c6858d0d05f615fc3f682010029004e00189c3004e08b40c3800f138e245c03b816d015e337c0048cf7000e0bfc5b182931832315c0ca8641138a1fa403380110002358c1e18da10ade0e3c07685930fd6013c041808b0f0e048c0de832504ce0bd42908019018603dc3b980bb02fe34c40d1865d049a118c47a82d10416004c6a140198006270c48b80af064a009c116818700ee05b400382ff052627143f480011b4230642b78b63071e))) (q (ReplayFast.packedGroup 2 0x36840138c57183208b4003856f05fe2d8c1c780ed0b26002467b8cdf0fd6271c02789c913961e1c0c380671ac6000412b801702a2084c00580591b5e001421480110c82096c4408d311112172c05c876c8023270c0018027045a001c17f8b630526306462b81948003270c0018cdf001233dc013800705fe) (q (ReplayFast.packedGroup 1 0x1c1168293138a271c3f4800500ee1e1c0c389cb0012272400082af00b206ec0e2875f0d6e062c33f810106050016004800d1391000600189c3001e) (ReplayFast.packedGroup 0 0x2bc00189c3004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800000000902000900000000004000004a010000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800000000902000900000000004000004a010000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800000000902000900000000004000004a010000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 76, 85, 87, 90, 114, 156, 159, 173, 180, 183, 219, 229, 231, 234] 0x4a00800000000902000900000000004000004a010000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
