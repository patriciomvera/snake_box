import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16a2cc4a835)) (.fork (leaf 0xe214426811) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de33c4784f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b21642b819) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13625449883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e61d439863) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722d44c839)) (.fork (leaf 0xb215c29847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13224444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b42682d) (leaf 0x133836))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d232462889)) (.fork (leaf 0xbe16c2781f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x85)) (.fork (leaf 0x1b22e44c889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb9d6c236)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1a61cc2b853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d638c658ab)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61b43584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21742d84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb1d5c2b6)) (leaf 0x1de2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc5582b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1a2334658c5)) (.fork (leaf 0xe619c31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4d897) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021e43a859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea2d44a835)) (.fork (leaf 0xe615429843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021f43d85d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf616c1d81b)) (.fork (leaf 0x16629c51883) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x118a2f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc558a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ae15c29847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23bc678af)) (.fork (leaf 0x15626c45883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3646b857)) (.fork (leaf 0x1de1bc35867) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842c821) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x73066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d88a)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1642a845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x20220438841) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61ac2582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1742681d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb5d64234)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1b21642b855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e27c4780f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c434831) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2c45688d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc33863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc658523e)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xae15429813) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239454869)) (.fork (leaf 0x10117b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21c434867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x340380600a113826048020) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xb215c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1da3946686d)) (.fork (leaf 0x19226444809) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x5602c)) (.fork (leaf 0x17627c4d88b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023846e8a1)) (.fork (leaf 0xfe1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbcd722e2)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea15429845) (leaf 0x123816))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043f841) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ca354628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x10ea1b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11a804)) (leaf 0x15e29c4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c437831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x19a3144684d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc53897)) (.fork (leaf 0xb615c29813) (leaf 0x122814))) (.fork (.fork (leaf 0x107131) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac728e3)) (leaf 0x1de2fc588af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee15c23817) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x114a27)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc558a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d633c6588b)) (.fork (leaf 0xd619c31843) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4d88f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1aa1d42a845) (leaf 0x124818))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18622c41803) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a453889) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1131c7)) (.fork (leaf 0xc217c2781f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023e470881)) (.fork (leaf 0x1b22644b889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d439835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21642b849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16224446889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1181d9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1da2c45682d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc7d8830e)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2e45a835)) (.fork (leaf 0xae15429843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a472869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xe21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f821) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1b61742d853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16625c49883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61dc39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ae1642b853) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19224444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b42682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe15c2781f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x87)) (.fork (leaf 0x17627c4d893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe616c29813) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d632c5586b)) (.fork (leaf 0x2022043f879) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x106605262))) (.fork (.fork (leaf 0x10613f) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa334628c3)) (.fork (leaf 0xba16c2a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb2d5e2ba)) (leaf 0x1de2fc578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c437869) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3346584d)) (.fork (leaf 0xe61ac31843) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e42c839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc59837)) (.fork (leaf 0xb615c29843) (leaf 0xced96242))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x1c62ac51883) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045e8a1)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xee17c2b817) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbfd782ee)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822e45b839)) (.fork (leaf 0x1aa1d42c855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba35462855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xba15426845)) (.fork (leaf 0x16e2bc53827) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c4a889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642b819) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61dc3a873) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2c45682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c6388f)) (.fork (leaf 0xee1bc33847) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc758723e)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2d44a835)) (.fork (leaf 0xe616c2a853) (leaf 0x121892))) (.fork (.fork (leaf 0x820c416811) (leaf 0x10e1e9)) (.fork (leaf 0x104a07) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15629451883) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2644a893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be36c678cb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c63857)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x103145) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842f821) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0xee1cc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbdd742e6)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1aa1d42a853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043e841) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1742a84d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb4d62234)) (leaf 0x1de2fc5782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21642b855) (leaf 0x12781e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235464859)) (.fork (leaf 0x1021c436831) (leaf 0x13583a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1a433863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe615c29843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021fc3783f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x10d1f7)) (.fork (leaf 0x13e2644b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61cc31833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb0d5a2b2)) (leaf 0x1de2c45788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2344580d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc5588b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2844f81f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac71863)) (.fork (leaf 0x106a0b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822e45a839)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18624c41803) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xa213c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232463889)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20238460881)) (.fork (leaf 0x1b22644a889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21642b819) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16228448889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61d439853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2b44682d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x120810)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea2d459835)) (.fork (leaf 0xb615c2a853) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c234448851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16625449883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xb215c29817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15224444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b42682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d236464889)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba56d236)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe616c29843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d638c6586b)) (.fork (leaf 0x2022043f87d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10113f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca324628c3)) (.fork (leaf 0xba16c2a84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb255d2b8)) (leaf 0x15e2ac4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3cc69873)) (.fork (leaf 0x10e18d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1c61cc33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12620c09803)) (.fork (leaf 0x13e26c4781f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e434839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f23c)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe615429813) (leaf 0xce595242))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021f43a86d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x1662ac51883) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045e8b1)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa25449815) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc5588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ae15c29817) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1962ac45883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xae12423843) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d633c658c3)) (.fork (leaf 0x10218428821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbf57723a)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1aa1642a845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x20220430841) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae324638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023fc7b8df)) (.fork (leaf 0x117197) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x10f1bd)) (.fork (leaf 0xc21642b849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b23544c859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2f4588ad) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xde19c31827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xda1341680d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc6d8623e)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2d452835)) (.fork (leaf 0xb615429843) (leaf 0x121812))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x102a03) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1101a1) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1b617c2d853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xbe15c29817) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x102145) (leaf 0xf61cc2d853)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d636c668cb)) (.fork (leaf 0x10aa13) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x5b036)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc33857) (leaf 0x125e44486))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbd5732e4)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa15429845) (leaf 0x123896))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043e879) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea35469855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b452825) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21742681d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x105139) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb4561234)) (leaf 0x1de2bc5382f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xb215c2a849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e634c59873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021c436869) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3746684d)) (.fork (leaf 0x101163) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1322240c809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1a616c2b853) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021fc3b83f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b435863) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18e31461883)) (.fork (leaf 0x1b616c2581b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x10f195) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1ea3cc728e3)) (leaf 0x17e2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d636c658c3)) (.fork (leaf 0xd619c31823) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f89b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1aa15422815) (leaf 0x124898))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14624c41803) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a452889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b232463889)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c470881)) (.fork (leaf 0x1422644a889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d42a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb8569236)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b21642b849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2b45282d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e31c4784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc8589310)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2d452895)) (.fork (leaf 0xe615c2a853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239464869)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x10e1d1)) (.fork (leaf 0xe21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f821) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b61742d84b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16626c49883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ae17c2c857) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da394668ad)) (.fork (leaf 0x15226444809) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4d893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1dc39857) (leaf 0x125643484))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbc5712e0)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa1742a853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043f861) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10813f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb355f2bc)) (leaf 0x1de2bc5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2444788b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c437851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec558a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba3346284d)) (.fork (leaf 0xe61ac31823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4781f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2dc59897)) (.fork (leaf 0xe616c2b853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635469853)) (.fork (leaf 0x104169) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x15a29416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x202304588a1)) (.fork (leaf 0x1b616c2981b) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2c4578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ae17c2b817) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3ac5786f)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x134838))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b45588b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe61ac33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d897) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc05792f0)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0x1aa1742a845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14622c41803) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a453889) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xc217c2b81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x2023fc70881)) (.fork (leaf 0x1422644b889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11b806)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21842c857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224446889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1141d9)) (.fork (leaf 0xee1d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622b44682d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be33c6384f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758730c)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea2f45a835)) (.fork (leaf 0xb615429813) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1131e9)) (.fork (leaf 0x1021f43d86d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16629451883) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf617c2d81b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61cc31853) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xae14c23817) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e23bc758af)) (.fork (leaf 0x19623445883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10c145) (leaf 0xde1ac33863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842e851) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x72064)) (.fork (leaf 0x17627c4d81b) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x11d80a)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1aa15429815) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c861) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ac3182b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca35462845)) (.fork (leaf 0xba1542681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4b817) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb5563234)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xb215c2a819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c434851) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da394568a5)) (.fork (leaf 0x1622b45288d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3344684d)) (.fork (leaf 0xde1a433827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11f88e)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xe615c29813) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c632c61883)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2644b893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61cc29833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb155b2b4)) (leaf 0x1622bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2b44888d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xe619c31843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1021e43a869) (leaf 0x13c848))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e88c)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722d454839)) (.fork (leaf 0xbe1642b853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x18628c41803) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x5)) (.fork (leaf 0x1b22844c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21dc39867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb956b236)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21e42c857) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x12e25449883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120890)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13da29fca8314dd14ce56682e504520b52298c21b05b114be16c8b2f05a514b6237846b065914a623685c308bd148e2e685a08a3b257428e4521934e268456f451f855224fc28ec961065d146e2e6809b04ed145e08f812106591456485890f065513d62d084dd883e107419444d385022c6c13e440f82da207404d85d904ed0aa649d82a9127d102e207840b0651134656384af010603ca267c5cd15a113361f283eb0659132e7be8f8c86e70dcc6de44bf86e636ea25cc3731b7112ce1b98db689470dcc6da41b38366333a24dc1b3199912660d98cca892306cc664448f8366331a1b5c36b198112361b58cbe89170dac65e448786d632ea242c36b19710db61b68ca288b30db4650445586da327a227c36d193911261b68c9a886f0e64621443187323102214c399187d10961cc8c3c884306c46104385870a304220dc385181d0e2e1c58c0287370e2c600437197e60e6c1b88be4881b0e6c5f04349957e0d221e8c8af159d0f365c6899887631eec5b087b8875f1b3442e43ad88320ca21d4c54d074f0d8c1eb438f800e21b441e889886f31bfc3808ade80ab015402888870dd50dde19a8691122a1a2a1b9cdb1000236ca1b7c9d913b60caa1b6cc97066e32621b5ccb5196e05b60b68ad086d3329458b8ca6832f334466981968367330c19d8cc481ff03fc636400b801631f4636836900160dd41cc8c7d036630cc6218c55001631fc62e8c6686d3311c5878c48836731b46148b031855002e1d381b3073231141ba8c37071e309c1c28c1706da0dac1b7837306ee0da40058f8b1f122e9a005c00b17690da61b48bc286ef0ddc5e6437386e62f6a1b7c36f17d50dae1b58bfa86db0de460441b387320dd40d883850716316462d8c49188630cc61a8c2b1846304460183a906e20db45f18be517be2f4c0d98bd087532fcc36f8bee874f3174635439b87362f3c1988bd087370db45e9439998720ce461d437583620e3c61241b187320e6c1ba837106da2fd45fb8bef17c62f945ef8bd303622f421cdc38b18090e661c28c12871f0e3c1c58379180d0e3e1c28c1487172ff40018bfe870b302c19a8c0c86f30dac1ba8bf886d70dbc1b58be886df0dcc1b78bd886e70ddc1b98bca86ef0ddc1bc8f891f0e2e921bcc00b17650dde1b48bc086eb0dac1b88be686d70dbc1b58bd686df0dcc1b78bc886e70dcc1ba8f871f0a2e8a1bac00b17610dce1b48bbe86e30dac1b68bd486d70dbc1b58bc686df0dbc1b88f851f062e821b8c00b175d0dbe1b48bbc86db0dac5e2836d06de3e047bf8b9c86df002c5d5436d86d22ee21b5c36b06da3e0c7c08b9e86db002c5d6436b97760da65618bb680172afc5d4400980122d6c005436780122d64005434f80122d5c005434d80122d54005433d80122d34005400780122ccc0054005800a2bbc003433b800a2bb40034339800a2bac0034003800a2ba4003400180022b9c001433780022b94001433580022b8c001433180022b84001432f958a2b0456d432d95862afc56c432b95822b1456b4329957e2b0c56a432780162af4004432580162aec00443239566002a190cab100150bbe556800a85d32a9400542e79542002a162ca9f00150b0652d800a856b272400542b3938e002a158c8c3000d0aae4608006855322fc00342a1913e000a13ac895001509ae449800a84d31cfc00342578e76001a12ac737000d094e38b8002849b1c4c00142498e22000a123c70f00050916386800284871afc003423d8d7a001a11dc6bb000d08de35c800684571adc00342198d6a001a10bc689000507de343800283e31a1400141ed8d06000a0f1c67f0005078633e800683bb19ec00341cb8cea001a0ddc673000d06ce32680028363192c00141af800e192400241ad800e191c00241ab800e190400241a3800618fc000419d800618f40004181800618ec000417f800618dc000417d800618d4000417b801218cc0054179801218c40054177801218b40054175801218a400541738c2e00220b8c613001105be3088008829b183c004414b8bca00220a4c5e30011051e2f08008828b15bc00441438ada00220a0c56b001104fe2b48008827b159c004412b8ac6002208bc4d30011044e268800882230de4002410f86ee0012086c3750009042e1b9800482130dc4002410786de0012082c36b0009040e1b3800482030cf400040e386760002070c3390001037e19a800081bb0cbc00440db865a002206cc32b001103560c08004817b05fc00240bb82fa001205cc17b000902de0bc8004816b05dc00240b382ea0012058c173000902be0b88004815b05bc00240ab82960002054c1470001029e0a18000814b02f400240858176001203fc0b9000901e605b800480ef02d4002407581660012039c0b1000901c6057800480db02b4002406b81560012034c0790001019e03b800080cb01d4000406380e60002030c0710001017e036800480bb01ac002405b80d2001202cc067000900ce03280048063018c002402f80c20012016c05f000900ae02e8004805300c4000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x4335409b866a030404d807a8c6b0a1c0ac86350c65194602186508c770d141e8863b127914065688a5706c614022efc3370bbd1e2619a809f00f50bbe19a82ee8c3f057c30f478780122ad23c2cacd05ca14c23c1c7cb0416320c64086fd0dae04c456347818da61f941bb477d80f201ac22f45a980da021422f42d5959a0b4459082d483ab074c58a81d48b4b2b4c2d48b4b0b4916ae56985ab165e169205fc339017d1de62d48ad28b43168456944f789ee2b4230ac9f3159d0d9e1b386148eef03dc563477390ae2b323b8c85315990cfe000833e8edf0cf44e5414f866e053a26ac33d09a91db619a807a81e303c456340fb81f62b1a079c0f3158d03d607a8ac681f303e4563476b866200d21bdc00506f513e627c8ad08ed3140456844ff89fe2b4227ec4fd15a1060e19d818280df000c0374719866e1c62199c00706651d5e4fa8ace8eab27dc567475193f22b3a3a7c367155d1d365398ad28e97002455a474194da2b4a39fc85915991cf64f78ace8e7729d4569473994e22b4a39bca6f15a5168e2d18ad28e6b0b5456642d785ae2b32297c52f15991cae19a868a8e032154566462190a22b3222ac0090c410e2e282850b15b9032622a80c9191632346418c8118ba2b1c0938c6d18e231841c58429988e1b4462440c9885231b43808ac718ba31841c58c4701923122392c21b0e2f0c3c16d439787220e5c194471595a21754568816b06d51c4e68287c51a0d1c464b3896f15bd1c3e02e832c8d0b1a145f84429885231d22dcc5b91ea11c362dc8f4e8e0310a463b46778cee3072339c67318591bfe021805f076d1ba67958f2d0ab62b42373c5570a922b72372c8ad12850fb671183ed1c491b866ab88331ab11b7e73889631ce51b761da8107076d1b5e3e98213065e001419646c39b2e0c4c6ca46c19aca359c6ab8d591a962cc46a146bf958e03cc58380f08d7b220442846bb8d9a214235cc3630a011ade1de8af107711ad651f866289830dfc26086488d6714844cc46b192be256c56f45238a462b4a357c6970d372b1c07d8af101ed1a6605085d504ed1a26142827e8d0f2b340ca82e305ad16163a7875706550c4e4428acd062513ee56682eb05a111b635686ea88631614569442182b618421fcc15b05ea07421ccc66f0ce20f721bac7670ed20caa1b6c4fb15a10dae2ac864686d31d8c3ad832a83672454488832a836311b42348adc81ff388c1fc8e2480170da434381b306d60e14659836d0862108400581b106ea0e646498c81192a311c62e80ff188e320460c80e5158d03fe6108c3501fe312464186d7185503fe6218c311882315c63380ff18f110862108c5118ba3192218cc5d0862319c63d800b19291a1e0cb8cdc86d333c4677868706d23382343c385195e123424d8459832e336a1c2c4590d0e10a463d8385086231a2343cc91085231d46368c8f19062c4c6404429870a3174632438b86e231321c2c3710842314a1b8c4290d0e1a241c2838b0d0a0dc2344c677183d1a1e3398c2e8d0b2fbc3388bec8d07368c0038da48d03377c0028de08cff37b446f467d9d56131c756467b9e42151479145b9959e3d342dc8f4a8cf33db41b38f6e886f3dd40048f768863108462b84370ce60dd46194421886219e433b84208cf319cc618467798322b1c0478c1a832f33440cb8acd0ed6334a1b2cdd315a20d946e84675810e2b1a153cd57054e3562339cc29014630aa335c35d07220cfa333c8ab12851996096832c8cc728bc5c7466182da028c40d82768cbf3c042848f028cbb2b3c4fa8b8713ed08de11b82430dd9196e10a8adc84ab1ec412a87b48523221c39987b0851f09fc13b8099065a0a441478adc8cb3175432986578c3a195604c832c8ca7058c30f46518426073a1d6c4150759193e2dc8ace8b4f169c569464d8d9a192e44086ea8c931334196804b0abd041622d810508c1133e0b684cf15a2191e1b184f68c8b065429e81d28c87273c4e8832a8c83131431fc05107ad16e654085b915a518f610e821f065118ee53e8ace8c7314dc29c8adc8c6f2b74185828504f918d657e82628c670a1c0ac82648c6316ec14582608c5f05a413b42ef843e01ea15ac2b504ea0bbc56f44e78196033c19444e589ce1394194462d898e0f82315c8ad134a244c314ca7d12750526002814b02920dea313c93f170e2502115c6ef04561baa312c4cd076d188e4f88ace8c3f0a1c13f461d84ee09f4058861b85120cb230cc08d01e5185e4b68973065d184e26683de8c23097c57c82628c1f2b3418a860d830e14ba2fec77903aa2c7c0e745f386b611ec22e4561924e15822f8c8c7065517be3dc8b5f0f6d179e6858d208bcb355c1468d588bc707b4123832a85a30b4456645e18ab20f722efc7210e310d3679a834d1e6d177659682d08bb308dc2b244719ce211c473945d3880e16922e8ce471cb116be75c833d1d7516267ab85888b33135c2d0458d968e16a22b7c56f1ec116262b78f5e8b0b16ac59585a08aef1bc45af86f28aeb1d4c51745738b6e15c611085a68adf3d6c1a78f5c8adb1ff43fd832a8ad71fe43fb832a8ad31d4c5174567951a2a4c56f456585620cba169c2d315990b3e1678acc8ac7220442a4561924a0caa2afc3df16720f6a2aec34f0bcd0b6616c8acc8aa31694569454b87060df4194454782d6) (ReplayFast.packedGroup 6 0x89411383289253025405f49259a0a1f2c68349238a2e03d211bc237127d2476348832a8d2f1a5c079491b9906320448cc131026e0cb2488c71906551c6e195871b0e311db67348e7e80fb01f43b6490b9b7e0f446e0489380a6224a307cacd05d6183a3a3c7430e8e0caa483cd351a952416348872a92032704356866f0dd523fe31182570ea123f656682cf163e1cd247dc6f516ca1bba47cc6a90e5523de3b284fa91eb19a43da81e10ddd0b8656682e106061cd2479c8bd08b523c62d085ce91df0334068832891db14f402283b491d709ec58c827c91d30334068888a914308d4450474590c61d1442e48e7834e06a41d648e595a6173c21848d9827604e456e48d38ec2065431047738c422dd43b948c58486189a461c28702be226a460c75d0eb20caa45fc191065122f605180a10dd522ee25e80c7093d18f6194863d115d22e64ee8ad309c7138c56848b78626028c37548b5939a10c42e58ad0916705540b3814e91632b1c066888e883310640668866915f05540c2814e914f0a24452c09904f50aae3aa82ab0c45228e431875310b92286069886c913f1a74345489d83fe010c0ea489b84fe2c141404619958e0bd430c489986120c7456e489781461aa422f4895868a0cfa449c03901a206243b5489186c20cfa2b9c57315a5223e56382f5010203ca0c6c187031a1882180c2eb06021dca445c4e109be0ca2442c1fb03fe0cb243bc87910c20eba43ac8e711d6188a436c30d05d6061c16d4867813e0bbe04082ee8d6b1d4c35a485b85ea05540e8485995a629f44e68736834b00ec0d2876a90af1b14395485593aa275c195485393522694563853d008a0eda428ce7f1d0211c47328e491ca1213e4d2893a8e7f2b343a288630e7d213656885d502d213da425cedb1ded203676d8ef089733b3475084b8900b39dc74548019c9a399a3ffce4d1cc11fd67148e3e8fb337fc70946839bfe386233fc6830cfd1f5e6ae8d728fa335746bc47c98c6e351a3e3cd311a8d1efe6988d4c890b12146904083810633f23d9cce519f91b0e0418cf68d03339467b44a389161ffc73c448b89161fd4731448b89161f64727448b884a1f5c720442586ca1b0c715436586ca1a0470a436586ca109424584a31b8d0d961b28e00884b1ecc21287d11b151ece3d587c91ae91eae38587c71abd1c2e31b87bf1a9118de31b87b31a6518de24287ab1a45123e59585b50b6218da242c197091e34320cbc083090a33e2041c449032e339a01ac00f001a0cc4028854b006901ee19a80cb010608cc03d46d78f96082c36b467b959a1d7444086c910a119e6555870a8c172aa4506434b8c160d2a1b8c371101910361b88c71081a19ec644444986e2112433c8c728b7320042dc434d869a2012424c8011009211e77f8f10908b3bf478848439dfe3c3a41ecefd1e1d20ee76a8ee890733b5477348379d2e19ca41ace6f1d0920ce7368e84906339bc741482f9cda3a0a416ce471cb520ae70f8e349053388471a48279c4238da412c4b31c150dce6bf8372904736041b948219aaa35a240fcd531ad120666aa8d6a902f34a469e48139a5634fa005c00b1a31203e0058d16901b31c42244371901a0dc4627480d9896318a21bcf65086d126e7b18436891b3d947b444599ec63da2064c0c91a01106e0648cfe801703240058d02870b106c67440c9901a116424d848d01920e14658480d883633b2405c41b19d510de7b384368adf3d642b745b99e9216e2402cf470b711c367a2870c90073d0c386434d9e3e0d32400cf1d06991a1678d86848cfb3c6434246779e2a19da339cea90ce512fe75384be8b5f3a942d7867d1d6516be2d78ec08fff397c3face4b0fb338f43ebce270d873844340c3651bf912ce6e784b28933373424c44919b92124233fcdc509150d96251867f0d02370c1b28dd48d031a046f1467f8cfe37c21b9cd9306e5121e6c88486889f363422746839b121092251c7d109461a0c6c386c31b311a0e3418da68fa335c43e4cd5b0f8f35143dfcd2f0f67347c3d5cd09091f33d4242c19719c51126643840c832f19ec0cb848f090a32a46428448832f065c66a467b98de19e66258c5e87372f7c1cd44cb97ba0e6a21bc4cb086e19e47b94437886e3dea265c4cb0cf619e47b8467b886e3de21a6c34d1e6619ec794434d869a3cf2342c6851e6219ec7934685869a3cea33bc6771e5e19ec7924677869a3ce2339c6730cfa3ada339c5af1d8912fe25f867d1d6912fe2d78ec2897312e433e8eb0897316bc75f44b3896612e41b28ddc89731a046f544b38cfe37e224cc49909660d946ed44b38d0237a224cc67f1bed1246248849906ca376224cc6811bcd124633f8df48917122c24883651bad12463408de4891719fc6f9437386e6122c3618da089171a0c6d74487897e121c3618d9e890f1a0c6d6444f8972113c3618d9c889f1a0c6d54425896610943618d9a884b1a0c6d4441b883612640648cad0915106e0cb8cd8881b10342488487089e32aa206c19719ad0e6e21286730cee106c1cd840d0d09011e0238ac68f53275c39187eb0e311e8674e89a91d351e7e0da81b70176189227acad30b9613d23cdcad30b9e13d2345c3350d1e1a2a349c3350d261a2a3cac9650ccd1e4619a808100f51e3656688810d751ae656885cb0d711e2e2ad8a2e8cd7))) (q (ReplayFast.packedGroup 6 0x2cd656380870d35296e73d85af94b63a3c2d74b1d897e2964771884714b616bc58e8e8e966724dc31049ff93fe3c0a102cd05040a341a03cc079014a098203ac07500fe0982596c02100320c3c30e49698f8225a258fc8df13d20ef249bc7f10fde0caa49ac935126e188a134c269065d24a6010801f0032186c4944afb81462bea4f9c021003e246c56348479dae3b7c77d8847109215bc4e28589100627cc33e42f9959a0be458f4b218b2a15f433a825f05112c7e3808b810ee12c7673d8801080e392258bce2316863892402c805097123362268e5c8be323342f84b1395a6168c5a48778962326f437541d783b22bcc0eb4b0f831e064c1944b078e5228fc3114b03821a0cb203bc25d00ee098a580cd4b1ac111265638c5d08911e8677c87a08f0f22343c349298a2e24a230dc2870c352bfe563804505ea03c257dc0bf05112bbe5278a530d61248656985cd04421692355c9210d561caa208c411068a0df40494aed959a0cac2b686d30c412bae1c083a895d32334463832a859f0b5c58482ce95cf0f7459b83da95cb0ca4273876a95c7143c56e4ae19ade0b346b6456385fa0b942b18acc907f355c41f8d5895b70bac0e94ad987722cd41db455d88fe157256bc05900ba03c2108c20d04222b7256ac0c101860ca2565c4ab15b91bfe36e86ff06592b2652c8ee2958b064455c4ac3811a18aa560c1691295153e568854f09ed14462888ad0957f1b54369832a8e7b056c39e4abd952e29da55dc461166e117a0abc1570c292ad655a8ace811f023c5634ab98a7a2ac255bc99d00060cb21e6c999079a18b255ac61516de1d42559c00308f60cb2558c04503a118961c0862482cf059c27b4aaf80822772556c0b906d92aae084810d0d6d2aa613f8aff04f52a9e0aa82f504b92a8e46e8aa28363083410881b0954b2374551c8db0ad92a8602083b695230c4c43e8a9090d721ac0788041158d2a7e020832c8e7f1cfc5664a91814209da091c12306651cfe43e873e95032b4452b4a7b808a15041da48f98d8e23e2539c0f300ea03d2538cd051a0e082c109832c94df1314050845a94db074405a81d28de71bbc5b186f2816f097405b826094d70d1c1de4a6982da0db2533c123024a2b720a9c15302ba053a4c7c40506c2225241bc11106591d16440874488931034224898f18d91e86785867d1005158e36685628dd30cec19745b98dd216e2265c7a1106d12e626587a1097119de37486768b5f1e842d7480b8736202a33fc90b0cfd124648584908f570e6c02387ab1af112664858498904b242c412441b8736106a1c2c39b0709020e023839b010503261cd80c886cb0e6c485804706c91f261cd80470f911c2e1cd80470e15122e023890b0736122a212c0470736242c2128e3e8d87011c1cd86c2890b0e6c0238484832f0e6c023819688930e6c0238448881b0e6c023840c8c6f0e6c02386371a99205e00588169027002c40948498dd221221a6c6e906991a1637486848cfb1ba433e483b899620ea41cc4cb107112fe3d084be8ce71e8474c867294b7132c7684a5989963b4a52bc169029d1e16566830f0f09295619483ad14a30d8422d467b959a19ec440875f06561b143104a4d8336067c19446bd8d7a2b32525c16b04fd292656682d716220b62523c1a703520ca2522c5e51ac9290e51a8a3b15bd20fe420883f065d28e626389b9146f0d8c22d4a3391021d7c42e4a31927a2e1449f4a2d958e12a4515c03b01e528a6189888704f9289e189887d0442134a152cd57054a356250ec47508fa2b72507cac701a60b9434d4a0d87d601041dd4a098f162b4216acacd05ca0b522b8cad30b9e15c24fdcacd031e13ea4fcc15b0e5209924fbc8810f7527d618682d693e73c347768ef493e33c044ce8f0293df2b3418780c50e6927a61f383e915b9279e266835907c1278e046808f1275277656380f515f203e24edc0870512099230ccac7008a12bc30c49d9861a0b624ebc3ed1c61274e2b788030b1227124e5c51315a1015602a876a9393131c4de83d6938f2b3c53e880f9152188a005c39b101e002c67982028017106c00544cb9d8e22e4764439b994a056c65340478736011c26549c59ed610da4e0c6c70d4e1caa4ddc0c5032625e24dac1951363153429a49af958e033c175803901e526b63898ce093572b441b189a38a9a13da4cfc19312e9109e217842701e500de02480370ed50dae1b58ad0933b2824503832e93371b1c35386f48c1f2b34062860e8bc30d8c2f049978efa16a407d499581461ab422f4993898e26e4232498f9906049c640497f86c612ec232497b8d8e1b2c195497980a225d24bbc9cd14ed25d601c876a8f7b1bc40dd86ea8e37292456746fb86560da4396871a81270d7c19f407d812601f237cc6fb0df22b7a11bc219046d1cc63de87310f7525c623c8adc87e70fcc196496f8b9a16b24b4c7bd065d086611d82190dd9103662e840c92cf04cc19949659c5a255e7018e1692ab3c045048f028eef1ddc01980f2840734141018d06929b39c42408e728e370dbc38d494b95a20db459c84fe92933b7c77a49399a0a1f4c68343719a5a34d20dac38519f6343c6888d051a0e1a040da878309960dc2498c3630b96119230bce710c2e39ca497c133065908ce4a1823d127508c61b084f6844f08c41198328844b) (q (ReplayFast.packedGroup 6 0x1c6c053873d156e0db2099c15d0266016c0e981710a822b742ab845482bb0cb4084810d0776237a0a8c15d02a2053a309c8d50c252c5e58b8e0e98772b447a985d71ea9204e6198d2710251b066a886c0987305b42eb894a986f2304440885c986b172c5684c339a36088c68e4a459a86353c5224217842e07b449e4bf59dea39ec5fa4c3180860fac56c4c2f8086189246bcac91df1234646888d7065530b62908942917f066445f4c2b8c6a3082614c7d70cfd01ee04f840900f5309e19484e709ba1e22612c9e907c1308e0248ae69843186c196808b04c92c162318b0508c9307e2968407087922962e788a48527355c1498d58983b34b42f28d351601306e17a89da9833320c64087070e0a2b7a140c61b0501305e2148448982b34dc6a58bda979702845e54c1396e6386a608c5cf080e16dc2a88b530ae5303e1948c0d813e116a605c7e30fca0caa14dc4cd053627a2604c9a51285301e1ab84c307c13016047808d1279251e28e8947129e1ef2601c6031709059e568888b06c6059a600c7670e312e1e0ad8622806700cc02e83b8894312845c346e988f625b43744bff807e00bc0e74bfd86c617545374bfb889e35846bb4bf98b3e165c1684bf7880a0ca25fac5af1dbd2fce22d8b4508b914c656682e30a612fc656389dd01f626a44f1444f94b2113a33fca590cfd121e52c848690472964411437394b20dca1b2ca5906c9109652c842497df2a0c49d4bed8bae172c39d46e98dd20cb25f5c75f11021ed25f4c40506a60cfa5efcad106c61ae405984f690432b3411482e5104116ce1e887510c9e2f7a1b3c5b306cd2f9e26e8550957b131c4c980731605019e48f8abc80c7018c033827680d3018c034845a80e71194039845a97cb172c2eb874c8a7f2b4c489853e969727445a54be3845e107c04e8790938b39447358835099620f4424856f138a1624401867d1e163be45648b5f1cfe21445f0c6df1cb90dc66b286c10dc20dc25efc2290b592f7628889cb06592f6e2f28d60956f272c55b4901910e240239fc5b506cd0fce3ed873e81ff388c71280ff07e521a6430886915bd2f663f38744956f144455b4bd780ea2cd25eac08701f92f4e187827d016209da4d1cad1134615345e8c0b30ed12f3e41d8680979b1aa43754929810e24a25e5c30f04ed268e4d18ad08e8705fc0c087430e421ccc488407785c601da596c0951659153e568816b0a9d2f26145828515b92ab6568816315592f1e3f68376978b05b413f4bc3850e058c5544a098a9a282257ac3e115ea0f723f5c7eb0fda0caa5e0c55900ae0f5a5dfcac705ca2ef6563811f16692eee2588aca97731ccc38c45478a8e2b425dbc55b0a3228ba2a3c5590a8d2c86144808716412ed656989cd170129666c282fd1b05032652c80c9164e33ea064c0c91a252c9e6828d07164e33ca5d9ce3b122e38e2488c85512212ec637e8703065d2ebe10e84db14ad2ca604682f504ba2ca412d402b805e00ac0ec4bad939a2b3a5d5cac705ca29ca5d4c6ad0f790d561aa833e8a8f2b442e68546974f06644bc4ba58d8a1b241954201840207f456e4ba3939a15b453b4ba18026003c568888b0b9a05a41b64b9f865a186c0458b9d80ea01e459d80be972b39a477c8e7f16be2b222eecce10f66343c688820319e61a02169cacd01a60bac56685dd05a52e4e4d4893e972316bc5c7ce7b1cfa1b7c72e87fe971b2b3417284e705a12e2e1318077017613325c4c08d04b92e1e2538adc970b2b3417280d305a12bf61318afd04c92e0648984e2966316f41b34b0d91b623742b54821959a0b4458682d689c729f44ec436b95a2172c271836a9033208440c8d571ab2353c6a18b3096ff180427285a096f72b3c53f862296f3193c53e892096ef004400b83ad06ba12ec22d49d995a61cdc5c1873a83432b340d089d891e71b3c3b8483b98da10a420648398b9e23ca339c673107512463398838889f113c248441b8836344a52cc0c91a2920ee52c883a8967296477244998932242c2598e0c96eb12647044b738932381a25fce95097d156e2ad8ad085fb0bf45634b598c862d625aac01516a906d6214839b036922d645c88b496df1f9c3a98863075d2db62ea809909a6029422f48f992121a4447c478794a61e1a4bcc0c312f123de56883630ab613da478c75f11ed228630188a08fd31f9c56987e911e122ce3f2869110ad0e360c288b2834b0e340d24b43809e2d0a208c4df08212b8e7808f030cbe2b8a167c2cf1599267e067899e8ee71dcc566434987a20d223d9c80b0f652dae20284668ceb1f7c33a4b6991ba236c1954b6789b2136c1944b658fce1cda5b1ca7d15a52d8626b8ad096bf3a4c25f419f833e2d76029876a96b7150c1b34b1f91962b742a08b1e96b30cac1b487330fba2d2a5abc0c5158d2d564458092969f273453e873a969b24345694b4b8e461c62544c30f09a51d3e544874e92df08d44b74b2184522c26172826081f303e458480f0960f2c1c56746758d221aaa265c4cb1071165602884dc8b0f2d2c48b8675164216544cc84c70afa2c5403c8b3b0b0e26e422e836315a12d1e566887d11ba1d7c5994b43818606244ba4b41832e12142f3820319e519d62ca857d16422c5403a89a90cea2bfa59fc53d13d22b6258eced71ca639ac73f8e9316392cee035807104c1) (ReplayFast.packedGroup 6 0x27160f6832a933b1a14157490b9792099245bc94d065a11ee738847b1ce521de2f389ad0945211e7388e73129a2acc30b482d915a24ea40bc669065d200e5e4889a8f971f2c3e9832e8feb05545d745db8bb6173439d414f82aa053a0f0c417086106ee0dd81e10f690b7e56682df06060b5a3f4c03d0ed60f2c1dc466b89ba19aa3b8c8030b11112617e82e30ee110a62148448897330ec4e244a3986610a45a0439b98762c72023cbb3085230cc52c84b91216011c1cd84a31d151f4661d88468f932ecc3fa47ab885230cc3d5473d976620b22e8cbb30ba1020e21480828e1710a461987c88d8710a4619870a89172ecc619842914b2122a322c4290d8512162148c330909065e2148196881b10a420645e79866179a31bcc33085218da31dcc33102d002e619800b1a5234fa2b7cc3b0add162661d85888a9f2ecc72144259866349a1cfcc331a490d965d98e4481b327a41f280d9040e195a164c03d00690b0e25488ec857b30cc5d9842906ca1fd458b8424855f30ec1a689d284af05640eb80bb04c505c65ee83391339050e0b182870ca622dc13d4113848e094c31140a798763b5c4008e8116be2b245c88846805f05a4548400785920b0c2a7802f14ae011416482af159e00bc2d986cf059a0af416180d3018a033c053854f0e7a244c46d88dd0ada273453e8a770baa140c46a88df06c6139c26e898f16aa16b41e883410c76188c3a882b105ce095c00383630226268c5ef87530f15001e003872116d2227c1978003065a1964240887f0d4e264c3de40079572075c0e8814302e20e7c3af8363145e1e2c19082c1187a18b41f086b90d6612d428780068c2701140784007800e2b72017c6cf05920abc16682c301a6032c06780a7159e153c39e891311b623742b689cd14fa29dc2ea850311be0d8c0ad815509ce13744c78b5507a20d043118545147e01145368adb0c7625440178a3f13521914078402f9332131c039832d005e184a31dc3d10c76250c04789a901e11cf627a8169029e055238dc15b0c2a2e6439e46458a8a28f45368adb0a960ed437f80e10ef9153e56780cf0196222c2a78001019e032c4458ad3159e23742b685028a9f139c19b854e8b67151451f8ab08a9f2b4c46e88db0ac215b442c450395a6244c42c446b8baa153a221c72316f50a7614e8adc82971f44227414782da1ec2086cad314fe2d92055cb3d0765029e06780cb05860b34164810d05920b0c06580cf1226029c19b8acf028e222c055414790b21ff45b4410d95a6222c27a888b0155039e26389b908b902ae52b8154814f034c4898acf14fa02ac4e68bed0d9e0d8c46580a701d2039c07280cf01960b0c15e82cd055e0b24273854b028e0004489854b14fa27345f683630ebe28fc3c588dd145e15b45278a5310ee216444584dd0d720cfc4c9810d0b65051e3228147026629b42a2846a828f29f44e6806d00fe09f43f98bb500ce137455d4133865a13341a083ba8227244c5678a7d139a2fb438d410d940a1aca055c2c9059a2d142a683810a6a14f2053c0a70baa04cc07480e70ea6043445c8b45159e28fc35a878b11be232c1b180ab010a035422180a9028d02ae27c80ab0162139c05480e30775043646a810d0a9a029c2ea8363022602a405880d50a05044e164810d059a15341c0853506c6029c06e814b02260f8426186388887044406a832c888321fc3ed88a2821b04340998753014e03740a585d505860af41668acf147e1ad43c588df06c6110408681330ea62b3c51f88db11be23743c586b50baa15b44898363010a21645ef8769015204441ee802d0659110656985a10ef210fc2da84551849051e01683dc821b029c06e814b0baa033c16182bd059a0b2456788d506c6021408989cd15a616843bc84f50b6a10fc0a986e70d7211540888add065a051456b40a9810a017458140a78baa04cc042811301d2039c07280cf05860af416682af05921b3c56789f90ea628fc3f48881014e0abc15e82c30196033c07280e701d204cc4408acf1172222c46e8ad311be232c46d8b6f0ada099458480a90c9e139c39b80e30ac20eec50687430219029e2218265161230240a389cd15a6168427a85b50882054c05384f706da044449786e6821b043432c4c3d89861152604c78b11be232c1b18c088887110c45147e982662b3c51f86cf055e0b3415e82c301ca17544fc808501d2039c5a2854d11be288c46583630fd230261328b090c9e188c3aa83d1077628342668bdd015a140a56bc02d07b11fa63a284438fb61fa422184d283a705ac44d4133826617520aec0bb04c904ce04280e901ce039406780cb05860af416682af05922b3c099815d1172074c3228ad706c611aa0aec2c9055e0b3415e82c30196033c07380e902662b3c04280e502ba0d8c322871b0659074e07480e70a8a28f40e88a6d03a61bfc054810109cd2d1626d84d909cd2b5e1968109021a232c1dd88de88d729b42f9875f176e11ac27c471b8be61c6c0ac81d88e3702bc1b6464595ae00b402d81d30c8a15144e6875f0cc62edc46f8ae68be702f405c81d888d702bc05681d882bb11ac084810d08f629f4489815d0776237a0aec8ad181104ce042811315a6222c2d0877909ea111421f8b45122e1104221864f028e05440998acf115a26944a182330be60cb402d81d303b2)))) (q (q (ReplayFast.packedGroup 6 0x37ec6708385019210944098f130ba63924157833511ba0bd446f875f06c6172c43e8b47126e001c34f81ed12f231bc0aa814f03ae05b43d887b90ce21b5c1ef8087023e0e8c07b41ed95e6150c353869301e61a6c25583a307be19c401687b10dea29a409c8131071607b2157cd430bca31e440f8979107617741cf8d3b148a208c412882b0ba20abc2ac888105ea155c1b18af30a8604ac003899f006e19c41e587b1077a05b4255836d114e2f242f9832d11360c0c1c542af9ada1c046bd8c1d090e35dc5b9844f1c36259471882ae86ef02bc1b642af8a9e0d9472b87d083db17cc19641b591aa2b3410d8acf15a22b1c022855b06ee2b4c0f68765175a0f046fd8d6f159a383c1f68ce1070a156467984a9095e39242f280c9084a204c27189cd1a86237c46d88dd103e1adc0218b9906e60f9432c8d2d104a0c3c69c882b18da353c2e881b51aca0e7c6bd848716e6386c4eb8365055d0f4e687839e83db2b1c02281ed078212a4563837703da2b3c2718c4d107617741cf8c7287830f041da41ed86ee2b4c56885570a920d8c5638acd05c6156c2a18bad159e1d8c3ad885909c629f44e682230bb6237c1e984a901a612ec5c28a49077a0c0c1e58acb12ea319c27988a7099a260c46d8b69092a2e640f684650c6a11fc31343d39c1e0fb46fd8d6f06ee2b3c2718d4319c20e1406488130bca207c1b98825105610945638c4d107617741cf8d3b148a35ec2438b731c3638c41b2873d15a2156c56988df10b22eb43ad87631e7e236c4bd89711dda2fca1bbcad1158e2b3411483770326063c63780150102309a1bbcacd04522b1c5688c7d1c1e0fb46fd8d6f19c20e140648813084a2b1c5688acd0452300c63b8c4d107617741cf8d3b10320dcc412882b1dae2b3c2a185451d0e172c2ab854906c60b8c72e855b1e260034198800f0022033c1c18975171a0b6401b83d507960c0c1de8acb135212ac25785b105162b8c72488db0ba231d436383770a92155c56585cb09da163c2ae83d30c4e1a4412b43778b121b1c13886a708ba0ddc50e847916dd16265228d7b090e2dcc70d8e3106ca3954734883509962414776883d0b1239c423f8e72920b0f4c22d855104ae028c3f6890498fb31e420f808101961e2263dc20b0bf931e64458c6918dd31de114804505c6216c5368c7709ba31bc065807d099a1adc46f4c77819e1fa263ac64306d228ba5d6c545175a28ba607c3ad181d319e2ea8c6918cd0abe566821b1e7e2b4c7768d6f10b23b5c1574c7387da37ec6b78ce1070a032440984251a7620641b988251c1e20ac5228d7b090e2dcc70d8e3106ca1cf4566821b1e7e2b4c7768ad110b23b5c1574a6b87ca29aa157ce870baa350c78988df11ba236c02187eb183a35dc22789650a9e0abc7808f0309de31c64538bdc97e7237c76b8acd043617541b182e31ade3c4c74388db16d21fac19a8c1d1aee113c4b2854f1cae1f441578e491e023c0c5f9863509da144404c8c69131e133419683290092157a271cad3139a138a45ac545145e22d45674c6f8a96317a428cbc904c11f4676b8e5d1cd220d42658acf1ca221447328b5f1dae12e45648f011e0625543e8851318d7211c52d409d883e0272634c15514ad174e2db85d298cf0d8c1d68093181d319636b8d06981b107c6064c6396b2318634887de98bf13745aa832898b738b42a74c59808a2b6a62bc33b17610f061e083b28d3f1a7c3454c5587f62f22629c3850192109469d86c11a6e10a434085e698a30c2419947a180e2029455d45899cba101c2cb8e491e8239544248e690ade39fc2468b5f086e2b243d085888fd30e0c3f44acb93d22b2a627c5b71c9125c626383c7133226a41de43d389ce0114572832907aa01241e583d30fd2119403983bd0a820cb4255897095972b2c1de47df8fbe2702626cacd018a1e1258ac4ab07790dde3ef8376842339c473988b708fe11dc108437b87ca0dea04ec09d08b5097e12f8b1504c1312e2f38d369893179c3e344038806118629684608e1b39c4739894d0dd119de33b870d0b11311e5218a2e8dd325cc3744147828e09ea622c7c71851310e70b8e65188338b461fc54f1ca120b653e882c98770b8c0c381d6986705642664c259a0a341c53883390f950abe72e8e57055d19567328a5a88c3119423083570ca9302653e8a7697db35dc2274bd38bce34dc6a5483788ca01cc41b4bb386ba116a021c04307d60ee25d7c0a117a50abe734883510a2132c5af883d15923be4785867d055d2e6656987eb0a7d2df62e7828e89430dfc25089e907751cfe03984cc85ef0bdc39f4b7b889e25942a743bd877a2bcc1dd4b6f84ae0cb213cc0a117920c2c13c4b65915a29f41194b458a9a2b425a0cf0102e23c0a0d2c2b11285013e02780c303492c76199892f825a24ba335c66b065100d601d80349613105c25480d3093d2c0e17d84b10e7d1c9606282e50e492b5e2d8826095672e943804ab1865622ce35488b28e03220435e8b7d0e012a462d887788f931f643e44a5989520ed214bcd57052e3562441c8830e95122e023848b1cba1b7c40249f99186195a04ac095065904a604b812908ea02fa38cc7330e310c16189827e85bb0c1416e82d690bb21f442e487799e621da4b2ce0f1bf60fb44b249d38eb61ccc5a543a5874a075243bc64510ed) (q (ReplayFast.packedGroup 6 0x2b3456388db058e26a41de83cb133e0ab2163cacd0c062b1c579875b13a22edc3f482ad86522b34040822684cf2b34048826701b22b3430186d115a226e44cc89a910762b3a133cacf0da20b1c156860315a22ce406c855b137226645ab8ac71352237c46d88dd008a0f041de854518ea1aa42bb82670c0615f42c38a6884cf0cfc6018151099a021c09880f081232b4404885930b02137c270855b159a300c1338acd01b22b4427084df0122300c5678a7d0ab623742508ac7175a011446d87e907821fac4bb822712a213c2133c2e305a21d945878bad11be099a033cb0d00cd13c60478b788123024456884df09c213c445c855b159a2b1c1758807008a125448284e70e6a1d940c98a2f0a8a0f0425580810d36036c37385b109ba169a56bc6690f69099e5638bd715ae30cc35b4091959a036456884e109be300c2bd85ed0b1e22e42a48557158e0bac02284a1176e237c3f483c10d6e222c255879101022f240488c3304cd12863b2875b159a300c56382eb008a128429783131372237c46d8b6912f60cd43548ae50ce21baa601c4e7158d209611a82eb164230cc13141678026003c0b34823959a08a4601474383461fdc3a14499904612621b9c37309311cf641188248adf0dcc412448d8ade123222cc56f08b10d961b2873c989f0d9472b442586ca395220dc41b084903260648424890f35f4243439f9a220e7a613c5d715a1089e1138c26957b26e455e4ab395662b325bfcb7f15a51bee3f586fa9823087463446bb8d762b322e9c5d315a51c063808acc88d711ac5684be998222b4a5ecc6cd17b12d1e46d8b4696ab00445aa4b8197022b4a438c2fd10e113a645c84e893a7245463040f78a8603da3eec7dd13a500d606180348e371c6c5674be381822f8a1a1c34317d12ede2a28bb687e70fcc56640d78326035a3e8c7d114ad1fa60c987e88faf313c053467f8fae19fa62bc5af100239ea38bc2350e2d2ca62db8b2895af08bc040825c8137020404d4785990632043c2891a831308846418c81027623645e48ad6830b06240c283288117022c05f43a584ee01c413f43a387460e9260acd61029525fe4bf8c1498ab315430d47ab8cba056c12e444f8f56113a629cacf147a22b43114c3f8c6a16dc5cf4351899a0cb41a883de85af2b34171822905ad2fce1bf8bad03812dee2f387be96f326a4257862691fb2b34187823511f91f5e38585e50fad2dbe23984d4961319b43d84af3937225ec4cc4a69808a0bac36882c71332095c4d488df14b313341dd4a518d5215da2eec5dd073d153e717854e943b29cc19644f38c0613ca38bcb0f0e2d275e3698b688913380c244485d8ebe21724bfc6e11ac125964b28c3e8e7f0d8c39f493f899a0ef2490c6690de9241656688b589be138458784949137029422e483b958e01141e085450a920bac2f68173046a172c2ad88df11ba236c50683bd18c631d41e583e507ce0cd44cf8c5f111605a40c78151051e133415d8a72906b028c51c44298bce10a468348139906320462b891a813b131404e480991ba236c5ac4807808a12c42a183c08fa3056c3aa42c98d2224ea06bc0d705911b863708d428853338421444ed89da19fa3c2c00517611e0e0ec815b0c451d8e58782d08dd3201c404893e8d7721fc35d458989663be2279c4bb06fe2c22276cc490fad138e6fd8e0f07da1f22253c5c10aa1128656680c50f09125656684e709f5122670b8c5a8277320c09d8c8081b30364465447f8bca358223ece711ce611de23b847f15b9078656985cb03c110a62f384a30f063412184c3090d110dde6bd8486836b3c045ee8f0281b303640da8ad311b623742b68859159d0abe24086e881ef17ac25382f681b303dc06c88df03822b1a06cc0d915a203dc0da875f11be37ec6708385019210944098f131d0e235446d88dd1c1e0fb415783771ada11f46a185e5103e0dcc412882b158e10a402285dd076a0e7c2578d3b148a39246bd85d1090e2dcc70d8e3106ca39543c68d43181615b460e8f411aee2dec77687d088fb0ddc46e88db0ebe24dc3c6437786c6237c2e58193031e317c60642af878e1adc56340d995a203dc0da88df0b960d8c2ab804301b2237446d875f126e1e3463b8ac681b3088456382f5008a1adc53683b503aa0f1c26684b10132036423e845c8383011452c41bd91b6125207bc1b50ab6138c2ad80f70eca338456881b5175a2b3c0db8d050a8a28bc45c89cf13a23bb41578377082e22d40b981bd0382172c5798543025608845bc89210ba616c446f8363097625fc5fe84a108b601cc14280a3174a22043808265011e260c4c48489127e1ef41de83eb0dd1138e569875f1759050e5e18142892b26445a343779ada3d042e58dfb070a032421288131e263a1c46a8abf1c1e15641f68cf319f6343c1cf8d3b18a62064411882510562d1c6bd8d43090e08845b985d31c36392471885d106ca39543e8854f12ca113c6bb8c150bce10a434042af84520b2c0c9818f09e907b61ba8643145d03de07b88d4829f172c19484dd14a103de56885cb15e615140da855b06c61d7c51788df11722b1c17a80f70952105c25d83bd00e613340ac85f306ee075a07bc2210ab62b3c0da8ad10ab21d7c2a28a2f13a22da419a88df139e2afc4b88e870aae2b1c77688b9175a3d041f68e0f0b96) (ReplayFast.packedGroup 6 0x13524ffc9ff1e012e760438b9c9807188c2f1893a8b8f171c56e49ab95a2172c4d5445188a211341eb4bf58ce22b9a5f9c2210b9e15425f3c5c718792d5e33880570dd518e625a8638960717340b582769497173452541078206041c3164b019a6a2c045f645398a722c0a5a2c7b30e260f4a597c7210c452c5643f846c9623173c5f34b098e2a135c568416795a2172c0b34acb8206041c57a4ab993ea195a54cc9b30d6527d602689b787d62b9a479c4bb093d0b3616688f28e5f358424342418482092c2a844a78b62129a16fcb7305bd1c76397871d122125e602284a901e925be718836492431514311490b83f6075a480c2f515712226022818f10b51d2e4db8a9911121d2a44fc66f162112367018c42886f123421b45ad8b9e13742d648738da2031448046e18d4e1baa227c14b0dc2113a438c66f045520964408b0890472b340ca82d2900f2dd470d466b89ca19aa3fac97917c60ca2033c5b500cd1f5e0c887f48893112412e449b8c9e29f45894065968a0192161c3890585116622c849a8e13173c606467999062ec464041bb8376248225cc9e3121512865a885a2822f045c56e4489881a1a02199cbb101e90b7e70d82759c621092109c4891ca1030e566818713e9029e2da84b116b5024602284a901e501964658ac7008a019404884a916ae029a060c5b111b1029e563809109520194022855b15a203041e085450ebe28bc45c81e081230194563804501b202445ab89a90735024667083850192002c60b87b315a215646798681073e34ec40c806511aa383c46f83ed158e3a1c0228dfb01b21b7c78980911a86291439e882b014e019456888df158e036406082210ebe01141cd89a907820ef45db83cb1172267c41d879a814f35b41bb8b731c3638c41b280c30aae201c2a487d704420bd470783ed1bf634b460e8bed1c06385c62d8c4f014e07b472440a79dae20c426585e51e82394473580a709c630a43e385e71a0a341c49c821316823bb425c41ed8b6e023413040c38ab6236c46e8c0b073623e44d48c750a8a0f02048c55b00ca2b442ac875f11b6237406c887d126e024406c806515a2030c2ad88dd11b624dc43e8ac705ea237c2a48557100e0114060822903da0364032855b11be2b1c17a88db11ba0114062833283db0e6c35686cd13720ccc4d389a9134215dc3de885d019e032c1e0827510e2222c2a28873152207b433c88d9113e1c22048cb470da21b4c55f89810c3231d432187330f621ee460081cb0e3a27ac4f6851d1285019e2d88a6680cb2b1c2ad82df00ca2cbc4114065818203642ad8ac705be273453e8acd04522b4440385570a92024446f806711b620ec0328b15094101963eb85cd13722374566822905d601145d683b50d6e26a44cc8af30da20b441708acb0b6225bc412841d0fd62d2c587816d00ca09ea16fc0c1159a08a45638ad1100e155c2a480911522237c56582df05c220ec0c980cb18dd2e4664188d919012d5e2ad83c10ebe2eb25a1cb4306512cbe3b28bf2952316fc548468986061a2258ac41d01252b864e887ef0e3a1cbc6004ab3830e0b5a060c527018129a61f283bc92e320045c8469382220d5c22e447f809601ba1ffcd2d1a6a1efc23f42a19cd639fa133cd05041e341a060c8cb04ce1d7c0608ac707fe12a4301804507822edc56782a113a22aca1ffc0c1158e0114133855b01b222cc1cd89a911ba236c1e0854503da2b3a1cdc9b90d9a2662061cacf11ba236c3ee8b59157e19d2060c2670ebe0ffc24e8dfb0d2617946708385019234b469c8d431a9e35941ff8ae106ee2dcc13386cf059a002c40c873d04422b442e688df158e317460b87b3008a036436f8f131d0e2354707855907da386c679882b1dae38c43408365073e30745f68e031c2e316c627883109960e6c0b988df0a92201c3eb82210b9a030c0608aa902d231ba1cdcc6d13721e34214899915461f1c4d48c29076a138c5db88b907351f5e14d8b1517910ffe349822115a217342ad88df158e0bd402281730fae17ac25481c1077a29cc53d89dd175a2edc08b88b907fe2b7406d865309991f5e30c8e491bf633841c280c9001634b469c88190d2617946a18d4f1aca1cf42ad8ad111be2b1c17a8c5d182e1ecc022826701b23c4c74388d51c1e15641f68cf310563b5c34085d1073e30742438b731c3638c421287d7158e2b3c2ad88d5100e152446d88dd0442173446f82f5008a05cc5e18bbd099a0ef41dc84ab0a8a2f240f68aa9066a1b4c0b489710abe014463747d798da26e4366842913321f1c4d4814b076a29cc5068e03175a06d470b8eed1e82316c25c469384ce1a4c16686cf168d1a4e349860303791a4e2ad88df158e0bd4567804504ce036446e88db06650ffe2df85b10b490cce49b89b90d9a1ab44cc89a9076a03cc2a2869318e90a9e103833285372f241ff8c5485330a6c14c89e8853b355c6ac82a705390e6e7a08e53073639ac3eb8550943b319468242679196099a482cbf51e0d20ee0c78c108fd32c3c29744f19e022adc7814267959a2cbc133433f952e25da163c41109a20ca2156cd050f96341a133c267159a17b43018ad10a922ce42ab80d9158e0bac02282ad17420cdc0c7852f0be60c0c46f88db15962bcc28589a9141a2872156c8df159e2b4413380d9055a00540088c6e855b))) (q (q (ReplayFast.packedGroup 6 0x2b4a201c3e507d62e7a0edc0af03b5040625d840281130dfc4e24029820200a4194405f8262022407840598056157c02f8058996b1f945b4487990f20eba44fc4d71969210644086cd113d0a5e6838d051aae356414b88410dad30c629e8381186108c61188ad08e8f0d8c27c47198e8e1c62149c297052533061a383ba997f2b34111875f0f1929562ea8a5492d708cc4a1896b065d2f9e568854d09ae1ae2599c87d166516662e58598907f0f441614293907e000c149832c9623033c01d8b108ccb2b343ed8be6822f0884308405d80ba043c3328116997b23544658e0f1bf6304a65dc6ad137221fc36686f097cf2b343a986ba973317e45f3414591b623745cc4117828a045a65ccacd03260b4a3a6c9cd0e9932de0c58900996b14f41c089b099671d0c1954c95811a32523a6ca7f0e9932c6050828096132b4c4898b088f8b14f402286dc87631f141d84bc1898a0d8c5e04caf959e1ca451f82aa995b24f404780f284ff0c4c443827e993f028c356827a93cf279c19644fb959a2c3c27d408b8132022a604cacd0bce2c8c62644a195a612842d3490d921a27346044c0f8baa303a0f0cad309ae17fc0f0431b8636015c0fc45c7834606040ad8911159d17062e085c68d1b1a3434e872a97e72b441b1884c977b086c17289da96bb0d8c3db4b25958e2b545de4a9b972628b61e883b48baf00f453641ad835606b428e890d127906be0d781ad0cf1106e20d8d0501920e146708b251a0d113e56885d71535063643f818c87ff113c1ff4245848e091226dca2d158d121624284da962300445ae4aa995a2058c55480d51295247e5888ad2867f247c19f4bdf993e2b3a5d6cbf315a5129e2538ad2972f2f7c569497992f22b1a053c2fb014d02460488ac695232a445694a578a7a2eb22d0c4e10472295a2c6cad30b1a16823a6cad30e9a2e5c39b4a7594ea2b4a639c08918e508fe20f823f019601f23fcc9270ff1224e1ca88928137087c04d48b3921e22ca336c66d1ce12d165a285dc9957007400c8a7094bf008c00f8a708f6f175422e41eb82da07ac3db485b808a216a314c3d101b100c61f0803107ad04364e6810c8b47088c3278a5f0b450d161e883450c5132a61e889e2971f173456844bf971e12fa653c73f06c60f82652ca85150e2b7a651c5b511312bde2ad8a2e938b13344ce431d863a2b4a4cec3df15ee0f82129c2531389016602c81d892c73c1c79f899c90472b443b48b1b09f91b265668605104519b64b18e728c9719b4364864a8def088c3f38632824f1bac09386f6945b23bc5168328994329f44f74c9f8e5229fc3aa4c9d84360b8c31a4c9b802e004426e85cf08b53266263862d15ee0f7a64bc3d30e2617723b0c1950ec22b325e8cbd109ed325611485b7016d2b0656885cd15811fe63fc89c0991f323c00f8b9c99272b2c1f286b699232b441b189a2991f186c1968611015a2aa21aac34106a932365638041024203d2645c2a514e116be73e85ae88030d1c1df43fd9786192214dc28705120a6c1fe8401065932265e18c87865a1334642c35915e930be29e8019003630ba224cacd0ebe1e321f7c3ef179109160ad8245089130b656f8a050d712e2617a8b88853f0e5c14f46b18d6230b2178c2f104c5307e17a861b173a05643084ba7868e307a59ecba715a52ba64898ae915a5299e2e78a6e87b32cf41ec48d991b2299c3794c7f95a6172c44585aa965f2b3c46e8b690c862cba63ecac7095e29ca63cc9a90c25183656682eb0c1931de194854b16bb29345ae43719a6a29146a883708fd32b3417587e88c272b1c175861298e711bc04b811f017d0ea6338866f0751318e2ea84668e3b05fc38e497f897618de1b1807289b7305c4058cfb07a634dc31b897f07fd136626d84d911dd11ae568836109b211aa621c5d508321f5c52a49ef95a6244c39b491d8146028432646c38e462472227c6c3089d06363ed818c84bf088c3f3825e8bcf2b34172821b13dd0ffe60b880b19f60f4c34085e707fe34b436185e5029526d629e89b48983006400d801d09811c96523872486130e041844ba78b9a1542584cad314fa2c225c0c08101f52ae64618c6515712c2642a873695d3245c4898bf291a3138c3ff48a9817a02cc0fc463998860cb2220c6cd08810c762b6873686132e9c5678ac70e2a22e45c08ad314fa244c39b873b184e1ff43fd88d115d215544fa822311722b3c5d38ad314fa2c245688c6302d6136c26c8ab5114e0c24454856d06620ca404f88eb04ee0a2c143861b063a133463286390d6d31c6606865c98d3027c5814c6587ca3192633c5d1105d2e9e38a84d715a114e62f4853885330f941f5829887eb186c1fa8bc8853f2e9c1944299853e0a62632c35707c117262e484c908a91c1664187051901054e0a98c6186b20cb2584c381161114fe56987e70a7d2c262aa8b090e2a22e46308ad312260f445678a7d156a1cdc39d82230ff61ff461388d113ea318e568836302d631c427c4c618e2a22e45848b81159d2e7630d8b9d0659315630d86109887021c05f4b4f82162d3a61ec04d07b530ce5678a3f139a188a60ec12f026a0cb2606c50f0a122b725a7c10309f12ac65a78ad28ceb1e8419645158da619d2151c51515610a7e151829f06592f7e26b8a90871b08b41c644d595a2172c5ef4125824a) (ReplayFast.packedGroup 6 0x202a206c40d0f6510be216842e8cc71e2c33144858c0a239c479414b890a052a332c0151711191e3b18acc8b8f05fc2e3463d96662b321ffc48507fd187e3fb871c8bbb1d6456645758c8e2b422b7c0a1151115465c28acc8a37007c53a44c98d8e33b2256ca3d198509e66508ad282f712a46694179939a15d20bbc383162105d60bc817b02ee05d413c410d821a2b4a07cc0f9158d1106338831302321bba214c55115a50bb625682ec86f70d5c1bd421d8d4e1fc442b4165843a0592202c66911f50dce6268c6c86d70dfc1d3431b830637ec46542119032084214dc37706e5084667883728307060c46a41f9881a202a0e3c28918e5060e0c18d6d0ade084400581c703f2206469c8d2d182e19942ee42118192305c40542099a8617944fe418383060e14064821103060e14064800b041234b469c88190e7a0dc460b8b448423350c0fc85e50e7a35946a78d3b182e2d12104c9d310122b3a0c1c8df19c2305c40580c9001608440c18cf51a76206439e8a4506e234b43ed8ce110c61b3442e41f99a86002c2f2881e838f002c69d8818830708440e38c17101603240058183041208440fc81c6841334b42f28d3910321cf46b28d4f1a861fcc2818ace83f32f6467041c795a6060e1088ce1182e202c064800b0412071c4058c97061a33540c382eb046a0b6c2f685f919c22b442e6855902d607e4202818318da0a6c3bf877b18ba020c6418c81027604e41b1836b18e213e214dc8dd0d9a1eac46d41f995a20e340b585590b9a2c0c525861f074a028c14d8c3d098e07e4568816b0a36222c26441f98c9a19c41cc81f906b222120e3cd3b10321cf41b88a45088234b20c1c16b0ab2338402b831b038e306c0c18c851109101643187db0d9a2172108cc171016032400582eb19c208246b7856f103234e469d8d2d19ea179410d8187061a207c06182d91a86032c202821b1016338467a82110b2605942a384e684231f8446e8211124e1f7c4088737139a2b3a202cad315a205ac44585470c790fce202889486df145c07e421195a6338446d836f0e3108261c18c170412305c40580c900160e0c0068d6f1ada2c4406b8cf318da33ec64b8d3b10321cf41b886c1148a34b469b82110fb61b34431885c842333843408c5d085108262b7880b0192002c00688191a7634e42f285dd1a5a207c67a8d4316220fca103c211040e082423e4cdd8146053a3acc7590d792e2644588908e0f320c3838c8096b702342db822d154d2d0e5c482f502b20cb428b8cfe81ab035430847d98262047c52847d387a222b416146478b96191a38fcd051a0e32ac3e98b4081170a24237808a88d72b442358cdc8e330cac38f87188e4b1804392454f98b6153c58b87d8902b023405b44c98a8e2d0a17fc4b105fe2d6a22ac4c90aae11522a3cad106be151a331c66311be0e9a0cec2230626205432b417d833a05f40c08acd0ebe2afc599402b85c6063c0aa802a805326e4014403d865200f463b46bb959a24dc35d4a2b958e023425782e514552d8617a863293572d844d54b858c0a2e12318c08d0c6122a63678cd50c41060e2ac84cd053205640fd81611152060a685ce0f07da20aa317c5cd0c5d34263cf81ce9a07056408b411d8242012c08e43f187e20fba1d3c4bb074d34060908cff807e03f241fc2250f2120b64168a7d107d0d161a28ace99fb1ff442b483f907e24ea1c4c0450a7a12a41c486dc99f3042406c439186ba0e441eb4bed97da2b3267bc01d174d33d6679871319c533c61b8837699df12ec55c476385c61d8a5a9c5ff133115462d38b530aa133b6493868c8fdf1fbc6004a75803200845cf487790ee1f1a230c5cf080e1182081c1030659162e45c8c270b1629d2675c38113e920de00b801115a6137c27a482980620cb2221c8370ed10d9e2218ace85db0bb42f6854306cd0e36270838c904f209c4148b171c352ece19484dd1765326e26280a106ba326a674cc170d0125061e889408bd717ac2fb8adc99cf047c04b811c99cb06cc0324bed8ebe1e325edcbdb17d9040e081810908c9338e67d83d28dc32e94370832a8eaf1d5c5674c7d958e01142578c7d0dfd32b64a189a919590dee011801d06f5051e47581469587023c5614cdf86060c4456e4cdd8fae0ca20b3cad10ab2059a501cb69066e104419449fd9a9e3592446c9fd14062b7a034c87b111a2b7a012c3630b9601a40124c4595a22b1c56680cf01962b4c2db8ad3080e31fa055ca3d015511b643b8c448053221c236402589c2222c014802507ad336e1ef88de99b3341468387cf0faa2b7a13bc1f304ed11a625a84691609335e25d8c6499ab2b440038ac695432a8430d4cd39352244c4cc4b31895a2cc25e5c5cf179515a651f85688aeb28fc2ba437b8a5a0d1c1bd4cd189862b72667c339045613345fa4ccd915e216a2ccc59915a521e642f8878912b0d7444a4ccb87a20eea664ccc915a102ae0228545015533260038ac683ff01340ff81f8915f151429e8a2e815702ac661458d95a617342c647ab926e21720b2c165115d10be21787aa839307246704c3d899a156461e89e6998f13341ac83dc998b008c00f8159110a30ea49fc159127d33061f28cc09987151402283b496e3293c51a8a2e938b383c07f882a8eaf1d445b887568f1f1ca43c7414b8e1617940a5474d8e9a)) (q (ReplayFast.packedGroup 6 0x335e1b1803099a70f4c6a54cc996a2255a139c27104e6116a663cad106c6156427c41d3861a074a661cad102d626aa2c6c88b0b1932fe45c89cd07ea2b4265ac30919c132865c3825c992f33841e98d2d167d2c6600c8021114e2c644fc42dd85ba2b32461c30d0436230a642c355065131ce4f984a286fb0d7c1be83dc98e30b8c0c381d89033331c19643958ab2014c1ca83a685e30a14178429d9cca2fdc62042059a5a103469a8197094620645fd820505392ace5598acc954b2b345528bec96371a942bb4095861e086c00f8021165a2c6c04a482586ae1872146cd2d129a11ec146882498d306cc34f4bc78e5e1792473c8e71ca11a2610d86889713273456449739e0e39c4739894d12e613c25bdc3550cb112ce77084b2967f2d245bd89ad09452b2651f8749145d2aee776884495131a0454441fb83f62b4c56789cd02892a7e0228b3e92c71d8c52247879e163b7c77a883312c5170e549878683fb1dc421b41fb8e2a018456682eb030e05dc186852f0196222c56841e983fa07ec0f481e70b862b9a221c6c7178d0c5618a844293931314050811c920b277459a8a9e9183237c2f048b389922ada1bcc379065d19f6789867c901f2b3c4e7880e8cdb2d043368904877f0f9c25583be90df3b5c4a44135836a04d4571474f934e21bc3a7406180c22b3a450c20319c5212638e84368d57275c3558b68908739941f68c408107080c041481f9dbe207a1cfccfb073d20364068f08896712cc77d48339592210a40fcac91df51fb67358e808fc339a441947db9cd23a0231dc63b103d1dce79f88488ee33cfc3b8474d9e8221221a6cf4106991c767a0877087e3023c395425984b22b421a2c01506890c061808acc87b326f41ec433f8fc20cfa1f7c3f107dd199620e86648c3f068c30f416582ca2b32380cb8915a5128e1e984a289931fb426443f386fa0fca0bbc00d02ed0f4e38c871c80fb01f4194408381060f4a030c061007a1d3445081648a8f1744418453f95a2137c2a3440187ca100225bc6cd10fe1dca0cfc9b91799018602284b7007a1d34484816511660e6c1758cc9061a08d45b489a911be03cc19b819f0a2a0184568451595a2222c2a38328896f00f428a88088887131402b8ce686b72b8c09684f08603230435e42db93fe2c441bc89c884b30cb41ad844283ff197c23e8804824b12dc092418d9e023c0c4aa85130f0900f601e86cd0e8a1f8c65a41658ebe1c0201ec53f15a605940c68cd5061a08d4568871502ce31a426f803c831b1b3412c41658d9a14fc569818d18e62b1c16d81ff0b1e107420f8165124d07fe639853f15a62b1c366887f0fb60c041868cd5031a173c568871502ce15641b1816b09be07fc27e8045124e31c44cb809f065a044455d4c738d9a0962638cad102c2316e2f984fc82a313840a847af8a220dea237c09908de2aea2cec8df15cd14fe563871511721f9c29f85930b3a1ebc5f646e190fe1b82436cd4b0e3a21b46254c4f8ab20daa43cc7e710f10a366ac828d1aad305e011802101fd2fde00c801b01fd1d3656987e70e9927267808f0313fe27c450286f880bf017c56343d9898e0f644e4486d94be1e123d7ccd510d91e8e3d187af145d2236446832e85b70c341758cd5046a0b6a5bdcb7b16912fa62a78e50902333ec4084b519a862d425d4ccc905b51f7e62587de8f7f316c3df433f94fe0cfa5b9c80716e51e2e701878a96a3312c5a84a7598962dea34ccd350d311e2e3c58a7485bf0fb416f4b8984422fa25c2cd6f19aa35b25c0cad10b96222c3b44b75922629da0edc15903b513b66a185e509d92dce1f68274960317945804b519a962d262f28bfa968b34b440c45bf8b8a16fc56e4b338dbe39747324701959a1b3438043978a9a0e5a591cb0f17d91dee701877a901719c4405446388ba2d2423145c3899a170c4f4489d811e1a6a341ce050d0513f656884f916a213f2204c40917ed1cf64dc86cd10fe2ea210fc21f0f110b6639e8c4913e62872140cacd05b22c8c39a4095812a0a020c5c18b0a7a2272588cf01140a3c0a31bc5cb0c6d2a2638c8cf519c11f1e67987c694eb09d42128b171c2d28de2a58a2991162fca493c1770651239e62d8c1512ad170e04c85c3052a09f2431c2fd10c60b4244ac3e7096a0f8242bcac705ca2e0238cc71907a60e7c5938ce884b32b343af870084a3094412c80f28dfb1bf4378406180c22c0a1d9c3d10765209e5148146904b30a45388c4890332dec5fd85e490230f4c101447986fe335a239c21b197d0806442847308f20802405c0570f611fde2e58363013918be2e58a36847308e4317475d8eba20923acc3d116a90fde4dc8b5687eb2b4c2e585d2872f0d8c262839687df0fbc1fb861a87df0fbc1fa463f8eb229121cbc3970c7e0ca23efcd430bca1a666a5872e8c432f2c34c83130ebe1882206c40d07a60e7c59384888f8f07e467d839f19ea3384244429b8e3a312c3898ce0842318ec108400b80161d6440c8a4505350d1600883d1068a038449d864f18fd020e0fc8082884b38cc21247bf9c66313a1b2ce3306c91ece5ba88268f172dd470e477f96e6209a3bdcb731c39121e6b184868837106c69c4763883634ea064c0c91a711d660648d3a8017032400544a389461efa39ec4a30f8d1c762518d368e33305c3d94681982e) (ReplayFast.packedGroup 6 0x320c38187050e0e223409b883b0b9a28fc3948749008a24244658a8b01d2203c46f824f046a033c15d84e709ba2dea127c3b311be01144e88a1b15e626a41758ad3046a03cc128824f123e16ac0c9897508a619c441343b395922dc4504865d14a630b2149cce119d22f6c5a8886d1a0a341c52f8925127203145df86d7099a14746268695195a2de40db83b283732b442e68a3f0e92011417588d5119608d4062830f177e14bc0dc81c30782242446588b9139e27445548af3099a237c14943c19412237c6498bc308fe3222149c9a9076d002e6b78a9b03f633cc5698d1718da1f1c0218d43001633842448bdb18ba21b2005c1fb1ade212454d8acf00862b4c68b88d507da31b40fc87c7001633cc5a48a4506ee342c7078e5d1c923a1c38988cb16a22b447768dfb182609d42e88ed70996047462e864482a30bac606817106060a141068966823b39747438c831902063409b8703107a1c345f440e995a20d8c5698235190632040d787050e0e1c0c44684f513f6063c0a885a117422134074891b039a042c1e040439a261b7c5678ad3153608d46a18e49109235bc74381fb19e63174465868115121d8c6fd8a4500160ddc3d9878b0a8e235470783ed12ae31041508ed715a23bb45e9848d1e023c0c38f818d14b6281c28888010526138c614811d03f6235456883631e063c0450389ff1622255446e88cb15161d243948a3f101e237c021874f0e92242454589d113c2190c50d8af311f2268410b806912c214744b48ad680872c1c57b83d10cca010c06580cf09ce222c42640438cca0d8c44a8f031e02143c288865f05d608d466985ed19be14bc32c81c300850476670870b18da031418780a1098a047432c4d19818a2722689ced71ade07ec569884915362b3c68b8c6d03f21f1c0058cf3169229141bb87b31d0e392446a88cb1dda383c6fd83ed16e6255c6894d17818a345223fc51708fd34562e78235061e02845d784c5199209f408e841f0ce9272618789c89a2731041d849bd92be26f42514cd38c8e219e20f8866999303141878c9b0fd113d627a8837032612525f4c76d17d12f4e743854705422f4a607c12108fd2a6e56789d310110ec672e8e49153501be02083eb00960484037888707610a7672e8e491d0e2dcc4ab85d1053a2f4e2658c0e853b3974724876d0fb60a743864675820a19d24d6c909126a266223fc04107d611fa424cad3136a2b42421ce490f1620a42e88848905339243c589571c92210c3ed454f951233cc32289ac87a7153c1e98a5f17a5043e087882897a724943c24b3382d20ca24dec1af143926b666989ad17a50b66679848910ee06bc16c486d90da24945e94871937a21c232ac36308d111c672e84710ca91fb61508b330fd921b6636840d10d9300e1e88c029007086c4014c6b9dae25224dbc04b136d31a649b8c6906551d8e4508762969320443b1495f94ea2d22468c4e312bd01de1148076891b2d7c635428d9c1e39746fd85e51a862fec2468e5d14b616bc14688d098d719cc4374b999066207c5cc4c478eda303e41e8be996be235c5ccc74d14621c7421b46838d062fa2581ccc918810d963608be106c907f646b883303f92bbe2a5881883fb1dcc51881fc807b00f44ab414b8aae2bba01ec1971a86020c5a8814b1ade00f4679488d8e5228fc54588b9159232bc32e8a531119228e4408c0b11452bbe1888b9892e72fcc26e496f8a920fa41f0495f8ffe11662d7894908b219f4402897318d5256e11a830d160516364a48f070a7d15ce4af895b15de311a1f1c9e907c507fe7768ad1129214fc78381ff101914fe422867d12dd0e5656883950a7e059c6074413844217342b984130b193446338814299e30f44597496f8cee16e421b445992de19f42dc84590cee3b5c4064c6b8b7219dc22c4c4b8c862e6a342cf070d092e6e49b8b9a92d722ac4b54bc789462f1a424c4cb16be212259fc8d7146121be2c488450e9a10dc38e886f0cf92a6e2e884cb15190a6e696829a951b399454687ed0036007c5af81b51093235c419834d14622122546ce650fda2d7c46b88450e9a10dc38e8a310cfa25546358948948339943f68b5f11ae2aec3a684590e3a28c433e84f119e22522450c68111422a22408c7c703f2204233ecf0d0cf91a167868684869b3c2c1a64a319e1619f24b7cee11de9212e76f884a8cef3c4c33b474d9e261d323b9cf130ee516e678985b88fc325bc3f0436586ca1f822e8c5d10fc120be4b7882e906325bc41846c186ca20c21e9c3d30d81153e62586c083d3153c72941e583ca07a214dc29b167d080e14d8202938728c454d458d8b1a2b4a4dac601136912de25b8acc8b87270c2e1474f94821d3a332c0110cc9187e0c0861e8537020c14d4a7994f22a3453b474b94a61d2a687c54507711fbe4e887330fdd0d16194834518dd202e0b6880a9a1b012c66d4cff95a22f446534b9b97360caa4dac4d713690e5e56884d70fee326c2a68bf3072d196e6828d0704ce196a67dcad314f22a3439d40958032025254dca9b127932265968c888107020c5444c0f86c612ec60749b5870226d267ac50d19bd33c64a68a5a8eb31d641944b459cba11c43b64203968a080a5cdc7330bbd1d065698b9b0e811e1e776878697372e6c39c46e594fa1b92676c48101cd1e1e2c48ed70f0d))))) (q (q (q (ReplayFast.packedGroup 6 0x1fac0198acf00f62c8c1b1840708d2273453f8be508de0bb4257814b044201141d887e909f60c0c2c9825118ea110c05188970a5210cc58f4033800e2b3c46583b3139a29fc46e88db0fd62dd456882fd0442237c489804505d626e447c8b690df60da43d4816d00be12bc25884ab02f61b4408e8545029625644a889c3195a1a5435783d111560cbc5d880330d6e19a41f283e90dda0c4c5be411d9dda3b5c74383b1000e07ec56788cb1bf623547078d6f18da1f1c67983b312c60ddc60983ed03ba33842448d4318ba21b45ed89570f7e1b7c02f84af1c9231041508b5f11ae12ac258831b10560d9426588db11ba1fac47c836916d21ea40b687230df627345688a7f17ca0bf411088df122631d43aa82ab0f2e19e4683867f09c6200452d89490a7e3c1c780865f0239017e76b8e8707da001c18d88d51c1e20ac1d881fb159e232c6fd8d6f18da1f1c67983b312c60ddc60981dd19c212246a18c5d10da2f6c4ab87bf06ca132c4e688db11ba1fac47c836916e2244c53c86df0b86237c0228a7f1dda06e42a28a11147602ac02f83b718320f4472483eb0d623104193887b054233645af867f11ae138c4008a5b129214fc33686690f9a1ed20dcced71d0e0fb4003831b11aa383c41583b103f62b3c4658dfb1ade31b43e38cf30766258c1bb8c1303ba33842448d4318ba21b45ed89570f7e0d9426588db11ba1fac47c836916d21ea40b68723066e1bec36f89cd14fe2dd45688be505fa088446f8913008a3bb463a83670eaa0aac3cb83d10cf2341c50683bb14f60ed433f83e70a86138c0f482a116be235c149804505d6104427381b914e6164c5ee8c38852739244008a5b129214fc7838f01023b04742878cdf074906c605e81ce82af2b44208807b161e101c2e5846f02960d8c17684af008a0bac2a280ab18b229b41a386ff065a0e0c0d883cf1609017e0038acf14fe0bf456881dd046a237c4dc8411095e011417588cb139a151405583d10526032c36880cf09ce2c3c501888b15822a0402f81568527011417582bb18b229b4149405f8992294402f8ab683bb0ec40038acf119629fc4e68ad105fa1d2446a8a3f0e522b246578b0716e22f7c57b88dd14a60f4446f88db04421fac5f283b316ea0b141e98007159e273451f8bdf07621d2446e88db0fd629fc5ba82c50e9e2b445f282fd04422b245298b71160e32bc39489b911f2244437d816d0f2e1e943d3837911f61bb436889810d4a253c3308c9f065e0c0c188838f0ace0cf43b7844f03ba1e3c2a181c3181a218c2c9894a889f237c1e888e112061ada1e9c44f06c6052c3328a9d112a182c1e984b108fe032c0678a2909cd11fe3f58ad108fe164c17084fb181a0cd437d8a0a88ff23dc280816d0a1e14244888cdf066a1fa21e9c04505d6199453d83b50a8607340e185a1092a139c2c9852f0a02143c66f43798df20de21d9c9d310110b261e882c887632b444da82fd800e2b3c4e68144854739743b687db129a11ec7328a7116050a5e0b18c6084fb0b6c58d89f08473254472e41ad8d6e068e1e88232823b2a0c27881b50d2a25840d6804107d62de4665403d8c0220845f18a468017058c62d4007807a002c56880070c3100f60058ad30ebe2b44366811d0ab6293c52982390302068c3f18c3710be284450d8acf15161c8c5a5875502da00f448489b90d6628141b184fc807b04740fd800b0ebe08e43f18acf16961e5c6838c5d151233cc3ee89631dae232c6fd88df11aa2b44569817f0d9a068c45189b519c233a419b855b1c1e0c6c1f6882b19aa3bb413e8c6d007908e608e855b00162354707831b07da20ac66a8eed15a22b4c0fd8cf305fa33844da88df1196237446d8b691bf60a8c3c089d30146350c62e8a8919d2258c5678ed7052e0c3c11c827c852f31b4436829687070e0c51b42fd80161b343a287e516d1047600588d51c1e0c6c1f6882b19aa07ec44086cd1dda2b443af8ad319e611fc63687c7169204740bf818103461f8c4518c3718ba338417e885f10ca01144da848907a62b3c76b8a8b11be1f744e88b4b1196350c457872d1bf621b414b89091372114c4d48697138615cc4a38882852f39247438e5d007a32ac49c871f052e1c343978c671826132c13a8c46823b07ec23f8c6d0f8e002c46a8e0f06360fb44158cd50d9a3bb45688ad319e615a467082eb008a26d42448acf1dae2a2c46588dd11b62da46fd81b30546302c3c081e313a61a344b18c5d076600f672e8e491d0e1f7c60982750ba20ec42658c41023a00f22b4c00b0d9a1d143f28b6888ff002c569875f046a11fc0bf818103461f8c5678b59169605b45e5447f80161b345698ad1046a035c46e88db16d20a8c605833513a6326c599862088a724241cd43c193a215a21d9c2ad143a0aa44d48a7284fb173c11a830f098a02845d789b704fa319419686750b2a339a0dcc23503710aee02282eb031e064c163429385d631f2128c55b15a20d8c2808bd1109a0e2c196854b06520124572400b80163114128424f97f631cc12742518c32002a127c9bd17f506e6175804509a213ea074c26f0fd1010e3e08ad6801707ec567800b1536010c48488cb18ba2a245458d431ade33cc1758045052621240fd8acf15a21d3c5698a9b0086002c62e8a891ade1c4c5a88cf3037231b432281af1902) (q (ReplayFast.packedGroup 6 0x48a035c48108ba01b403580fc800f001c0868603028a2b3a0fdc5171139043608684f3000d063e19d84cd077a0edc1e8854511fd0436569818f12260434567418f800e0b4c65c818f075a001c069837f095223ca0a2cad3139a05120eec2350a4506c63b88c6b0cf902ae047869a80f72b3c4ea89c680bf0e4c242403394de326c2cb8716800f001c01982eb00be244c5418cd50ebe2b443f386cd11aa28cc43c8865159e2734281897716e22f941b183b30296086c03d84af096226a4255817b11be237446d84c7136626fc4b78adf069e0b9c5dd8cdf0c4e1ba434886af122203745e2407b800e00cc366875f10f21f9c5198865159e244c541897705d6011402f89cd16e20ecc0558ad117ca140c46a88cb17b2335434b8cd505d601145398ad106c61d7c4e68b711226086c0d882eb008a03cc5398ad1084e134421d865500ca0e0c03d41b18362295c5db88df14a6225403d83d1195a24ec173852083632b440a58363008a0bac46f86dd076e0fa41f583e7099a04740b18a6d0b26160415c82ff16f902ae22989a10acd017e56887e7136a140c5674033959e001c17e8033018a035c055815715a21fdc44584c506c6172c68a805f095e244c4d483b1139a235446f880919fe1a442ad8bef159218a20abc5970b3e27ec26e40ab959e055c2a2800700be26a401980d705d612bc48980c505fa2734465833f147e08d418788fd0a5e165c2c98765031e237c46e88db0fd624340ee8ad10b9a05b420783a5065202ac0d841dd8f522bca0abcacf000e237446d87eb05fa088446f805f135200cc06b82eb1226031456889cd121a0c3c47e852f0b2e1d940c78af30f520d9c20787588157037c5aa405f80660bf4568805f0fee332202fcacf1196011402f854511be001c46e88db0fd61b7450a82fd04420bac01980c515a229fc19f8be511fa164c554892280bf00cc56882fd01562b3c01980c505fa0c3c175852f0eca001c47e8593008a2b442e6822111aa237c1d889cd067e2bdc554805e81571fdc664405f991a29cc643403395a20bf400382210066137c27084e70b26137c2cd84fb01021e22019c0ab095626a425882fd159e001c46581dd076600cc02f8157142e15145688363139a29fc46e88db0fd62dd45f2822111be244c17581b101320aec3d4816d099e0e944528549052a337a0d8c7eb008a2b3c53f8ad1023a133435b83d1127608cc34886c31222185455b8c3881572b3c76b8e8705fa0ec400381fb119607741d9803300be055c72483ed06362354707882b1cba37ec6b78c6d0f8e33cc4b18377182609d42e884cb19c212241518b5f1dda235c55d8a351476284450b854515a20d8c4e68a7f11ba236c3f58be51a86237c02282eb01560edc1e88c5d10da2f6c4ab8c411cca06c406580cf1116047410384cc83630fac4e68a7f11ba236c3f58b7512261a5c6568a7317de0acc17384cd036a26044be8069067628c42dc84370cee3c1c4a48a5b11ea185a08ecad102c62ab40d8836c80bf00cc0038acf139a2b4453f88dd11b61fac5f288d511be244c0ee83b105fa017c08e89a90526094406586d1019e05ec445828e84a3001c1d88acf14fe077448988dd11b600cc02f811d13520a4c25584b105fa2b440a58363139a1fac5f282210592026415d875b04a10b2608e8acf05fa2b440a58007139a29fc46e88db0fd62f9417583b105921d943ad836917f225ec221883502f50b2625589a909622b441b18acf139a29fc46e88db0fd62f9411088df12262bdc1288b6912f6110c0bd83cd014628e4266859b09a90a3e263828e8577236c4898b6912f61a440bd8ced17250a4e2ad80d9059231d2147cad106c625cc67f425195a20d8c5678a7f0e461ea43aa816d099e13f42c982e118190476568803306c6001c56789cd14fe237446d87eb17ca0bf408e80cb019e222c1038acf1dae3a1c02f8e4907da001c18d88d51c1e20ac0198e5d076207ec4658dfb1ade31b43e38cf30766258c1bb8c1304ea174426581dd19c212241518b5f1dda235c55d8d4311b609441b484c909e228745188b510b72255c21b8c410cee3994783894914b616bc7388e7308f61ffc4b684e31026317433f425185fa04740658ad1019e222c1b18007159e273453f88dd11b61fac5f283b30442235446f83b111962bdc44a85750d7201ec0b683d10f521d5c4598b68840f20ec0dcc4dd0efa16a4309411d808a0bac5398acf1dae3a1c02f8e4907da001c18d88d51c1e20ac0198e5d076207ec4658dfb1ade31b43e38cf30766258c1bb8c1304ea174426581dd19c212241518b5f1dda235c55d82fd15a2052c4e68a7f11ba236c3f58be50442244c02282eb023a1d943ad88f106d22fe44bd85ed0992110c2788a1d014628c45a88a390b72255c4cc8437188219dc7328f071292296c7398207125a1e0a08ec2eb008a1a5c02f8ad106c6001c56789cd14fe237446d87eb17ca0ecc17e822111aa237c48983b111962dc457b889500f60f443ab88ff06ce24ec65680f505d22da44bd897d134e26841588bb1099201a440b86ee80f72b440a58363008a28341dd8a7b076a0f94266854302c60a3c67a84fc80bf00cc0038acf139a2b4453f88dd11b61fac5f282fd04421044203807b08de2c8c02f80cf09ce280c4458ac111661f4202fc2fd15a2104400388dd11b6) (ReplayFast.packedGroup 6 0xcf66128b9d034a10e42de85bb077e0cf21b3c0df10450d361c089130e2606545678a7d0a7a273402283f9124a24e44d484af034a0cbc61283e50359069656788ab034a18520d6c91316ca06b219fccc111bd0cf61718d071a0a085432d8cdf0bf62ea43434333958e2b44097806d19be134a092cadd17760fec09243278da21b34297431b896a334217fcc2700562c6203ec4e7081201f217ec87b0a410bee3f9897685db29b415c865281ab151406a41ab8d5a1b143f883f101e5054678084f103560542175c13318ed0ba62798ac680b333cc67084890f8e34b42f2805885cf01144478b0e856b1a8c37e40bb94ea02ea117c5cd178505762f28d431a5a07e40648209045d003e009800f15a22d9c2a68bf2816314f442d40ad816202b457e40b5816a0572030c061158d09e60b687ba80570ad45c1802b04f22b3a169c545147a035651f804501a90b266fd83ed030620aa137c26f0a610ad64e68ace84b301c444d424f81920dc44fe8c8b19c508be2068698836316244228773036210da112c021003a3b5c0da81fc80fb089403e41d98be6076405784f883430ce4097835a8207086c0d040c1818a2efa05dc72f0bc901ce0aa88ef01f901be4bc8a730e1d0166670824e8057232c568802b0a9a236c46f806f158e01140608a61152e156446a855b02ca0bd40398a5d14c62e0c6138bed00b22b440158559110e088446f8a610a9a2a5c46a8ac700de03042ab85490ab6059417a8a5d14c626a425584b101b20f441ce89e30abe19c440e8bc90f62099450b8b8680b3016404787f916d20da43998af7176e171c2f785fd18f61bfa02cc22111be153406a80d907a215145db8b870eca075c12e826500b2160c05d810281ab0edc266815914da342413240c195a200ac2a685590aae15242ad8ac700de0bd40398a5d14c2298c54b8b83098e131425d83cf078e232c02288db018226a40bd84af0d8e25ec1b4873301b22edc2e385ef07a200fa060c04502ca2fb411488dd05ea0edc1de85450a860f445678c75170e270436386a7011e26642bb825d018231e201fc1cf04661b5a015c8df00de01cc61382c9005600fc563816504520bd4568836311aa279c5e8822f09be16045878256807f2b441b1803111a900ae4658ac700de035401f801b098e0b2456882f500e629745308a63099a23545738671005600b4024888704b226a40bd84af0da21a6c42b81ee84b3006c266803f0006131426382f5141a0edc1e8818f0a8a1d4407a80f10da230142ec86ea83df023c1a240d5919623540398c2715a20d8c56381650592035415a832d098e08a402284cd10320b4c12c860d05aa07bc2c9857484b32b441b182c9098e01cc6138ac702ca035415a832d008a13341698acf000a131417a8a5d14c2221c1cc82e70d8e09640068015083e20fc42b80a30dda2da45d8875b0c3d096656883630592131c0398c27158e059403780d5056a0cb402284cd05a613145318a6114ba0bd41cc82e70c321b1c443800504522e0c12c89a9046e2da419b875b0e66171c3dd87cb03ae073c01383ab18bd09662668ac7008a0cb409983bb09f6042c12c42e7808a00140bd86f3031e0cca169cac70da2032c067817b1702042c1dd42b584522b1c17a8ad117a208bc2c988b481ab131425d84c705922b44563807306c629845318a95151e2e0c6138cd510fe1b3446a8999136a01140bd8acf0ebe21745b882b5111e1bbc338899f01aa2062164cb8317d908be1178ac701022f442c080b680df2e0c03784b685772b443208c650c9203564458bd080df298456780d500de156c564406f80de166c26a8073099a105c3a482ba81ab309c568836300de166c4d180730b2e13341c089ab02da107c20e8a470a9a2b1c11480d5184e2b441b1806f0b36268c03984cd0a9a105c3a982ba81ab2e34167816706260e643a48a1f0f6101e605c80d480df01bc4d58be7016601cc2668ad109ae15343a48079057501be3a48ac702ca0b94114807315a20d8c5308a631706309c5678a3f15ee01bc2668bd10b0202dc047874313822da2037c8dd11b6235446f8acf15a22b1c3a4806f00f208a457382bb0b26138426f8b8d004e0ca419a8cb285772b441b188df11b62b3c51f807314ba29845318b83184e1da427b816d0bbe2da44bd869f0ff20f3455b89330ea109662c986b880df1d4c46f8acf158e0594172822915a22a5c1b18a6114c6309c03786b502f2236c46e855b04b22984531807900de2a545478b83098e21fc1d786cd10c226645b8852084b3116c6538cff0146160405b808f19fa2e6a037c07900e62b4454b836314c62a545478b83184e15344d584d709aa05b4266830910fa01bc26383af0d9a0e6443087bb0f861aca037cad106c62b1c22d8ca704b2028c037884080f313cc563407395a22a5c1b18a63158e309c0b2808705ea01cc20b841d0b3e107c2c18aa700ea01e459d832908c600e407d86d1057501ce17a836300e625fc2d482bb0da22cd215dc4c7010e26644d48afe85672cd45eb85830b510a8e04682fb0b7a0982030c00700c22b32103c8d7040d0a565b98b1704e90a4e2fa85530b91081e1a689490d0a081a147c31f091d0596003816484a32d1409142358a8e0a842658b5f107a235c3a68a31040f1c7421b414599b230944d0879482473974414410d860e))) (q (q (ReplayFast.packedGroup 6 0xbd4569891313de1ce445c8ad114aa22444a883d1180a02420ccc19115a629f456741918bfe064444f8ad08323068c5638419117e326c5638221032206642ff841909ca1e6c45f800105d21d843c6856d0c9626220d1cac7044206440cc85ff083213943cd8393117e00043b0841705d2054c45d89b90f1a192c2b6415389522b1a0a4c53b05ed05160a28ac7083211aa0a2c893158d04060228cac81af006400f80211739030617282f8816329f401582fa80fb0cc403e40138aaa33aa006ceed036100265638acf00122b4c0588b27000e34b420d8939124a185c38982e319c20e146838d050f9e1f5452f8cab14fa273410d88df001a3a1c48988cb176a235446e88db156237ec6a182091c1e0c7402285e507da0b246b783771826004c28e8ce919f62a4c776839f0a42241c5fd89570f7e1b0406084af067e2e7c6158439038a0ed2060c3ed15a629f449c89250c2e39244a18c4111560a846128b5f0ce60892009c0070162002456989cd001a232c5da88d512262c9c49c89250c2e1c7c74385e511b629f446e831d1ade383c6fd8d2d083608241bb8c1307da383c1648e5d105e350c6fd8d2d11423bb44838bfb12ae1efc3b68b5f0ce63b5c0fe400d93060024569891300122b4c4e68a7d000e249449c8a5f1956341c68288591562309c00688c9115a28f44678b87177a1b5c119810118a614742f18944801b002446f8ad314fa0114254800d1a0e341401083e5067e1b5c0d183bc801b002446f8ad3139a086c53e800705c6297c6558d0514e230945ce8bbd02b607140d28439038100265678009002600540068081044d01de2da85b10635002605888d51c1e0ba446582c91bf6237c76b871f07da1c4c0228e8704522c9c0038d2d083624e4492861705c6338462e83af114233a472483710012244c48b89091cba319c265807705d23a1c46a8e0f059224e449286171212397463384cb1226001c6968b27083622841b8871319c237ec1f680b1067206bc2f28a71055231b4251872f182609d43b68b5f10661d3421b871d14623bb446b4077943a01dc0608c6c80ef27cc72e8c5d1a5a33845e38c1304ea1db45af883317321d3452d84371cca1c746208a3112ae235c64b8eeb170a0d8c2e5899680131c4c17180070452235446f82e911960ebc06b89d10eb60cdc0228d071a0a1f3c3ea8149011e002419c823d14e2054c1e88341161e0da419484e7006a26bc65689a9035a266410c8313064d00260a4808f05c6001c11488df11960ebc06b89d1066e099c6838d050f9e08543ea89251272287419781b9115601dc45580210452001c17189a718f201d409783b10b6a16c4500865b0012051203bc1a51286056c28e82b100ee09941d885b50b6201c418d8c35166a033c5d942a992120d5c48b8a6682a7297c19c84cd14e21c4c6558d0700ca1adc457879d0f322b441ac8c870c5a08620a4c2e3000e08a446f88cb075e341c68287cf0faa249449c82a905c6001c11488df11960ebc06b89d10eb601141338d071a0a1f3c10a87d514be0ce453884cd0292193c5438a8502a6189c5bc85210dba294c457414994be235419c84cd14e21c4c17180070452237c46583af1a0a052452f88d506721334538871305c6001c11488df11960ebc06b89d10eb60cdc0228925127232ac68389a913021b7409983bd0a8a22bc5db836906520f443a88799159626bc60285d906cd052649d83ad07a212ac25880650d6e0d5c603865b038a16c40a48610855328741978087115606e4154893d18f20ac41d841b9810e0ba4114800705c6193c5eb80750da231e40d6899882a71d6c02287110012294c45786dd0d6e12ac2588bbb021617042ae8bc881af3b5c56888dd16d2232c46f804514be32ac1a680d702a626a4099808706be005c00880450452001c17182671a0e341410a8a5f195604cc57f807500da04bc04285b50b7e039c3ec81b882a70ba40d98999098e26e41d240d7800e035c04684af16b60e3a06bc1530766035c445832910750ece66a8713161e0d3446f80451a0e22041d9867106d22b9445c883a876723740d98b69008a08a400382e3124a24e41bc8a1d065e2f5c59a8bab1156193c09889a91276078c37a41539c921c4c1a680071a5a2c9c20d8c5d11420dc46708ce905d202c446a8e0f11960b246fd88df0e3e0fb449c89250c2e297c6838d6f06ee304c13a878507662c3c1148a5f1956031406b8bbf0fd2222c19484cd0232046c0a983de876731b464b895718820cf41b483b3019e139c445883a876723740d98b69008a08a400382e304ce341c682821509f61fa42fc831306f228745eb8bab0b622eea1d8c07f00ea0994327871a875f011404684af03da330457f807f14e10eb649d82a907a229a461243a5802e004463784dd068218dc538438f935e0ca21bcc69d0d1e0d9a1b4cb0f008a19c43c9879d199a2b921b3c22b0dea25f4462434d91b625ea19ec9cd1dda2f4a0d6c9b3137e3292058c713032a001c171893914be32ac29e804501620e041fc8acf15a226d42a68ad3139a29f4489821b069a06b443a88ed0f8a18941e88c25173a021c30a843902e20ac465689af0196139c5b38366835b0e044898713032a0b8c5678a7d0a7a273402283f9000e297c655833d069a2b3c53e8381008a14f46838d0500420f9420081ad0dad) (ReplayFast.packedGroup 6 0xb9411484b1095626a45678a7d1226131c4b78bc903a61f1c4838bfb02462d7c46b8abb0312023c07689e30c4e0f4433286470fd2165c18184771325011e4cc86d112f60acc19b82a1051a055c62f888b0a2a0ca41e88cf30f8e0d541198c33120e204c2788ce100b21914023867f057a048c1338683053d0a8676b83ed046e39247078dfb1ade040469681f9019208241bb8c1304ea2b1c1648e5d0ba2132c0a58363032217342f28d4305ca08a44898acf12de2f240e987c7120e2fec0918b5f11ae2aec0c4808f0c4e0d1400881930fd22fe4181847708c90a7e01c81c0851b08dc4d48acf139a29f456384a9122626643688aa50322237c058822915e200444cf86470fd219c41e483d50b260c4c0668257156e1ae20c4c2371c920fb47078dfb0202179469687c7120e2fec4ab8c411cca3b5c5678145158e062413088770afe30a446842818afe09ae2d88cdf0a65099e1f68e0f1bf617945fd8957188234b4276828d09c61b7c62b409b959e29f40808ac70162179c2cb809b0afe2a942fc830f018a235446f82e5045212c425589a91226068c3f48ad116aa0d7c1e88af513c61524428423d80562c345ba40b18d9a2b3c53e8913028a237446d8ba31352273456384a913320c8c26380b10ada2e3c46a88df02022a94172822909622bc425589b315a20d8c0a58a3312de2f240e982670ebe2b44114801f0ca6058c181823c84cf099c1f283eb157a160c5ce42678ebe0d8c4cc8323098e2b3c12b855f079a0b14338855b14122fac1358a4284af314c30a865d07a2343a11ec9a9158e12a44cc89b3098e04041728229096212ac5688363029628cc5b8896f17922eec401834f0b620ae4434826104ae278c26683d100ca0f3211bc101159e273453e8ac71652056c62984af04420bd42db851b046e023411e8b9d04ce0f445c380d511bd099e56384af141a237a11ecac7095e0bd42db8237011a00745d3423782022b1c04685b7016e088210cca3f139a2bdc2ce42158a962c3c57241fb95aa0dba0f1cc87038b006400e8648838320cc259884b14623c1c2dc8677086d06e61928a98828b051456841ad90a632a435b41a384420fac1f280c68333133457341918196219a0a9c18d091505164da8aa48203059456340d1974a2f3419540cd846e260411540a985020b3c0d384e681231cf418287bc80e72574333406f85e61a6a035c121155d00e640084be802f005c56386c8802f005c0488ad3139a2b3a00bcac7007205941c484a9185e01cc111809115a61fcc60f864f15a21f5c30d87fb05860f440a2888100d6005c05183930bb609ec0b68163065a306c5c3875f00de065406688ef142600043ae8aec80df00e429e8ad10152024456980730fe6088c00b80a3158e12a461783890c3609ec0b182f5072601141db89b1093a01ba066c2f50a7a12a402283b7071201ba054cac700720e242548c2f15a2024456980730fe6088c00b80a30c3609ec0b1832d010e0bd402284d901e501ce5688039158e12a461781650a7a0e2404888810d9a01ac1c988d300e622e439b864f08e6307a039c4490c0a26c201cc09115a61b3400b8ac70072034c0548bed03e22da201ccad1159e0244569801700e602445698ac715860bd401c80cd094a03ca066c09106622b4c03580170c5629f40f18855063a231a039c0730c56078c2f8817f0ff62c22039c09115a6005c03981f10ff617c2039cac701221b34035801701461d0461387d708160bbc03983290c0a00045bb86a9060102a63fd85dc812302443eb8ad0812302445638101019a03445858497092623bc2ff84e50b46088c33583d102a606442db835d0726005c56382f500d6028c2bc8b7708ce254c4a18c0515fe214c37b80a8832320dc568415389ca16b2080c5ff0726105c0a988f2818f186c17a8d03173902461748bec80e70e4c0398393090623ca039c153093d01ae48981e115a1005e0c88ad3002e02443fd806b130e192c2b0406b959e2b1c0c88ad301220bd403586f7011e031c416898280d72b1c0c88ad301221ff43fd806b071217c2035c19115a6024456380c700e60e4c03589a5020212ec04c8acf0dca12045ae8ad082030cb41c98017108212ec568854d19ad01ae56987e709760bd411182c30a7a12a402283d1185e0edc3128b9d0132193c035833118862b42035cad30fce088c60d8155159e106425d82f50ffa15b442a80010e7622fc19488ef184e25d465683c500d501ce563819115a602443f382f50ffa1fec111801711021b344dc85f10c961bc42b6853d095201140008625010e306c0988072818f2b1c0c88ad301221f9c17a87fd0ff6088c31a85f105860e246188439173d02460c88ad31226064442c8ace802f06440cc8ac70832005c56887d7053d005e56382f5018e2b4c1c980911226005c3f98101011e02340d18ac70fa62b3a0d1c93b109e26a44298389008a01bc56885d51785005e20a80170022106405084bd018e2b4c39b873915a222e4613802b14aa0d844488c63178625441e88109086607ec49e410192262b1c17a80c707261fec3fe86f702020bd405084bd018e1294680852d12520cb41a183530b162daa080c10109523402080c913158e0bd40638101158e0e242f84101865a2b3c49487d309020402048cac7014212f406383930446105400b80110832)) (q (ReplayFast.packedGroup 6 0x1d4405889831d0e25f44c089a91dda2b44465804702b600ac11089db184e392476b85830b02074c001805b180a0ac428e85d9065e2ff4121857680b732ac62e8ac7008a0bd467080f30d7e2bfc5c28c6d00b6054c0eb8cf30eca31c435e40c783460bc408b83b7050e0a2c2a18541018e0c6c4f340c786c60c6c01840b1958e0404023815b0442276c6138acf046e29f4489823313c6250c12e82b10b020cbc00181d281372b4446a88df046e244c5678a7d139a000453b88cb158e040417a804702b608844ed8c27008a15142d98a171422073c04d80b1135208cc4f186d716c213340638045039e2ffc02d83db098e2664368869a818f206435b832d0ce207ac5a740b195a22b1c08082f5008e056c11089db0dfe1e7c05e81630842160427f409b91be2b1c254898313c60352000c8cb008e091c0008acd0ffa2da2019cad10b9a2b1c022810105ea011c0ad81cf13b60edc37f8b8b0b020472000c8d5154635bc0008eed016206dc0a2823705d2317446e8ac70202029c7438009013629941118ce1159e29f44898e491dae2b440a588df03ca236c6798ba306e6054a000c0b10136173c0a28ac7032200cc4dc82e911ba040417a804702b6088c4ed8247008a2b3c11b8a7d122627341fc88890eca2c3c2a580010b8625ec1958af30bc605ec0f889a71386063c37f85730a3a2ebc43d87bc8163026c0a28ac7032208dc1748c5d11ba04040538e8700122994111804505ea3384023815b159e29f44898e49139a3b5c63881d7039e33cc3b288d5161e150446f8bb700020d745688eed112a2e8c0a58bc91ade15bc636815280670fb40a28ac70202029c1748e8700120bd4023815b0446026c4ed85e51a8637ec0c1804519c208dc7248ed71a5a39740198c6d02ba10343bf890702f223545c28cbd1c1e2fec13a895702461744620849116be399405883ed1c1e37ec6a18ce1081a241c2f28bfb12ae31047328009158e011400e83e508f606d452d88330382207c4028a310ffe16e4271843709da19dc2448f0719e6252463881e711823baa058c0b119e61224276826709c61ffc0634179808e091c0bc87fd16d105e646a8ed705d23a1c0a28ac719c2040404d8223006631b411b8e4900122b3c6b7818919e62b447768c5d02a5029e2f680a6818f2b3c76b881f15760ba4743804702b605140808eed08b217e42bf82f103fd02c64428c708067173c563819105ea031418780a113922094019409b959e273453e823c80f70b9404080cb01e5011e5678047139a29f411e4047954a011c56789cd14fa314c56380b100f601140bc854519aa223c444854b0dba0edc1f58ad10202088403d8ac7018e15e405881790a8a0114172804705da026c5d5832c82f32b3c03d891314fa273431183d100ca19745638c53008a02c408082e50442011c46f8cd5171e0ef450683b514f60f940d185430c3616042d881d306662f5203dc0b105d2051456789cd14fa244c51f817900f6197446e82c10ada2e8c16283210d9a28cc366886910c206e20e9cad117ba252c14b8768816302c4568809a8163237c0808acf139a29f462980b1158e011402381d3158e01141de8a7b076a0f9c0d185430501074e1db815787a22482058cac707ce0fa40d1857f0b6a09aa04dcac7019e032c4458acf0da2173417481010442011c4e68a7d18a6244c022883b09ce152c20e8b5506be0d541e886230a8a0edc1f583e707d2068c2da85b119be194c30e84cd157a01b40438c791331011e11b8acf139a29f462988d507da39247078dfb016235bc080823d1a5a026c63681f9019208241bb8c1304ea2b1c16488db11be2a94172822909523a1c2588af1095626a44898ed715a2011c36f8af31372151c3ad899909961b440c883630296074c11b89a9159e273453e8c53158e12a44898047137226643688ed71d0e235470782c91c920fb46fd80b11ade040411e8d2d18da07e4064820906ee304c13a86df0a8e132c46d8af3066e350c5528229032211340a5845712b633cc3e3890702ae191c194857f16420a320e9c96f1792074c66f85b10346098412b83e113c6279450441d3820234b456789cd14fa08f46a18c6d158e2a9405881890f8e241c67985330fd2165c0ab415387da383c6fd8d2d03f203241048377182609d42f28d43081a241c5fd895718821fb45af88d7158e0b241b284cb0912099c4a4853f1e0e054c40641a587da383c6fd8d2d03f203241048377182609d42f28d43081a241c5fd895718821fb45af88d7158e0b241b284cb00120c34188830319e62b8c24482670b190626186860c82af051411b8acf139a29f46298ac709523a1c46a83ed1c92383c6fd80b11ade040411e8d2d18da07e4064820906ee304c13a85e517f6255c62087ed16be2a9446f8c5d1a860b940048913135206942588af109563b5c26f8b5506aa0f44409823318662fc43228ce106b6099c24581c0808f051411b8acf139a29f46298aa50162237c46a823d18ba3bb42e683ed1c92383c6fd8d6f020234b463681f9019208241bb8c1304ea17946a18ac70592236c1728229001212a474389131352069425884ab1dae39740c883630ba2132c0238ed7158e12a474383ed046e39247078dfb1ade04046968c6d03f203241048377182609d41648e5d0ba2132c0a58363032231742e685e51a86) (ReplayFast.packedGroup 6 0x13740408191043e331c5a781e50d76018c28586b7029a2262091c35707ca1d4c57b8af515ce19c460388950c5a28bc02385cf000a008c110831d063e22041428ad1199e13844b487bb02da2d3c27c86b707760e2c01d814d09ba048a13cc27909f10bce568816b0a0a331a0efc5b50b620f945738671180e0d5c44a8c650c5a173c110807717920bcc18f88eb11b2226417d81df05050c7e1ab83e515ea2b9c338862d000a008c3268881199e25a43dd816d103609ea18ec35707ca2bd457386710c5a1d4c002802311ee22040b68ccf12d227da0ffc4ab16dd044e440837912d22faa083c357008e173c00b88dd11be245448b8909130a06cc537875306ae011c2e783e5000a00840118acf147e0f0432187210ab619745738bdd0ce22b4427c816d02d627dc3cc831e802f232c1f288dd11be008402382211446286400b8917121206cc2e7835703fe193c56781070e4219745ee8be6820f14f40228aab0d6e117c1e88341013e044c3118b2307f1005e02388cb1432288c1f288df0442005c46f831d18ca237c18e8309143e00140108023098e026c262867117d6220418f4017802e14f442986b713322b3c1e881070a4a149c295890109362e1a18fcccf12d10c762a68ad08637011c257808d0b6e0bda182c8b9158106660b2808d0032283416983d10872328204dc3810331011e182804701362da2182c503159d0c0617a815515890bfe48c80f083f712bc04682f5008a2d6c0ac8cc103f50bf64d484a908a50bee1428c5085f301fc1994001959a08a400084f485ef008c67b42f1959a332456342ef8196005441f407b80f62b1a14ec2e5000e325212fc29d04be1dca176ca7d15a608a43278c7f158e032c3c8426782ca099a102cac717a213f42bd80788357243c0d5406180c2081210ac04504290b9e4828ac685c7161462542c587062b42161c2e7158d02a60548acc807b00f456642c1957e31a209ac135158d0af61ad8ac68313062456641c580360712081c103159901ae0358ac685772e24569420384060a6a09fc229027d05262f48148821b0b940864293863e0a4a0d8c1b1000221ba0c6c18d158d0ace0038bbc8563001c64e42a991d22b1a0abcad902ae0eea150cacd000e34b434080c8817734b405d4297907a09d412f876d086e2d7c59f8296853733cc322829a853f20f412f8a31053b0a5c21b4007800e2b1a0b2c165158d0a5e3b880010e390a3e17f8ad2840f0004103402b80562b4a11ac00104690a360008bd285170004421428180020a720eec00103b909ae000848c84bf00043a642578002104a120c001151908f60008a40846f0004380421980020fd20ffc001085107ae000883683cf000462241e1800207820f2c0010941075e000859883a7097c56941d180022cf20e0c00118fd06e60008240836f00045d641a58002129a0bdc001172d05e6000891e82a7000454841458002174a09fc00116fd04a60008b12824700042b8411d8002239208bc0010861042600085a481ab00042d340cd8ad62b4a063c0010ef102c64ea8ad281371ff4569409392262b4a02dc9cd15a5011e3fd8ad2806b1a0431f8209151203240308d2c80672f0c05081c507fa25bc30d861d191e021c094828e80170c2465b4001958e0bd4567804700021c845b4800b159a1ff45f6400b828a2b1c080804702b623541108acf139a08dc53e89db1226000446f8ad10b9a2e242ad8a53149e002c20e84df06be024c5e8876907a2133455a83dd0c5a2bd455b8a050ce208cc17e80cc8017002c0a28acf00022b1c023815b11aa1c845b483351712156c56881010442276c46f832909ce00cc01b8035098e31944f3861b09aa16042104035828a2b4456789cd14fa000402387210e4e2b1c0ad823d16d20cd400584e7065200ec019803506c6236c4bd88df0ed619c401b8b890ab61734080822113b6232c0bd814301ea133419683bb000a042c0848bb10d7215dc2cd88968067051456780011712156c3a48ad1004e051446a8221159e273453e823d0002086401983eb07ca0c0c32c4033828a23541108acf11be0004023815b02022b1c1b1821907ae0fac1f483e500ee3152005c145159e00045c4855b15a213845f9400191be051456789cd008e056c56382f500162354019805b159e2734023815b02022b1c17a800b0ab62354019891300ca0f4453e800114ee232c015822113b601143b28a57039e04fc5688557045e1bfc4d484ab096212e202dc5b3189a1d7c57b403395a22b3c489800b00ca0f440808a7d0002088456382f5008e056c2ab854917da029c01989a9095612e2019c1450002002c2ac8bed05d23a1c0048cf3167231b45678237122629f44e68a7711960404015822119c2392476b8eed00662edc3af8d6f18ba054a005cad100b60f4446f80010cca002c563809a813b2b441b184c5013a0aea04dcb2303222fb2005c8df028a23545688363112a016c1e886651dda08dc4898acf14fa27340008a7711962b1c08082f5008e056c015822113b601146708e491dae07442d0800b0fea150c2668c6d077618b4254817b17da3a1c36683271ade069202dc8d511be244c5678a7d139a000453b88cb158e040417a804702b608844ed804515a2026c47f8751016226a40638101028a2b1c17a823712262b3c53e89cd000229dc46a809b11fe)))) (q (q (ReplayFast.packedGroup 6 0x255c62087ed010a338463688d507da05940238e87197607c40fa8eed04d5021672e8eed048101b60368ad080e3031418a406d898a2b1c0b282f5010e044402385cb00da0d8c20e825902e609940aa8b2480db131431b401195a223743218335158e0bd40238011158e0594023822d02aa306a008c06d012e0444262814f00222c92036c0470442232c0b28d2d18da07e40648ac711aa383c16483ed15a20d8c4e888b911ba06cc32182f50d9a011c76b85cb1dda273c7438087054a01146fd89f3129a008400f8019028a2204724807100da06e41258109025101b61308c5d00da02140418d4303e2082432b857d013221dc48382bf1472121c60a867b03ee07a43348b40810b31b40fc80c915a223541b18e0f0c86011c76b85cb1dda273c74389f3129a0ce400c8c5d01060dc40368d4303e221dc4838487182a07fc3c5895703ee132c6208b41047a19a40cf8e5c80e32b1c0b282f50d9a021c022826500e201fc05280f101ce26a44cc406d958e24dc35380df00da04c404280e70de1037e07d88a9144101760b28221183605541bf8ad10b9a03dc17a8087008a007c45880f301e2136c154812d025e108c08b81070bee29ec2a080df076e017409e882283a72b1c0b282f5010e2b3c144820f169a074c42c420f8442035a088c111158d080672e88b70ed907fe3c5854683f71efc1b241f792ae31045b9823483eb3a1c70785e50f8e350c696890719e612240318dfb12ae31044b884e31852317416c40ff865a03fc23d882f0f7e02820f8c2210b9e2c620f4c1f703e21baa0f2c30f1a3232c20efc96f08f907463af887d0f71073604382fe837b0d04196417587ce0fa405382e50bf20a6456e820f15b617f415b8159163905ce111822917d905ae17481bc82d339240ae8105958e232c2578221159e02342db82f519c2237c38c810505a6035a082cdfb158e060c46f8619170a33841c28d2d01920dc41bb877f19aa1b3c2578045198216dc04682f5044209740ad83ed16b62b44776841111de07ec74388d518da2d1c707848901b2304c28d8957127e29c408283d1085613b41b280650f922e1c49a81e912560e6c3f6847104d5057672481e70c3104962e88be10a8d041e2f5810682470c642fc85c508a9048609081371975047e06281210082277207ec08d095e03f2088c087023e0442089c9a90d7d044617e8afe8217056448541098d9a161a083c5bf022d041611084250f7e392460b8bf7187d03666a18b008143132c05040bb8daa1b4c46d82e280cb22e403240a1972a0a7a032c1d115a1014651f81cd170e237c5164005800a2352017c64f165d001600b83e511be0c6c00280470b9e0d5c01780510ebe01940288cf3008e0404696802f19c20e1406488cb06ae005c1f28e0f059237ec46f831b08f6392460b80050042008c2f284c7097613147438c6d1102103424483710142156c02381011a5a00bc670838501921314636840d06e201446798489110212ec743875f11960bd400b83e51c1e0b246fd88db11ba237c18d847b1c92305c01085e5159e3b5c0da80bb126e18f4454800914ea1cbc60982750a8e132c06c804505fa0edc0d58643115d036672e876d16be20cc12f8a311dda235a05dc4c518da103425d8e871bf6383c08085e51a5a350c0ae8907182609d477680bb046902861cc8ccf055a29d43978c1304ea151c0da8eed1dae08d42658c41053e255c46b8c1516be31243b68d43162a3972032c3e107be156c33880a10ce2232c02383570b9e0f944848acf00ca042c08340a181b20d5c2e780a114de042423140d99102095408280a3123a1bd40dd898512fa0cbc06c824304762502082c463020a042648b8cf8820f156c3af804511020bf43d883b702da2edc45c836c817731044ab806397f630546b6800918910146017835707ca236c46e88df1932267402884c50986011c56783570b9e00843388053123a018c49b86e110fe0cdc3b389d116ae137435d881b132a029c600820102b630ea031c22103ea09da028c5e115a100be1ab801711960f9446d88dd11be0c6c0108753020e2b3c76b81b5147e018c3a98357008e173c1f285e5044222e450d8ad10e2a00bc2d885b500a2131457a80a107be25bc2ab806703fe2b745e4830b144e202c1414051808e04046968cf308361c4c7768ad111ba190c50d875306ae232c1f28e0f059237ec23d8e49182e001463681130ac61f1c338839906e2157c2ab8549098e12ec5c889991d0e317432289a914ea02ec60982750a8e0cf42658c41053e255c46b895f182a2d7c5c28c490eda01146a181ab1cb900be02381011a5a22e438a8cf308363bb456888dd0c860cd44e88a1b0b9e232c1f28e0f0592236c23d8e49182e001411081b7021210747438123117206dc20e822102521d4c1ab85cf07ca00142628af507be25bc0b9867100a20ca41828169005e0444085850b0f6a1adc4b4814d058205d4092412398da1f1c1b881130ce2157c4668c6709960a7c46b8b5f0eda09d465e83771ada20ec10a406395ee11e41e6862d15ce19c448e804706ae0f945678a3f0ea62bdc57389a9112a018c1ab83e5159e28fc3a98af715ea2b9c338862d008e173c002802303be048c023875303be173c179412391022b44667850512d209e2031c12300a6173c1f2822115a2059c28a82f302d6) (q (ReplayFast.packedGroup 6 0x255c3c5825106ca310424882408067011c0808221009a2b442e68015117205147248363139e274455f83eb003a000c0328ed71a5a33cc20d820911aa383c776875f1d0e0fb42f28d4300222b1c66d83fd07c219c4636855b1102204412a88cb120e23745b486171bf60b2439781b306f2319c60984f10111005600e804715a217340808221002a31b456384c506c61d7c2b188d50065005602688810d9a2b1c46a8e0f11960b246fd8065008e3b5c0808d2d19e6106c1048eed0ebe3a1c1f685e51a86004440889070e5e304c03c867100960354008804700ca01343af88d511961b3403c80490ce233cc4088101158e158c44088dd1c1e0b246fd83eb15a23b5c696841b04123bb474383ed147e28240488e49002a26a417e8e5d06c6025c31683cd1ada22f448b8915036606441768337014900563af8ac70ac6024451f802d009619c444086cd11960fac020800300ca3a1c1dd83d1014200543278b2f11fe1d4448a83790aca085a06acce102d2122413a806300ba255c2658c410fda2d7c46b829f048213c472e89b9045503461b18030814b33c462f40a191522772048c02d00922b1c0208ad10ebe01947438047095e16dc046825701fa005443582cc80f304041f58ad10abe01e451f8a0915cd01e67078dfb0bca34b4679841b0412350c40889070e5e304c56382c915a23b5c7768e8707da33840b4848904ea018c02e8957099631043f68b5f04d6235c0fa829f098612d46b68f03014e0542026c6cd15a2004403c84cd00da01342ac88d511be2b9a03cc04702020884563828702be2b442e68559149609ec46a8167198e0d8c04f854b00f2141c286889519450226265829680cb2354032406f8036007448d864519d231b40e48c0e80cb019456884c10d9a0fac00d837f008e0ba40088363082e12ec04480310abe2fb42ad86710ebe22043d888db11ba262412480d1107101960238ad10b9a0dfc56384a905d204041108011082e12ec46a86cd000a01b430d83fd1102058c13d80a300ca2b4462783f7072901963af8bed0ac607b40378ac7008e0404110875f0ac607b41748bed0b9a058c13d80a30676004448489b90286024432586710a3a236c4c1806480df24c4037867102862622037c37f158e12a41b5855b0376236c46e8983131a0abc032c627011e094c1698662802b232c46a88df008e088c03785cf07d62b1c02086cd0142131c2618b3711ba02942a28ad1002a12bc65f84070776037c2198335013e117c5b4824713590056023822300de028426384c311ba02947768ad1020234b42628c6d03f203241048011158e37ec0c1801b138a383c00e891b07d601042f28d431dae0fb472480151dda2b4402381011a5a31b40fc80c90412004456381830036271470783eb000617946a18ed70d9a088c4d482fd1332245c5748065176e2b9c4fa80490f8e222c44089070322333c3978d6d09e2036414040158776038c2e78ac7002a064420f834901aa0d2c0a686090c0d038e06f88cd089610fc7388c5d0106241c04b8c670e5e35b42658c1312b609d443b88e70481025e1bb8c1304ea0174265809681bf06dc032888b176e308a052c0470b9e0fac5638041003a1b341118ad907720edc4d484b11332245c0d98ae901aa0cdc071834906961824275860709d233540c882cb006e0702050c047044600445638dfb0306006c4e283eb008202941f5801d0036011c08085e51a863b5c1f686cd044634b4008854515a23bb41b181c50abe30f40188c6d0ce233cc3e3855b15ee07e4440824f120e22e44e88cbf04aa1cbc5748b691c92211c65e819f06f209d44188e5d09e20282052c3b715a22b1c25884ab07d604041b1855f006225bc024855717920bf42b182630e12222c0bc815480df0fac563804109520dfc20b84bb076e01945db83e106c62b42036c011158e0014196405d8a8e2f843f0405195c60af40374011959e011c46580110976105c56384a915a218dc0e985b100b90046008836315a100464658ac702ca0bd402388db11ba1d7c6fd8e8711aa01b4636805108a6004446f8221010e3b5c05286bb047e21fc49b88a9008a008400f8ad10b9618dc12c841d00fe056c0aa87ef042a2da4338899b123203ea052ce5d1a5a07e40648ac703060fb4707882b054a2534010801f0032350c0f882090132083c23085cf0f8e16d42d88e490cae241c6338ad11dda1cbc26583630f6e25bc609847519be09d46b680978482021606c8212802301442298e5d11960594696806d18da07e40648ac71bf6060c46a83ed1c1e20ac17a86cd008e3a1c152894d098e12d459b899911ba245c0d98eed04420044563816505ea008400c8c3e80233924633808502ca2b1c17a86cd008e00443af88dd00a2131c4cc81b3122e236c2298087126e025c2e58ad0812f1e8403f815b177102166a181f104121f1c4838ed709961cbc6098e5d158e021c00f801904ea08045af824111ae310414f89571e023c0c56885cb0cbe143c3d0807f02b609842da87ef1a5a07c45b687c719be35b406c407f84b62cac132405191960594696806d18da07e40648ac71bf6060c46a83ed1c1e20ac00882f5008e3a1c043804513e62534010801f13520bfc0788a7318ba01fc5c28221010601d413281ed06e23b5c3278e4906ee014465e8ce104ea065c41882030996) (ReplayFast.packedGroup 6 0x190c4658af711be26044c58b691bf60b2419b87210cba00b456883630b962b341148ac705ca04040bb89f505aa13740138065006607cc40c402d80de0d8c56382e500820fac1ee8049005a0b1c42b81ef0d3501be036823f17ae019420e857d0c8d01b66b781011a5a2b341508c6d0f8e0dc41bb8ad106c63b5c2e58eed158e2f7435c84f909be017406c819101d101760da8c13158e39740088e8700b901962d48b3480bb255c07f829d0515014e00b8acf147e1d2446a8ad10b961b440058acd0d961b1c3218af711be2efc04e401780162b3411486d1158e0b9430082d1034e06a426e81d715a1002e366800315a2002c4da8b468027137409f400b8d9a000c5638013061207c40c5800b02b20cb446a80168027004c0018ac7020234b40298be319361c946b68a8901b1014e0808d2d0026000c636805301b235b44da8ad080271d7c46a85cf0442004c032806d15a20fac440800307020d8c2a6805d073224740a3406d800623541cb8065002204044408e5d11960fb400182371c9237ec46a8e0f12ae31047328ac7059217946a18ed71a5a3a1c63681f900a618fc483872f0ef61e2c0fd825109962d7c56780111d0e3bb46618be71356235c059816d157622dc3d88a5b0cd22d0410340658006287a009c003143e0a1c14488d50006004c338809b0a9a2b42009c8d500062b1c032801311021ec40b689aa80cb000c00b861a80a71f1c65a840c809b2b442e58c90807f19c4337855e802b1da45e88014804f2b442ac85cb06c613540b085910409005608783e080230ba4566800303c22b42001cacf0d9a011c568800310fa1d7c01f8015158e03045a38cd5009a004417e89b90d5a009c5688ac70076222c26a4027835627745b48127066e19c410a85cb06be137c5e84011958e011c080875f000603045a38229009a018c19d8cd511b623743d5893700a62b4443e803f002a235400883630b96135404e88b909be222c5b8803b004e06043f782e302b62c3c0ec402796d206cc35383f1016a02dc032869b0c9e26fc4be862d07b226cc0798671004e266c1d18bb10e0625ac4344065809603ca026c047000601345a382e91d0e002446d88dd11aa2b1c70788cb059237ec0298ad11dae3bb40808d2d19e6106c43e803f002213340378ac700062d1c66a875f0182014c568803f11aa00444848065098e012c036811f190d01be72e836315ce2bd4316867118da333c37087c709e20604570837105c61e1462e8ce1020a2f1c1ff828a80db13340148671073220641ac812105cd0196266855f03c619c401440638b6e205202ec4c701a1014e023803f002a0b12026c015008e01340b3854a809b011c00a804d007e2354008800595a2222c0b389f509ba1354002832c809b01340018ac7066205dc0be805c809b011c3af8ac70ac61b34568803f002a23540018011071a152c02684cd198a2d1a026c04d00a607cc4458574809b0f741be8359030a042c026405d91b60b8a026c9f50659012e56384a91352266201fc8df0006017443e88d50ebe156c46d88dd126e22a45688557158e0114023810105ea01340258015002203cc30c869b135212ac258806311ba236c56382f500221b4c05d89d7131631d43f787330a8a056c4f589ed007e0742031cb470f5608a403187ef02b6091413285b101ba1b9a031c1b30582266426380630eea1ed4338855f099a0a640ac807e80c7156c67283ab073a157c338802d0f6a1b5c0e781d502b206f4587405d8ab22b42026c04d0ab22b42026cac7009a26a40228af9011e156c001805d0a8a28fc0318003122a0872031cb690fde1ccc0ad89eb13da07440e789e30ca2082c4c5806c809b011c5638af9011e156c00a8003002201140268ad11196236c46e893700ba151451f83b7099a0f1c1e58159039e082c0e8873313ae2da40d986ab168e1cac444899f19b9017646d800311ba31d448a821c809b1564568404b800605ac023403395a2172c4fa8bdd198d005646d8335002a2da200ec1f309f9005619a83750006011c563817f0d760642002c88b1909000e0088003036a0194023804d11aa005436681011a5a33cc20d82090bca350c31d8a89120e1cbc24c8d0b0dbe2b441b18ed70b9a383c776875f1d0e0fb41108ac700da0014465828702c6194c2b189b91bf607b413d81431c92115c46f867103ee25bc2af8bfb07ce35b460f80a70b62337a00ac04d0022000c0da8065008e3b5c46a875f1d0e04041108d2d158e397446f86cd00da0a1c2b181ed002a37ec465401599e6106c10485e51a8618ec1108ad10b9a2f0c6368811120e1cbc24c8d0b050e058c13d809f1c92194c1b18e0f1dda0fb45638c13012e09d46b6805d02961a2415f82b9099601140ac80a703d6168414f8ae511ae19c45af81430eda131c0ef400391be00544e789d1157e22e41f58ac70082000c0328047009a2b4476b85cd020234b4679841b041223547078eed1d0e0fb42f282211a8600440a28e49003a1b7c4848a891372232c4cc890718ba37ec16489a90e5e2da41dd83b707a201bc03181f71e06255427889df0a3a1a8410b868a803b011c0808221009a2b442e68015117205147248ac70036007448d80651dae34b4679841b041223547078eed1d0e0fb42f28d431cba00cc46584c51bf60b246368c5d0a9e191439780631826))) (q (q (ReplayFast.packedGroup 6 0x34b456682290542000416a8a8906e20ddc3bf82e505a21cd47248749159e28fc5688ed71dda242436f8e870bce0b841888c6d137200b44d484ab0962012c5798ae30d8e27440fb8c7516e2294c012402d958e000c2e68acd04520b9439a831105c20b4403d802d09be2c3a016c003159a08a40a980c70b6a27a41db81c28053000c5668ac7014e08a456880cf0196222c0a980c50da2000443980290ce200b40c38ab3071a156416e8317092a27a41be402d958e00440018acd018a00043a58acf12121b444dc8999134e1ab42bb82db119621cc70782c9005219c408080a71a5a31b40fc80c918ba2b4406780cb11160fb476b82e504523bb46b786df1bf63a1c544837106ee07dc14d8c8113e604ec0728139026e1b9c41d863315dd00960088909137226641898a89158e000c56682e51ade2b3c0808d2d01b20a6c13681bf19063204383870500fe1b643818ca5011e1cc428f401785260e0408089a9134a214c0a48c2f158e0f941f481a30532011417a85b100ce044c4f4808706160a9c196400b8b9e2b3400582ce802737ec16f400b8322069c0d4801280032b1c0058acd05ca08a4000860115a2135c0eb81eb02f604a420f80a9148e16d41b1854d070214d446a88950a6e337a000c01700162b341148d6f158e39745678011020234b47438ad11dda3b5c0128335119637ec1f6802d19e6106c0178407083a392446a8e0f059200040058025066a0bc2000cc6d0f8e0dc404b86a7161e0004270858f17190006566841d161e2b1c0228ad10b9608a40808c1109ba152c2738001006e01543f4826f0afa131c138894b0d26307a017c8d5004a232c19a8ad100160d8c2e58acd04522b1c1728101005e1384445854b007600c431b846500662b1c4dd403398da00cc7248063095e10cc52c403395a2002c0188ac7002200944658335005e138456684df09ce383c16481011a5a00b4679841b07da37ec1b18ed71dda35bc72e8acf1d0e1f1c1b880970fd209ca018cac7002e0044012891511960cd4568802f111600ec270800b159a137c273854b1c1e0b240808d2d005a33cc20d8dfb07da3b5c7768d6f1cba2b3c74384c7098a012c6368a2b0f8e39241b880970d4e0154161402f958e002c7078ad10b962b341148219022e06942fc85ed005e15245c88033098a00c2019c00b159a08a40d28ad10b96045c2fc85ed158e00bc2a48b910432383c1b1862f0062045466d873f053227a408680af017a252a018ce490022232c563800b05920404696802d19e6106c1f68dfb1dae3bb46b78e5d159e3a1c63687c706e20ddc6098275024a132c1208c4112ae317414d402f80162b345688229043239240128e0f066a0d8c26a802f002e009448a8ac715a20d8c2e580870c6e16a4263804b15fd00be266802f002e004401288cb158e002c16481011a5a00b4679841b07da37ec56883631dae3bb46b78e5d159e3a1c26384c511be31b41cc87c706e2025c35388870dd500be1f082c4805b009419a8ad100160d8c2e58ac7159a059c2ac8177124e13742a58c5f111608c40f988d5000a0f7404385a9073a0e8407c402591ba2b4400585cb002e2b341148ac7159e040432188d511be2da419b802d147e2b24390865d004a107c20e84dd09ce064c27d80370b0e163c5ee8500804b2b4456786430016235446f8b69005a28fc390865d0eb628244658ac71c1e0b246fd83630b960094019800b098a2b44567864311aa237c5b4802d147e1c8432e875b1412232c5638e0f059237ec566802f019e00c4563800b15a20d8c2e58acd05ca0192018c06d07d6308a017c00b15a22da4567864311aa237c0168ac7159a06445678a3f16d20cdc46f8c5f03820f440174025806218dc6538cff17ba027401284f902c201b2019c00b098a131c5678643002e235446f8b69005a2b2451f833715a22b3456381770f5a1e8c37580a305de0bb4052402d80222b3c4658ac70016383c16483ed1bf62b4476b8eed159a00246b78e5d020234b47438ce1014e0e14064802d098a130c25a8c6d02ba10341b88377182609d409284cb048231044ab895f091233cc2ac8cc513ea08045af88d7053e063462e8060805b04046968ce1070a03243ad833711962b1c0058e0f059237ec56883631dae172c7768acd1ade00b42ad8af7176e15645448371006618dc2328aab00822b1c56885cb00160d8c5668d6f1dda004476b8dfb1c1e0b243ad8ce1070a2a240808d2d01920dc40198465155601141f682291cba2b3c74384df131e07ac0d28e49012e1ccc2f7829102ea00fa020c041032100b6568800b06c6172c00b8acd04522b1c080802d083e10745878b8d0b0e163c00a402d95a2002c1b18031020234b467083850192232c5638e0f059237ec76b85cb1dda2b340048d6f0c6e329c0168cc518da33cc3e3848906e2257c1bb805c80830b9410a8329161e01242eb832c80670cdc1f68ac71cba2b3c00881011a5a3a1c203841f083a392410a80970ce20a42016cad10b96237c04e4017805a338400880171dae3bb40058acd0da20a8456380091ade397456781011a5a3a1c38c837104220ddc1f686191c92232c6fd877f11aa383c6098275024a132c1208c4112ae257c6748cf3031100b600b8ad10b96002c56682290da22b1c1728acf020223543a48a3f1c1e0d8c02986cb0d8e) (ReplayFast.packedGroup 6 0xfbc0db861d04f601dc0b180db0c71002e5638005159a18041148381000214e4005830306222b4426b854d06c607740bd844d13d20f8446a4011958e001429c8011159a08a430080c50a660c1c18c811b0232005c5688005070e15340bd835f07c5005e008803d000900460028001002224241cd8016803b383c0094005919637ec00081011a5a2b1c00181830dbe2b346b78eed1dae007467083850192008c636840d06e20ddc3bf80251c92009c1f68005005200040088909004626e401386d1133226a40128e49119637ec5638183000635bc0808d2d003a33841c280c918da10341b883770efe31740228acd014e2b4476b82e50452002477686df003e00844f98087032e0bfc57f895f0aee01d43c586ad0b6213b417c86830cbe0a32014c0110002242401189b9004e1b444cc89a1134e00947248acf162227fc278806910e200b2002c02f01b221cc0028028805f004474381f71c1e2352013c0251c92232c6fd8ac7030600440018d6f020234b400e8ce1070a03240118c6d081a0dc41bb877f0002317456680a715a23b5c1728eed0dbe2b3c74380271ade040402c8188804f009c01785f90672021c59a812f00a20fb40fb88d51c1d00be013802f1c1e2352017c0251c92232c6fd8ac7030600440018d6f020234b400e8ce1070a03240118c6d081a0dc41bb877f00022b340538ad11dae0b9477689090dbe2b3c74385f907da07dc7808f030cbe00bc278850f0a22144c5dd8961125e02ac5bc402780062b1c5688acd045207ac3238190804b000c0f38618804704045638003159a08a40628023004a16dc04684af05ee2d0a012ce4900462b1c0018acd018a029c1728ad107da048c0128f011e06197c01781b50a1e2eec1068c0e804b00440018d6f00020074563860f15122b3400481011a5a33846798ce912be232c6fd838501920dc41bb81830f663b5c77686df1d0e07dc70788d480472b1c0018acd018a2efa00ec003159a08a400e81e7158e12bc14e8101011a16dc1728bd70eee0bdc196401d80460074724802511aa00147808ad11e06144c0018acd098a0d8c5df81b5099a3432011c01d00062b34724802511aa00142fc80270036008c018800115a2000c56788d5158e2b34114801d0202009c1178887067624243a482e50dc61b1c5b488df13021ccc0198bc115a100ce3dd87c10a3a189c04786328063237c0008ad100062b1c56682291372242402582e5020213141b1896f008a307c03380f4804f00945688e4900062b3c46a8acd000a007446e8bbf0e9228fc01386c70c86237c57b84c503c5009e0088003000a232c5668bbf099a0a845638e0f05920fb45688ed71dda35bc00089090dbe37ec56781011a5a3a1c4dc88dd0096237c46d806b190e156c2ac8c7515121aa41b8837703ee03642628887007e049c02289dc803b000c5668e49004a235400288cb158e17b42fc8ad105ca000448481011372007401388cb158e00440018025159e235470782c91c9235bc0808d2d159a00141508c6d0002317400e808306e20ddc46e83ed0bda17e43a48a3f15a23b5c1728eed0dbe37ec74386c70c862da446f8af70e421974018802511aa39240028003158e0622018c29b03ee3c044e5851106c62254571892f166a0542013c04b11be00c42ac802713ea059c022888f14e60baa018c011000224244dc89991342269c465804b158e000c70782c91ade04046968acd054231b462e808306e20ddc009812507da2b4476b82e500123bb436f8dfb159e3a1c679829b0c8a255c0fb8a7518823c047818b1113fe1fb44e5851100d209ac1738267183a0ad415e402f959e3c0478189cb0a220b9c0d0892f02690076000890911ba2b3c46a8749147e2b445638c83190227cc0d787070e0a1c0c09b802f0d8e1b6c36c864316d2237c4c08b71145e2bdc3908a530cba32940b880730cf2204c4b4833b0e5a0d6440c801d0f7500be5678ad1031a000400889b900062b34724802511aa001415088cb158e383c16483ed0bda3b5c7768d6f0dbe37ec0808d2d1d0e237c0178003159a00044dc890900962b1c03d8044805f00bc0bb803b15120dc41bb81f701b21ab40c98054805f00044dc89091196012c5638c83190204dc09c8ad1027627cc0018acd0452222c022883b0652137409981a50dce1352002c00315a22b3456386d1019e032c44588df000a320c64089f301ca04dc0008909119626e40258ad1158e01140018acd05ca08a4080883b0c6604cc1134005805a232c56380110da2000c56680c5019e032c00089b911be01140808d2d18da07e40648c5d1212012c70782c907da2b4476b82e51dda35bc36f8dfb1d0e020c1b8837703ee036414d86ad0ab20014013857700420732016c011000224243688ac700062b3406289b9133226844d38c5d15a2033c065888b18da383c46583ed1ade37ec56781011a5a2c444ff818d00d2020c016874b1a86021400881010bca2b1c70782c9000635bc69681f90192020c1b88377002604947768e870fda09ac4b884e30e2a11b2016c27d05b61012012c0250002004448486d1158e000c56689b9133226a41148ad1019e032c44581531196029c02281dd1076139c2a580e107760ed453d83e70386337c16b4025958e0114465801111aa0fb470788dd11b6237c62e8dfb158e060c0018d6f0202)) (q (ReplayFast.packedGroup 6 0x34b42ac8cf3083608241bb801d024a00242ad803b19c20e1467180d912ca1fb424880451dda00a461388df04361064007800504363c0427788a709e206d40278232801f00c401c84e309da12246368d19012a31345e18133161d00365638e0f059235bc56680071a5a1564679841b04120ddc00e81251dae00242ad8acf007633841c28ce301b225943f684911bf6255c6a1890718263bb41f6821b00922d7c780800d006613bc13381e5179d002e000854d15a1000e001800111be236c4658ac7095e00f45668007011a086c1728acf001600140078ac7159e009c00584af007a2b341728007043618c42de8439086a10b42568a0d15ee0934009812b008a0ef4158876519820f1c1e183e718422c1466f815b149224d45794013958e12bc21c83b50089003e05b825d0806056c0ab804480072b1c01e8acd05ca001c10d86310002237c29388cb0a561464167855316620c0c54f400191aa2b3c563803d159a001c10d82e5000202340018287015a099405c803f0e8e2b42001c0011196237c0018ac7099a00f45668007011a12bc10d82e500160b4c002800f009a066456384cd095e001c046821b05ca14b41968357180e0d1c1bd889502822f745e4842f0b7a10f2007cac704360b942578007011a0b4c005826104ca10e40ad8a0d0cba1ebc1964003958e00f456682e5000e086c318801900420a2402080d701160a8c096813100062b1c003821b05ca035c327802b004600bc45c801517e6005c1f9807c800700a4013803f085a067432b846f062226e44ac89e917ea1bb2000cac71196237c01e8acd043600fc00288dd11b6002c01280270002000c5128a19143e003c00983eb07ca13340ce861b00a60ce415988a70132056c0b681470bde072c0254013804e002c0028ac70a7a214c60186b680072b1c012803f1c92232c1f68e0f059237ec01e8acd0006007c4618ed700b1000e5638001004a00fc7248e0f11960b246fd88df007a2b340038d2d043635bc76b800307d60f9426688b70cae014c48d8b2d19e631b420d881115a2082406c8377100e0a544b281ff0fda12440098e87131226441d384410262283a009cd6f159a001c696841b04120ddc707881101b2201c14a89650fda350c4838eed00122d7c0d8826718ba1912001cac7007a2b3446f88cb1dae00946a18029007e392470782c91bf6001c696821b001235bc5738013129a27cc01b8b2d19e631b420d881115a2082406c890706c60ddc403829512ca07fc1f08c5d0fda12ec32284911d0e099c0014013958e00f456688df11963b5c012800b000a00fc7248e0f1bf6001c696821b05ca35bc02d830d13ea2ae4029805719de06d426184b518da3a1c62e803506ee304c02e80d90106320c640878503e601140618139031e2b44663816f0715003e5638acd000e086c172863280072d7c00640019dae2b1c01e8acd000e020404380250016001401f8e491c1e232c6fd88df1a5a086c6b78001158e00f45668007010e023c0128029000a00fc7248e0f11960b2446f8d2d04360b946b78c09144a287c007805118da3a1c0fc80c904120ddc00981250996015406c89650fda2d7c0018ac7159a020404382e513ea040c461892701da03ac09940038006006c14381b5008a065429e81db14da270c13f8239008639943868a5b0059000602d830d13ea00044618cef036a31b47438c5d006a0ddc609805d01b2020c6408785008a03bc0c7405d958e0fb470782c91bf6255c776804880b72b1c0128d43007e392446583ed1c1e0b246fd88df007a2b340038d2d001235bc679841b15a23bb4104836306ee304c009812500b2133457a83e118da317425d87c71d0e036448384cb12ae259402487ed031a2d7c322826703610166707803d1ade2b340038d2d19e6106c104837718263bb456888df0436006c5d781b518da1f1c06c895700923a1c4c489911a220e9a001c00500050156563803d181231b456687c71186000a029c21b061a27e2028cac7159a086c06985510952017a023c02b008d013e56388df07a2238c506404d958e12bc5358aa08097289450c8a1f0eaa0aac13485ee80931efc0fd8c4109961fb45af8030808f005c0174041838e2b1a01fc5d515a1000e563853d0022021c26681ac80032b1c02b84c50006230c0008acc8007000c5668c4d00e2066c526854b1a320d42001cac7098a015c001804f0aaa0c241c88301065100060008046801b0004006403d8002011a01dc001057500de000828e80570004015403380020892018c00103f900be0008740805b00043c3402980022ac2013c0010a0500960008bb4804700044ec40178002033200ac0010161004600080928017000402d400596c6000646a801115a20d8c2e580050a9a135c00586cd11020e04000890913722b1c02680170dd61bbc00a8001000a0044568854d158e135c026800b110226e436680170dd61bbc011838112120f24226811d16a6214a00acc65002a24640438afb088a04745a989a915fd005e0128221158e2b4400283810752130c00b4025800a2b1c29c8ad109ae01341b1854d0022002c3668381000226e458a8cbb0ce20ea41cc809b0986111c22b8299010e04c405f402395d6026c223808702622bea00bc0050a722b441b185cb0a9a135c1c080010ce20ea41cc8451088e115c1f283e907d6) (ReplayFast.packedGroup 1 0x22002c46a88cb11b623740018e49000200f45678ed7008e2b440068e8713062b1c2548e0f059239246b78acd000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840082008000000800090000000000000100080a00000a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840082008000000800090000000000000100080a00000a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840082008000000800090000000000000100080a00000a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 77, 79, 87, 100, 156, 159, 175, 203, 213, 219, 230, 235, 250] 0x4000840082008000000800090000000000000100080a00000a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
