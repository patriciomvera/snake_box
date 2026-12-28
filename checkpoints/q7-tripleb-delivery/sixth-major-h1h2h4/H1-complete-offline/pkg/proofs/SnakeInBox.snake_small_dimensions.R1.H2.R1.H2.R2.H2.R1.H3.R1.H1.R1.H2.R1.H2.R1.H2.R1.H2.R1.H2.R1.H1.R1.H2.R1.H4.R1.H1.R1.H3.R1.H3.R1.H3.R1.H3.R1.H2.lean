import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235462855)) (.fork (leaf 0xe21a433865) (leaf 0x131832))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x107151) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe95cb252)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c23646b899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x110619268))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2c4568a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e634c59873)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12689c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d2394628a5)) (.fork (leaf 0xea1cc32855) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11e80c)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4d893) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c63897)) (.fork (leaf 0x1d21e434865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722a452889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd7da8248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x13a844))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb8d6a236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf0dda256)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c6589b)) (.fork (leaf 0xe21bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10413f) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2444788b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe3dc024e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee39c53867)) (.fork (leaf 0xee1cc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x120810)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f725e)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a433829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x102a03) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd45a1246)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61dc39833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x102145) (leaf 0xb4d62234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xed5d3254)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2444688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d239c71867)) (.fork (leaf 0xea1942a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x11f80e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744d895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf03de)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61bc35863) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14624c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbdd742e6)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x7)) (.fork (leaf 0x1722644a889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf4de2258)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1b235c6a8d3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b869) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x121892)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1025fd260)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea35462855)) (.fork (leaf 0x1d21a433865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a472869)) (.fork (leaf 0xf61cc3585b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd259d338)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xb2d5e2ba)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xeb5cf252)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2b45288d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15623c45883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdfdb824c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca31452865)) (.fork (leaf 0x1ea1d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xfadee25c)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde1b43582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22e454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023c4778e9)) (.fork (leaf 0x2022043c841) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd9dac248)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0x104147) (leaf 0xbbd702de)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023fc60881)) (.fork (leaf 0x13225c4a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12c828)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ba354668c5)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10d18f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x128820)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x106a0b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x13a2540e815)) (.fork (leaf 0x1c629451883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1005f93f0)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1b235c69897)) (.fork (leaf 0xe21a432829) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xea1942a845)) (.fork (leaf 0x1622a453889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da394668ad)) (.fork (leaf 0x1021f43d83d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd5da4346)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61dc39833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb6d66234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10ea1b)) (.fork (leaf 0x115195) (leaf 0x148860))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xeedd63aa)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be3746d89b)) (.fork (leaf 0xfa1b43282d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe2dbe24e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21dc39837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc758723e)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15222414809)) (.fork (leaf 0x17a2744a81d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f82e)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac3182b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15224444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdcdb224a)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d439835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbfd782ee)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x6a054)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12d8aa)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c436851) (leaf 0x1378be))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10615d) (leaf 0xe7dc8250)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434839) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xced96242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff260)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3646a855)) (.fork (leaf 0xd219c32849) (leaf 0x105603262))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c244)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x138840))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xea5cd252)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2c45688d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea39462865)) (.fork (leaf 0x1ea1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc2d7e23c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x17627c4d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12e82c)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x20238440861)) (.fork (leaf 0x1722c454889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021fc3783f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd8daa248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x124e42274))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xb9d6c236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023fc778df)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149862))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf1ddc256)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xde1ac3384f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17e2ec5b8b3)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc9d8c240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xffdf825e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a433829) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x104a07) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x101153) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc29833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x105145) (leaf 0xb5d64234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xee5d5254)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1b43582d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12789e)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc658523e)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0x12222408809)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf225c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e440879)) (.fork (leaf 0x1762b45588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d88a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5602c)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf5de4258)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x108a0f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1181f5)) (.fork (leaf 0x1a224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe75c7250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43b839) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xcdd94242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe260)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239454869)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123816)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61d439833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11a804)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa25449815) (leaf 0x14785e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12a8a4)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2b44682d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19626c45883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe05b924c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3a4738e3)) (.fork (leaf 0xf21d42a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc4581300)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda19422825) (leaf 0xfb5ef3dc)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61b43582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023c4768b1)) (.fork (leaf 0x14622c41803) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12589a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbcd722e2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x5)) (.fork (leaf 0x1722644b889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf3de0258)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe5dc4250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10a177) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1308b0)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21a432849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d22a453889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x141852))) (.fork (.fork (leaf 0xba15429845) (leaf 0x124818)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec39863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb7d68236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12b8a6)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba36c6589b)) (.fork (leaf 0xe21bc3584f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe35bf24e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1dc39867) (leaf 0x13e84c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc5582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e638c69873)) (.fork (leaf 0x15226444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdd5b324a)) (leaf 0x1171bd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfa1d439855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc0d7a2f2)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf7de825a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c434831) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13625449883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x129822)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x122814)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda19416825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e00260)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd159b244)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1d439853) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb155b2b4)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2644a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe9dcc252)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1c23646b859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b45288d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xea1cc32835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e88c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf95eb25a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d22a452889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd85a9248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb956b236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf15db256)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1bc35867) (leaf 0x115623444))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe3dc037e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ce31c53867)) (.fork (leaf 0xfe1dc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xff5f73ec)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x1328b4))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10317b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x139842))) (.fork (.fork (leaf 0x103145) (leaf 0xb5563234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xeddd4254)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235464859)) (.fork (leaf 0x1da1b435865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19a2744688b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe0dba372)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x11f88e)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfc5f13e0)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xde1ac3182b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3d479873)) (.fork (leaf 0x18624c41803) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb035e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b846))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11d80a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x1b22644a889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf55e3258)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde19c2782f) (leaf 0x118629450))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x16224446889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b859) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcd593242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd3f8)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433849) (leaf 0x106605262))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239464869)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb355f2bc)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12a824)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b435865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19623c45883) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d432835) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc3d802fe)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62ec4d893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xfb5ef25c)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61b43584b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1cc32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c4778d1)) (.fork (leaf 0x12622c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12581a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125e44274))) (.fork (.fork (leaf 0x107147) (leaf 0xbc5712e0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023c460881)) (.fork (leaf 0x1422644b889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12c8a8)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1288a0)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x108177) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xea1541a815)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x130830)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21c434865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xde19c27847)) (.fork (leaf 0x1722a453889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3945686d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x116a2b)) (.fork (leaf 0xf61cc31853) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11b806)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae2644b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12b826)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe2dbe37a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc758730c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19222424809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac2582b) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762bc5588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19224444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1d439865) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc05792f0)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x73066)) (.fork (leaf 0x1762744d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c434851) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1d239c728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x12e25449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x10815d) (leaf 0xe7dc838e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e42c839) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcf597242)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff3fc)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b23544a855)) (.fork (leaf 0xd219c32829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd1d9c336)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61d439853) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb255d2b8)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xeadce252)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1da2f4588ad) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13623c45883) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea39452865)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc357f23c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x12e8ac)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be35c63897)) (.fork (leaf 0xf61bc3686b) (leaf 0x133836))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd219c32863)) (.fork (leaf 0x1d22c454889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c4778ed)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd95ab248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x125643274))) (.fork (.fork (leaf 0x101147) (leaf 0xba56d236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf25dd256)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b634c6589b)) (.fork (leaf 0xde1ac3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c1380)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x104177) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xba1540e815)) (.fork (leaf 0x14e29451883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xffdf83ee)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21a432849) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc53827) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021f43d85d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61dc39853) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb6565234)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10e195) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d53a8)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b23544c859)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2344580d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe25bd24e)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de39c71867)) (.fork (leaf 0xf21dc39867) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc6d8623e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1322240c809)) (.fork (leaf 0x13a2544681d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfcdf23e2)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac2582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45582b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13224444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b1360)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21d439865) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbf57723a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x6704e)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c436869) (leaf 0x13783e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x10215d) (leaf 0xe75c738c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e434859) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xce595242)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe3fa)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x10117b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x123896)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61dc39853) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb4561234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xecdd2254)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe05b9370)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d239c718c7)) (.fork (leaf 0xfa1d432835) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc4d82302)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xfbdf025c)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xda1ac2582b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c4748d1)) (.fork (leaf 0x18622c41803) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdb5af24a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239471865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbd5732e4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x85)) (.fork (leaf 0x1b22644b889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf45e1258)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1de1bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe65c5250)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43b875) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x121812)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x101dfc260)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be3646b897)) (.fork (leaf 0xf21a432829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622a452889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3345686d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x124898)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61cc29833) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb8569236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21bc3582f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1722dc5a8b3)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe35bf37c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de39c63867)) (.fork (leaf 0xfe1dc39837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc8589310)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be27c4781f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2b45582d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e638c59873)) (.fork (leaf 0x19226444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdd5b3364)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3a472865)) (.fork (leaf 0xfa1d439835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc157b2f4)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x79072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf85e925a)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c428831) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a625449883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1298a2)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x104151) (leaf 0x122894)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e003fe)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1abc27d450b895a26fa04dc5a7013513f61eb83df00ee101415b44fb93021b6a27cc2bf0d5217dc2f844f782a60fca27ac95f128913ce308866a89e31e0441444ef906229b441744cd915622b415a44c99122224c4e5448d906e123224dc88110f6272a24bc30d061e0aca24ac4851022123641d82b8890f042408582b6890b26e4406826d1021120e1858309056511fe237844688fb0e0c1c487d310e511ee7258e5a867f0cfc64f4479867e327223bc33f193511ae19f8c98830306045da446383022eca22fc1811761116e0c08bae887306045d64317862e2e9a217c317174910b618b8ba288530c5c5d043ff862e2e7a18cc31917110fb618c8b8687d30c645c243e786322e0a1e8c31917010f3e0058b7887970df459343c986fa2c921e3c37d16450f0e1be8b2087830cb45824347868e2bd21d9c34715e50d861b08ae6870b0d84572431f95ae0e1418f8ac8872b0e145624393935e16521c8c9b30acd0a964d882a4854726c415141559362055204dc9b101350e3e3b988f70f3d0d8e15e858b0fc216021a0ccb30f0a32d219fcc9300023252191c6e90dd61bb437782b90f921f344e5431b810a01f218ccb7d057e2dfa18bcb9b0c2e2e72188cb8b13fe2e320c0cba9059e2eaa07acb6b16d227dc5a040eb81d62d52005c00b16ca2d540c0800b06da0df45b280f5162e2c9c59c800b06fa0cb45b280f516ce2d345a78b41166a2c941c78b1483032cac4fa8b2c81eb2d5458689ef161d002e1c880f506fa2ca41b68b1b06c62c2c1a38afb03020c5c18c831b06460c440058e591cae2a2a005c00b15310c461888aa686470cfc558431b86462afa18cc31b159d0c5e18b8ade83030d0457640f586fa0db4196834706c22cf459f8b2b165a2c9c58b8b19161a2c1c57a8ae701ea0c7c18c8ac715922b0c55b8181156903d656b80f515a10e461be836d065a2d445a98b41071a2ce45938b19071f2c1457e89e915fd0e365a08b2b13e62cb21c2c38515660aec55a438586322ada1becb1d059a2c7a1b6c32d06c62c22196c36d06fa0cb418f831915b22b6c5698ac715922b0c55b817f15690df61b08ae886db0d1c57b436386c60d841a08aea86c70d1c57c436195c2000c571434795de0af45784341862e0cb456e431786360c5c566431b86460c6c55e4323867e0c8c557433f867e0d0472b8e5515110d060058a96867f0c44552432d862e0c7c565431786360c5c55d431b86460c6c556432386460cb472a8e53150d0cb60058a9486470c44551431f862e0c6455c431786360c5c555431b86360c7c7298e5115090c7e0058a9286370c445504319862e2aa418c831b1c9e3934540431b80162a3a18cc31115390c5e18b83191ca2393c541431980162a4218bca9f062326c454d400b935a2a32004c0091472002a180c009146e002a17fc009146a002a17ec0091466002a16bc009144a002a003c009142e002a002c00513b6001a167c00513b2001a166c00513ae001a001c00513aa001a000c00113a6000a15fc00113a2000a15ec001139e000a15dc001139a000a15cc9b3135e271a15bc9b1135a271215ac9af1366270a159c9ad13622702158c9a100150abe4ce800a855b2654005427f9326002a13ec92d001509ee493800a84f3227400542778f3a001a13ac79b000d09ce3cc800684df1e5c003426d8f2a001a135c793000d09a63c8800684cf1e3c00342658f1a001a131c78b000d09863b1800284bf1d84001423d8ebe000a11cc75d000508d63ac800a84671d5c005422f8eaa002a10ec629000d084e31380068417189400342018c3a001a0f7c61b000d07b62f6800283d717ac00141e98b6a001a0ebc5b3000d07562d88006838f16bc00341c58b5a001a0e1c57f000507062bd8002837f15e400341b18aea001a0d7c571000d06b62b780068357153400141a18a96000a0c8c547000506062a2800282ff150c001417d800e15040024169800e14fc0024167800e14ec0024165800e14e40024163800e14dc0024161800614d4000415f800614cc000415d800614c4000415b800614bc0004159800614b4000412d800614ac00041298a4a0022093c5230011049628b8008824713ec004412189ee002208fc4f50011046e2788008822f13bc004411388fa0022083c47b001103de1c9800881e70e4400440ef871e0022076c38d0011036615f800481ab0af400240d385760012068c2b90009033e15b800481970ad400240c78566001205ac2b1000902ce157800481630ab400240af84f20002056c277000102ae13a8000815309cc00040a784d60022052c2670011028e132800880f705a4002407982ce001203bc165000901d60b1800480e7057c002406f82ba0012036c15b000901ae0ac800480d3049c000406782460002032c0b50009018e059800480c302c4002405f815e001202ec0ad0009016e055800480ab02a40024049814e0012023c0a5000901160518004808701dc000404180ea000201fc073000100ce0378004806301b4002402f80d60012016c069000900ae03380048053018c002402780c20012012c05f0009008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x4cc0954545857a02e404c807c8a4f014c4db4481844a04dc30085fe88c30afc2bb440b880e16f21c7c005071d0f1e4df895d114e2512137c26f04ea0f1c2a2438188c20bf420582ef09010d8e2e586a506c5002623480090702141c293474790de293c43b44b1819603541ed44ad937e12c451184ac8adb15b4081454b915a152a05bc2cd016d1cd625889be895312a44df44b3896626fa1f9c3f313750cd619a89b88e6700043b2472f85fa24c2386c8e713751c2647789ba8dfb23a44dd42ff85fe265a37cc8e51375146e47689ba86030c0428d46f7902626e237ac80f1371055630b81548503000414046f3902226e236cc2bf02550cce19989b8866f0cdc4dc4339867226e219ec33d13710e5e16b83968be30af403e4035857600d21fac3f513750ff61fe89ba87f70fec4dd43f987f226ea0b5c2cf02d501c60018070888b11144de443f887e26f2221c4431379110622089bc84e30afc2f84007800e09c2170c2e1136d111e22389bc8daf0c044d142e985d226da16fc2df136d1b564a489be8da700244d346d1928626fa362c94b137d1b0e4a389be8d5325144df44ab895626fa34ac2bd0b011a46004852687d3102c20789c8878f29bc3de436187d20d845b98b6b02222da21b0c695078e1a441b08b47165e0f0c310862707660e1432383951582277c5614695878e2d045a283610d232cac05f8b2c8d0f35642cb8d5a8cff1c4452e87148cfb0b0c16482b28cf326fc4bf86af0c3119c64368a6f10e511be4de84450886287c237466f97d619fc5f64667874a0aca330c9bd088a287c22146478c8e2b52262c4c51c3d197e2628e1c878f0f1c5af46278c4e2c02310c621162119764dc8777111e203232dc1f7140207ea32ccc3b0de230f232bcd59107a356a32ac2cb058a21ba329c68d03a60ae400282b68ca331e43a68c768c97312461d8a151879192606e89f101b5153e3a4870e8a931724387446f859621b21fbc46f136d0f3e0a983fa879325644a989ca878320e441a89ca871b251c3eb89b886fb11b40b8844886db15543dc43498a9226fa196c6150cd50c6609f85c6862f0d2441e89b885cb0b944db431187ee26ea0c0c2bb0a9d03ae3f087dd056903a668382fb1a1103264388a7310d9002e188864903020c5c1a38b9906320f241e0800b065a0db41be8b7916d22dec595838d01d22cac5b480c915f903a65828b1901d62cac5b480e9161903ae5938b15164a2cec5a680eb16c10f061e08b35079e03d45a443c9879e03d41e48b4d16c6002c5bd464982ee2f0a188cbd717aa19241888bc68c930d1c5ca842f08c60fb60bb8bc0868f0fb432483c716c60d1c1e48b4e8c932ddc1e38b5d16aa2dd45b589f916d10f1e1a38b4b16920e341b0c31f16610d1e18f83c1166d0c7e1e386490c960d1c1b08647063d192e3138b028c931884589464795a201645694645990a001c6434641998200146614631999e0b2c668462b9b1e225c6c645399bde114c6f844c58a72386c2628e188a7314e44df46299c760c0471e43cb9c86002472243c987822cec1e5862106da2c5a1e0c3c90c52189c1e046298c422c52313cafd01222bfa0bbcbb7177205dc4de4341936e32d46598341054226ea312c6150e861b8a311cc3b048230f2310cb0d0b4e2c3a28fc6150e86147a30fc7a3110e154c3dc461d898a24cc259441b9ba6106c6ea461b9372186c53a88128c37202c4dc4619937e250c53a89488c1b011402481f4895f12bc4df460583b2076c159460193d607e22ffc225026e07ea2fec1db00f917e622883a307ad17de2028407056d17be1dc83b7056517b63e387d1057117ae4dc877710fe1f7c4ad85e0859726f416589b68bd326e44088a6b1025179e4dd806f00f60fe22f0c80d1371177e26083a10969177611382b68baf023c06e45d19ba623ec6ea45c783ea27940fc445388a626f22dec1390a4916d616584428b6726f42228a1d087d16c6203813907b916be1fe8a0307ed016602c89b68a3b1fe428e45ad8d5a1aac2d5c7a1056916a63fb87a110dd165639585948a73386470d853912c226e22cec9bb08ca110a2cbc84d108e0ae22cac62f0b6e1d2438942e385c626da2c9cbf1180d163e61d822b187916163b588128aff18bc38c457d937a0eb4232843c8af720544dc45238742148a2bcc4670879108621089c88aef17e42f8443d887a26f22bace0305fa38122b9c9230efe272c42288328ae30964082456f85721dc440a456d93da03fa2b5cd2b1a81159e6cc82d71b351566712855888eb288425842ab88ea0aaa2b1c4cd1375157e4db846d05c514de29b8e2e8ab314dc716433b867626e22a6c8f511e6272a2a5c62d0c2213e229fc39b0a7d15262598a110951151e47589ba8a8b09bc13a87b68a8726ec4738a7f11d5150635185f08a7f26fc27085228a5b2624296415788ea055a29ec5bf10e50cee19c8a19067514ee6e984091ba914e670c84d31c3514de71482ff1c5514d623289ba8a671ae435b82b48a6313344a1452f92fe14b630a86da8a571fcc295421783d20ae204ec617042e144a00cc019013914ae3f882b485470a8c294c785137514961ed8a1907b9148e4df81dd0a45125624a89b88a47130c25845218e921c4a28fc6af12fe1b6a28ec7f7056914664db82e714360b8a173c2e7136d145e35789be8a27) (ReplayFast.packedGroup 6 0xe5223dc03d0aba03721c2c47b007a0e1247bcce519f51a4e5f5869317d923d66e9890d1ba906f65f581bd17d9067615b87b100760672109c60b0a36084c33948ef93760c4450d83fa91db36d46e348eb8dfe0ae2474c0890bed0a3e4dc8779135a0a3a44ec32d0c2a2272473cbeb0d1a2fb2472cc131835238e304867304161b9246fc6090dc6082c33948d5838a0ae2469c13d03e5233e61d86ff187907560f481d50de5233609e83dc83df1b840f786da919715ec0eb85e091931dac39942c78ef206c2160c2c705820aca460c097016d22e65f5868517d922de650828d194522d624380e2916336041b98d82911f32843bc8ca28807100c44741c79066071c41448af8be609c244ec1ad0ce51efe374889c823b28f43df411996d62da408c811d056d227e13882b4913b1bbc4e541bf9aa2359a0d7c1bf035e19d244dc07f0be122662328446853f0a7c14048979b72372c6ed4317862e0ada447c4011391223637682b89117306c61748838b22205a43ec555056921a6376859f0dc1161e00082b48adf161c34a45518126040a0c0c5510301087630486eb0dc5080610e82010dc506c63dc81b10f8112564dc8495091a16442b74771891a0ae43b886f690cf26f422885b290bb131c255437d88a20df242dc9b90eee25bc2f045a18b421a5242bc9b9057212342c886f690ab18542d289890db51c6e395871a90a726e42c888008cbb26e44b7865c909f030406182b290930ad440a81808e3718bc38d46678982199a0cec19713fa06722bcc1710af1211631e870e90831c3c52d87149063154c0c048158c7618e415a48138c7a10fa408c173056518ce31a86330569203e2aa8180901b04c40a786d8901726e42c5896f1001200e3198460900326e43bb87a48ffb228c45282b48feb1db439944d389a6130436147f391ee23e415c466789a61aa21d1c3a30ccd175e12385d68fc704e40cd47dd937e131c0f084ae8fb707940f182b28fa3091c04180dc8f930a1c140425384a61c523dac14d0db11ece0ce87b1836a06e415b45af8b5e26ea3d7c247026206523d6c5c10d290dce1b9888f13711eae04789b88f53229c45482b48f4f08e413086f885130a1c14487a5937221fc2f0479f8c5e1c8c38b464f8c761734387463f8c9e18fc38b479d847e07c23cdc0e513ce037a235cda91b0a11aa3cccd5f1ae11e5e69a8d4e8f2b34d46a447539a1a348a39ecce119ed10b66708cfc87870f0c216473998823152329cc4118b518c629c8c2a8c53305c6154627982e30c221cc439180d05de0bb8be28c432f2c5f1460182ee2f722cccbcb17b915d62a086311885150629c8629185914e629c8627183114e621c8621181110e61ff843917e50ffe0bb83ff17bd0c6e15e801109060c6a0bbc3d102ee2f3228ac685039a194a288c639114a0afc30885fb0a8102762d3874d013913a63a9873c89cf226c2cc438b93321ce2050c38b01410a562748294885f145427342a98a2a0aa21bbc51106ed0a462888290863f0c7c2174395863e2d641ca860116e10f4618f83d10aea2d6a262c539098918ae31584c48c8f14e432347938c56191a3c8cdd11bc11e3e6e78de08f1b37446ef478b9b9e377a3c4cdaf1b7d1e1e6d78dbc8efb35f423c47759aae35b23b4cd551ad91d9e6ab8d6a8ecb35546b547639a56350a3b0cd031a311d7e6828d1a8ebb0d04676433f98c20cfa3adcc63067d1d6661c8c4c8eaf30dc62647559872313a32fcc0f1845002e0058bfe88c7002c5fe442f96b20f4218fc42f063e2cca217cb2f168d0f2e71983ca87db38cc71b4347868e2f9a1d9c34717c9002e1a3800b17d10d861d98bce868f197c1f68463085e0d841a38b968cbf0ecc5e9465187662f421e5ce35079514de7138536898b385c26246479c2a1312322ce130cbd1906708865e8a7337b429c462b9bd614e22ffcde70bfd17f66f285fc88f3362c23c44779b1211da2b3cd870ace18ac6c945678ace367a1a0ccaf0681117e656845e88b732ac22d442d994e10b219fcc75067d10a6638842887cf31bc1f343c398d60f0a318cc290c533054313cc050c432fbc21ccbdb07ff05dc5e443d196de0e520bbc60102ee10e41ff8b8f16da0f420bbc177177518065ab8575965e2d0a1c2cac3070911ee5608384879711ec1e586291c810f2e1e58e4888f711ec2ba86291c7d15d61e58e468a7315d470085391bed15d62ba8e0a8bff17fc6ff85391be917fe2ba8e088bfb17f46fe85391be517f62ba8e0688f311e43158d9688f3159c6d1447788ee18ac6ca44778ace3682235c46b0c563642235c5671b390d062358477068232fa23bc641199911ae3188cda88bf117c2358341197911ae3208cca88bf18c466c445b88b6117c1a08cba88bf1904664445b8c62335a216c42d08b60d0465c445b8c82331a216c63119a90cfe19f842d0ca2320a216c645192110a623c84290ca23202214c645191d0f9e23b83e70ca231fa1f3c64519190f0e23583c30ca231f21e1c64519150ece1d9845f06c22e4c21643b382ee2efa1cac39508b610a41f38b90872b05dc5de43858786188431383b3070a0e5432345bd9bf20fdc6fd4389871226da2b9c9210ae50e3626184d509a20e322c6c2bd013217f2095c2bf02f205340954581857a16342c0407d857a020c03e45778e9215221cfc2bf073e))) (q (ReplayFast.packedGroup 6 0x122424e84a3094224e4510894112be256c09a85c7143e1d0c4204a1f82e6114412386d907ba00ac0378a1e9443128c24484a1093a006449c894112b604d41eb8450943f034415b49ef81960bcc15b4941937225044f383371412257414589ef126d25064dc808f067124de0b984510266149436c8073056e00ac125867e9003006428484890942200449b8941100224dc284896c928326e43d1886f1112023c19c48019002006428484890942250450f808f12da1e8c1f18338943f25b44dc48018fd6200250dc7450db526663a1864e900326044a6455f80ae157a1f1c88910dd05164dd870914ae1bf200cc50907c600640a288010a6626e43ef896c900304d40a280190a120f8c4dc87df057e122424e84a312da0ad440087431081150e1fb8465104e150a400c9b90fbe05cc36c8a170b8e01bc5048247133202444ad8800942f26e443f87df12be285a50cc04f0ad92666228802b13320f5a50bc80b0b161784228877907ad27fe4858003056d1e164dd82e305ce0fdc3c286f893ef1a9c4af894c91931abc4bf894c828b1e8400c850907c626e43ef887f10dd00661f180190b9a172c26682bf056a26e43ef878111910096027810280330f8c27f85050912127425184510b9a172c4dc87df00321ea44ad86af1302253200cc9bb0b9216fc2e789f70122006435389ff00ce01a40a2874307ba036409085f708021e7c243802b133e091401249ff826a1b640b949f78b9a0afc2e582b513721f7c41e858481db1bec371402581e6272200cc9bb002a004409a83dd07ae07cc06c81210bee101c2008243090e272407680f312b2009414781030ada0a4c00c809a8b0b26e443f858491931e8446449ed80060ae245ac9bb028a1b6403b831087c7122424e84a308a222d421a89f70b9a0afc2e582b50b8627fc03387a107c61e844f6860087c70f5c1ee828d07c626ec26689f493ff1b6409849f7916a10d4228808f0912127425186af0cfe27dc3a1884093eb1e0439949ed8f0214d44db48b588a2023c244849d094627fc21d88b493a71c8c09a89e88feb229c3fa49cf8f0227d245ac8b514121a9c4e048b593da16fc2e78a0902621b644e789d307ae0f744ee8325019e01cc45a49ed8262282435386d913da19fa504c1311407091c0f949ff82e6110a4fcc5bf110e21ba4fbc13104961b644e981f28feb1e843fa49f58f060fca4f9c2f7139127be35387230cfd274e034806713a527b6034806713d21c8c39489d38056066c03689d293d3093c0f949e58e9a1abc42049df9282147431a871093b71e043c183fc93b3222443f833493af0ad4266878113ab1e8439949d380ce0adc06780d9139e0f624e8c245134d273e30b895d0d4e1fac4c0894d114226ec3a1815109f6168c32787a8939b26dc17289e305d1271e3a1864e938b22844e1c97d129926d612589b493831d0c3cf49b5826200aa023c0ff008e03ea2e1c5cd0a3916863e081b104e60ae2207c5c30b41074e243840f129107365f58bed039a074c15b407583e601d40fb49b38c2e18541884949821a043c4e4491780c2016c0f84531937e25fc29847dd937e245c1dc87dd0bdd245e4df84c70e6a12cc0ef84828fbb120c3ee42a1854226da45bc11107a122c626189168c57131c19a435191120e241a888768a43172429046018f521fd221cc5bf0cfd0e1645b8bd9070a2d043008593128a10e22dec5bd0c551df6458877c88d72524458846a8bfb16f42fe45679162159a328c8b70ca10f0e44783c288b7223c22d4575916e0e142ba8c5a88bf223c22f475d911e1d721d9c8b707650d8645b836082ef0e1445b8176868f22dc1a34631916e0e143184541916e0e142a049b1870a22dc30049af870a22dc2ba8c54935b22dc1c2843887ff22dc1c283fe87a322dc1c283d081eb22dc1c280f48a7322dc1c285391861197e005865e8f2716f43c944c58b7a1312323c5bd0c8d17fe2de85fe8f1325243c4478792921e1a23bc8b108ed11e64588d7f08f126ae4a48daa935325246d6428d8ef20a344dc49a7821600ec07249a582a21b624d1c2b70bee0a2c1ec402b832a00ac0cd49a193720ad43f2876b0bc1267e07189dd01c1267637a8a690de51f963f287e70569266e05e81009333033c15b4997937a11b40bd843c932b30ec11f8c3c93270a844194991937e1abc4c086d0931f167c416498392fe185437145e596d617945b44977848e03724b8c08f012217824b6c7a312c321fc437495981be2794071455d89a215724aaccf31a2e254e67d8cdd19c9253e29b86410ab2251a231c6dd14be1b6a20ac8fb082a26ea005c8b708c6002c5ec81bc80170ecc0054949937a36941d38da6916f2e2c09f8b8c8b7b16f44de488f911e22dc4dc49479c720f2a3b8c771137111262328448928b19bc5e3494388ca0fca498c03908a2243609e81948097012c01b80349217243448582b88fc706d43f1411196d604445b4426984d2146a497c36906c90b1e43f82c6925b014c495c03900691eee143892884d71eec13587b892530a74140492784e60994416492581b20d3c15b426984d21be248fc451087d247603c82b6823b04743e0491b85e20ada48bc4e10969025604a889a9223112c4e449098cee0ae2482cddb1bba14ec6e08dc68abb023c469439598761bec61e431f82920fea07ac31f01ea) (q (ReplayFast.packedGroup 6 0x1dac075873294ab02fc28e886c8fe31fc42784a53873226ea50ac08f03e527ae24682b90efe20ca4d4c1f913d607ea4b2c7eb112a21b23acc96505fd1d563ac8755187630f46198a15184d1f3e43f87df10f11eae26a895b0f551e264df86a914ce1b123becd070f9e342223cc77d0f11116e23c878887cf0f9c22d43b387662fe2447c34717f51e264d4878888bf26a46dd434188be223c1a08cee947b117c675478588be33a22c2c9b910fe1dac3d085a10b09146628c8784904b008441240e38216029c071460182be1802109c213137524b63ef89f68d431f5c35047bb817624b22abc5530aae25da1cec39d0f7515e62bc89bc901b05b440643cf937613841e7431b801a0c6a4b9c4d512e505be1618a3c80a301440b7440f8fda103a3fac7f70fe901b6212806c933b26744dc439381220e4a310c6510c41294604b8100946f1a7c51b4a4f92fa1b12526c95f0d85292e4c086c294930ebc1d882b2948b1a9c3544a41937e17bc2554a3f8bde0a0238dc5bf0e861abc38d4a3d875e24a223bcd7908ed28ee3eb8981105d28e613482b88c07180c45746a192be1a8451243a987520eac1594a378b161de251ac38306c9278608089e102051e1e3be878682df02ec0b7892a946717444dd4a2d87fe26b42c981bd17b1274e4e98657137128ae08089e302090116022804903ed26ae6b18567935635d42b347998e561e62514c9ed0e1d288643f8654942f017c03281f69213016c03081f68cf719ec48449ed8d5a1aac15a49df8042007c00b85dd1049274e6ac834f1ab5270e010801f0231092e12587998e26299438842f985f226da235c79908d5268631787430e2d16ae3d185aa92c31c3c5248716928f1b8452a86de928326ec203814b11dd15be34f85a30add24fe06982b6927b07cc02e81f8924b35644928d5a926f309c32c8915985e3112488c4d1011e07f245bcb41116d24063ae8c5d0ec210a42b5845f0eca33a43be8cff0f0e34543c58d290f2634f429b8d51128e359c2ac88979af2190423b85ff1352225a47dc03b0372067a460c877149621b2412c4871181177611285dc8f5f0fcc06383fa8cef19dc30486728f5726fc27081dd09591ad62d186b509f51dee3f487ed05691de63f685a30d291b5e15a85330b961c3a1f4c10d021e0fa424345358b9214d2325c44f1221173e625864b184e30ba2d4c87f0fbe25b42d482b48a6b1fac44a86708a530e243f58670893b1f7c4b04395872a233c15c44219ba6375420d842085430a8429441ef83de1b8410b882c881313344e140db805a00c406d40a7817202ec159406d8812108c4dd82b7120227b2034c9a91b71006609a80a700d2128424e84890a120064357806d0946173c3f585348b9f1b5c3bc82bf0cfe274c2e78091137225b415a85a30d291de60b9845107ba108c21282b700761eba36bc2bf0fbe26e4200893713be173e04789d28b871c9c48a86d68a6b01a429a84890d5e128c2e1895d12b61eac4f4867e8b8726044a64535814e127435784a3127604d429a84a3093a12243578069014e24f42e182bf0f460ad409a8935134211441eb83dd01a21de449b8a168b8701a4284893d0942122400c872910dd14d645085cf1375029e03484a10912142400c87290b5101a6250848900321ca428485cb057e173415a87a10942124c24e8489003225042e186af00da128c43b8069115626ec20480a700ce23bc4db40a7857e24ec49a85c3093a122427f85050946268405340698e6626dc29a87810c2e019c0348825104e26ec4d287430db51ca643f87ab1001150e2d4886f0f4614ca209c08f0bd508e64dd846707f5074e20988fb137501b625084a3093a1224284850509fe006411c8135127e24ec49e8935134205cc22886d9014e19fc1258a210ce2185c22887290056066c03682b7080221fc4b6886f03a60b2c4db877b0a86110a510c1f30ef2157404885eb07ad27c62e685cb0569173e0b982bf0db2269430b89990e860ad42d186da880326e41458a1e83a713343d489bb0bee0f72053c1730db2185c22885cf0b9217342e584cd0f5226ec2d883dd07ae26943a185f70802074c3bc8463007600ac2d38199014e009c201810306fe26da4d0c93f127a24d400c85090912128c25089c11342172c338867f13a6023c04889b9133a207c34a49a1934225044ed8a0893430afc33f89d3011e02444dc887f12da26824edc08f01221e9245ac0fb13e203f2400c88910fe0ce23c1c81f102d1dee2e583630b0227a211cc2390942124c00c82bf1002170c2e685cb056a12742448941136e128c3bd87a10e651dee29a87810ef61e0c30b806700d226ec45a8981134a11943a189db0a261abc068859f0dc60adc00182b90dd61bec2e342398942124c2848019057e20042e185cd0b960ad424e8489128226dc2518a1f144228a411c85350f02185c03489bb134a1d0c289882710fe21da514c4a10912006415f88010b8617342e582b512821e843994a2593022532510c2bf056a26dc03385350f421cca4e7c3f708ca26ec4be87088a6b273c3c085349283173415f85cb056a0a343b58a1e900328844a082bf1002147424484a30ef21a9c4c0894c8ef32824047809113721de43d24a219282142440080190912128450f82bf0a3a21fc2d485331302253250fc9b9067a279c19b49418032) (ReplayFast.packedGroup 6 0x2bae575858f18892d1e05f870e839307244e44b45880e0fa44744b4398ba10a259fc69b0e4a1c520fcc13d03f12cf65fa8afa96770e6c57645158a2a2fb259ccd1115fd2cde0ef81e105652cd61c4835b10ed2cce01e87b88847108c6ea49fb83ea27ec0fb47cb8b2630723bec5930c5119166838d090efa1f2c4e545598c8a1562598cce719f52cbe3148ad0965b344457f8d3885e3341c1788d0884272274109489795f214dc69e83ed1aa20f2c6b388970ab12cae56f800507292ca65f58bed039a0b343424aeb983a2baa51cc0691c1e28e246ac8d513752c9e1f38c1d18b22bae6138937185e2baa592cd4d13552c8e62c83e6964301240fe4b1f8b2630746174081810217c253dc5dd03f928e66e58ddb129f17fc4a74249849229ea109c2131471108e2118425056d23a64ac803b11d2267a0e9cdd303a6375258ec25701fd1ed60f187b4963725242b84b19800227c258bca8513e104a62b688b502522522533c56114cd2c563a4854f14c21c4a589ca4309292c461b5830089b3136425c87348ea71cf43a942678ed627d2131c26704c615ea587c83b133929164df895f14892c36243856c8e971d2c3694b0b8d5e2682584c1350db12c1e3598b058c1e09c2581c6a31581263e41d898e8b131ab42c44ae197b22b822c4c5a30b112b864d88ae096031e1c3c54aa183be28b246fc7d71541235646f862504d2235436d4ae18b26251450046858d0a1a3415c43b182620ec256fcc3b15b630f2516c1310db123fe16682b8890b04f451641d5890a075415c48fd91fa23fc4e5429f853e0aca320c6410ab12b3625b84bb139116e62dc889510e928b626a895b07ad240656f8ae1120128065008acd14590e165668a0107091d4e56f87528aeb2b3450085748ec72b7c3b1456b95be15aa0bbcacd02ed18c65668a010c6115065668a010a8126c656689b0935f2b3450089ae935b2b3450089ac87ff2b341ff40f5959a03d22c9ca010b2514e65008acd0a71197e500865e801728040058c0f184914de57085368ab32b842ac4aff95be349a57eca0118192bee5008c0a95f32b7c6944af789aa130c3544af5937e12cc50984aa95e726ec30588f90a8d2bc6358867e911b1bac4464aef82661b62576c13d09860f5a0a1c1430db1253e5708647129d242e2c78c2683a7074c166890a95d7311c609862895d3256c04789b8955708dc4e446538ca60f9a49fc1351555018e06c807b056d00c60318031127d2b9e3bb8a6c95cb26fc3ef8a4c95c704f45554ae19c4226347114adf9a3a1fbc68f4add986a173a470c617131a2384477455f8abe26da333c4c1137e13543338a7f0d852b6e11f8ad984760ada3dac1330f69280660086b118050f6e1ef8a0107b52b5e6e38abd9ac62af256ac0691b952b4e24d857a902305d44084ad18e720f0a0fcc4c303f12b3e1d084c3119909de1338277028922de5668b5502220ffa415c82d14ee20aa095c13502551f963f289b887a32b341e888b6959b2cac05f8b2c95971e1467f49d58fd2275223fc45308fd233622888cc959304f453946a38d461a9415a45e5805a0b821e8c3d101ea17945aa4a6d937221fc2bd46f58122023c37a45478a8e29b428d4ac782f205ec24b4ac582ea05cc24b48558e9e215227ec2b7051613f2561c10b15652b06392867e957f0f9c6228c58957b159c6da4ab7956e1b4255dc95901ca22244b8433d82660f5a02fc33500be0cf2447c151073d0f9e44783e68787223c1e14429911e10a23adc88f0eb50cfe447833e87ab134409e83d5144e0f5a55cc9b912be178255bca630d892ad62dc888710f112f625e8300956700ec3cd4ab18c7215da557c9bd075a110a2d6c7a30b5924064478c210eaa30cc19f87fb120128963f58a24955b26f41cc821188a2110a102c211040a196a27ac9bf0fbe13d2472c9bf0fd61b423ffc13b080e0f723fdcc490b9e196447241178236045c1ee41d783ae1ffc3fd85a0955713440f941d383a6105415b43a7874e26f2386c98d09c21c32471c8e3148e237a34ccbeb0d322fb24ffc41513fd29ee25f83008df326ec37c8a7b0e192aa634d89c0954f185c35a4aa59ba637544818a809547341c68480e912352a864ad89c4953f26f444c8a070af9150e2a186b713e1059e0b381690ee12a7638f872d13952a6e00282b893ff074c4ff4a998112039a54bc9bb1286119403983fc93d712344f5859f09dd2a5603b83de95271abc53549df8112277a4a1c94313752a46114822313912a3e04b8a2a951b093c38b49e3936e0ba44f182e48e831c743a087169517341c2f68d08951326dc239805705bd2a1e3078270950b184c13844f7937611cc27b4a8389aa130436a488f98ce093c6324347911e0d1c5068be0868f0d1c5fc4a0d97d62fb45068bd89503374c0368dd494eb13544ad8338876307641d889a494e7023c12381f3141f283c0f84a7187ee119428d43e386d20f8a1b2c36506d60d9c4e44a6b8e8618f43874a6990fe222440080cf06690a6614c828089ef26ec27084f694cf1e8c0c0485d937e120c42e4899875a226252fc1750f751716053831a8a47148c4df45c18b82171415a41bb936e015c1c182de836f06ec0db89c88b13162434a4a59905229c44154a57856e177404689099212285c02280b68e672f1c3108bf517ee06f45ec859881d7)))) (q (q (ReplayFast.packedGroup 6 0x2ddc40a82b50576299c24a87f315e6182c1d388a110ce05cc5628223052e12a42a2829f0e190d9605e8a3484471d245a941f3936e10c44de8263086e001c4dd81f30c02287411183b90865088e2638af506120c2c40884c703ba1cd44b7877713b6091c219813106ca2a820f9ca1d12de26ec43f83f7101607cc1d38af3044612521b2c20703f9088e28885ab16f22ddc5bf41f390fe202c3bb8afb12de26ec4338a07102614442d58b7910ee2ddc15a881b03021254305881d0df1060e51e8cfe800f26dc4de81f304c610c450e846908ba07741238777017a297c1c1884f09b2256c4ed8883097212fc2458365044609540fd80070306235226cc383143a297c05e846908ba0774123877709b2219c5628b670dea29041b289db097e088c12a854691ab062c2d9488383ba28244fd8497044608a41b2484f83ba0ee42f7849716cd151e0fd8183000d07ce13181dd03e6091c0478ae28867131c0ee8a5f09062d9c52041f384c61ddc4418437137610c44de8601136e098c0ee83f709aa213c0ba817308661cd44c681f30122020c15980010a8d220e4ed84c303e51c265a68a8a8a8f1ddc43f86f7137622cc45f85470e12184440d89f110e507ce0ee8247027a07ca427c9bd08620e84433482780061232300c87f0c011bd650e84d512b62dc452084330f751bae0f28544897b093c4d34437937a11944db425184a212f210ec6090dd60872140c83b1105098e4de83a10dea26ec4de88270b021d0c30a887f0eee0fdc21888d502ea281c0b98437158a204c1a4889d0ce6262c37c82a10502213c15981e100fa21745b885a71196098c5a848d5937a1bd421888d496a31b7410582b891ab0fdc46a89bb10fe1ddc4db85b308a61ee40d88b790e8626ec30a84b313122054196817f16e5209e4de86f510fe0fdc41388d510dd227e40a889e904f17343a189bb0c2a21fc46a898910ee2de437c882716a11bd64de8465136d12fe25f86f48dcb291c3724b838bb210e25c0c17314592dfe40a8a67056917b616785ec96fb1fcc3fe851a8b03256c2c048d58f4623544dd4b7b8c2a2274339868105712de64518266876305cc1d84b0199ce337458048d589661ff44dd87a1096616b43a186151312205446a4b778b9a172c4f887fd0edf1dbc4fa4b758bea09c246ac89d11a92dce3fe89ed11a92dc626a895b09552dbe353872508711c6634d87430e312db63bf86f896d7256c5124937848a1e6a10ec6e5148e0872341c93716451a063408683139528be51784aa96d303d42cc48f999fe237e68a8900917b35143ca47a7898e023c0fb46f589722522300c8df0a861e843c086008cbb205458a40df81ca037c3cd80910cb9160645088c8886326f4218842715da26f42c0869b0a12271c5b489bb0a22185443f83f70dea1a6c4e389bb0a22172c4f887fd0f42099a37ac86f1376262451b87a7056916064de858108da26da2c0c247137a2da44dd86150e8614241fb89890df21e042c089bb07ee18544c486f9136e1e043a187770b9a172c4f889ed0ffa205447c8a710e2e2274138848d11aa04fc45e86f503ba2b9c26389e88b0325b433889ed1036209c387852d0dce20540ee822b0b0207dc26a84c715cd2bae6098c1b0c4e2baa5b4c9bd08ca26da58ecd531acd2c062168aff19e61cf257ec2bf13e10f0e609854115a2242c1e14afb90fe29b4521ca430ded2be60d089ec8b1316ec2c44aab987630f43118aaa8a2b14545f547918a7636c450c87910ece2c024ffcdd313fe375252bc3e901fd253e5f5868517d91e4629d8e0f0f260fb41e586410bfe376c6e5806908ee359c6a28d508eb7117c6e5853b1bb61e444a745c58022004c2e240eb8f42058407543418eb60d0219fc33f06811d763ad875c8a6f0cfc3ae43ed8a6e0fb23b1caf90ec5286657c8d3e92032be469e43b387662bf21a3c34715f910a662f842891332fdc57d4825801624023daca57137d136626c89be8e6f22644de4529870614a2316c01f104918060ad86008a03093c39b43ab87561ed2180c5010601151e2a389ba8c0718b430148038d5622943098802872301641c842a585420a92031c06500c506e601d810b03720134038441d883a107c2434a1392922c744e4499b9292266a259c6ad0b461d0c29642c18216286214bc383017a26fc0f281e31426125c16082b3096621fc14084d5092a0b7414b82cf161915860f0808303e506062b0818096cf020c2a24b65848e234a5b1c08313d123f647e8dd49437169450d48f9937623e4303854696c3130c2554b5f9ace35146a849af852e0a02398c48701fd1636043858c8103024c04043c3935e0f0a390c7310e421532211c4231ba52d464f6852c930b26243a18b508e9726143a54b5d8e861a6c3874b139a8a35322bac17f0cd50f9e2ba83e694af13042418af48753130c1d484aa890312042638a5682cf2c4c0b34b5b8106234e26188d296b3164c3134b578c522ca42c94b538aca19aa3a7c9890b4a1d3c5a8c61508c52d3e46e88d908c506660cd89dd03311cce3998afa95ff344c57f49fd8e9a1c5a25dc48713c111663a1896087bf1964622436b87be27f41ec430188b212ec1b5825106012d361678aa28e731ce41e147b582da1ed25a5c5a706c51b1e36386c90de515263a285489693117c6e547398efa1ce2036c90300d9) (q (ReplayFast.packedGroup 6 0x2aa4025411b89860bec17a82b70236219409d83dc834720bc236805713d60b143e982cb10fe21dc1c48b0f0fe202ac26183a1005a0a34255832f0e6a0a3c1498291055210bc18a8313057a010c07d810304b2097412b8109021e042c24382c50fa62634165887f10ee0e243f884c3074211b44f7813b059e21fc3e982cb08da0b440d184530c961f040d8811f0f8e215c2e341a3888a06a40d1816b09ca17dc3ff83f912322de4401887d0f7127be17082a309ae192c222817093d711b41d08451088605c20b5c11b023e05aa4c5c40d0822284a406c1df10190be60de8b3c85eb015c17c82f5142525fe6f18824872f043c1cb49159bc617fa25dc8030b9616ac25d46df851a0cac04783788dbb1b7453286de90cb135c25d89ba8bdb078403e44bb8fa6200c5bb447b811203921bcc0e108f6121c2f687b6852b0dd414a8378858f1f4c05e886b10ca0b1c4198a59091a169c16784ba92130a4415348af8112242243ac2a105bd20be2e488950e8a1f4c43f88410b5a21e23f8c1df03c219f2197c32f064212aa398c87f0b5621d2391cc1b122a2c8a016c3a10c5e00b2278c4cd13e913be43f85ab166906ee1758730809704ec2e3807b07b901161758b0c805b06ec02285bf017e262c02b87df051a11b443f86af005a0b2c43b838900961d3412c8717049e1c8c4c08b0f098613bc16586af0b96173426689f513e20afc2788a8489df26ec2f9867d03c2020c03a865b090e278407280490bc9012e0dd887f0fbe00b41658877071201142e585cd017e262c02b828d08da22d402380ff0b4e043c0868ac7161e012c24384c309de172c2e684c313020b2c35787df099a27d44f882bf0c2619f436f81e104761a82277c9bb0b5e137427787fe8bcb0adc1e682a10bc917ce0bc81df029e2c22278c67d027e1582277c4d70c950f3624382b713c2000c2d381ef106e20aa016c02d06f9012e26189810d5e07740258225027627042e3404b817e015c3ef8487009615b451584f70712169c150882885d702c406582ea81f30424547404b817e121c15b856d1456000c1c485a709de1fc44f84045805a1f7c510846d087a05c2016ca510d5e172c05f84a30912124c250898b0fbe21fc016874d04b21c5c12787231302012c12c874d08da02240848045127a196c4f083cd078a08fc59a85b50dc616ac0d4861311dd012e00c804b0cfa01f42b085a7013a0f14289861511dd012e236898b14fe00b412c82570e9a02fc2518493094213fc28280570032012c00c87df130221fc35785cb0b9a128c24484cd01f20e2459a85ab0d42184c37188af15b6000c4f540f98b9a172c26686af08da0b7c27882a10ac203ac09f8b16809726ec2d782b70be60dfc07c840300fa0ff447780a90352012a2f9c5af08da29fc12b80570abe26ec24389ef0206100c04e88ee8097012c15945af95e626ea278c6af0b96173423684cd12fe0b7c05885cd017e0a8405480eb056627c40bd8613150a012c3718ad9063100b60dd887f0b96173405f84a30912124c27f85051316015c3ef846d158e2be401682cb08562cd407f8b0f09e22c42016c1bb1316141427f84930912128c05f85cd0b9611b457c828d14fe172c2368057017e16fc2518489092613fc28284f113762bcc4dd898110fe1abc24980570fbe121c15b80ff020a000c1c4837f166a169c41785ab1052123415085f313c616bc543802d080624d455d4b11890e1ffc4dd4b0f8162032c1704af9930221fc35780570fbe02240848047020a0e241bf8b350b4e01242d5882905421a844dd85af08060f1412181fc8d431334350831915092bce0a4840711dd2b1e35787a916d52aee1218aba89e3260435785cb0b9a13343508ac70c6e21fc2e580bf0fbe121c15b80ff09e215c2563cac7003604ec2e38adb0c492b1e43f85cb017e1f7c24382b701fe13c40824637844a18da278c00307122cd42d385ab09df21fc2e585cd0fbe13344be84f109de150c2468aa18c0e22ba53fc0b10196278a528c6af0e861c3a50bc46d132e261c21e498b837614d24c3c179056518de09d85c683770b14284846d074206ec563843c8377130c1d086af0a120b14236843d088e265c0bc8637089e112c05e854907060d9402b892f06ce06ec05480b1051e0acc14981e1055212d415184d709ba284a4c1c6c314fe1aa2486c10914a123e639287118b7e1c4246acc450851220e37d8a9b15b5214e40a8b5c909f1e1447c4789927a0ada3a8ca17056d0fde1fb89bc8e332d0445b470d8036005c00e819c8df334543b146f5878618c432c8ad08da71ddc576425f84be2be2305c7770f7114be1d08866840326ec4bf86150a5e260c44e81c50401164646789950a2915ee3a1824f0e2d151e55182cd15151516246868b0781146e44989870ea21b4a134c2471219080628d826904020ae21f0c451027a13441f044d98f521e22267c7270e2d0fb62678b1087970fb41e544bf8c1e27c225cc5a713c110de26688c8800f001c1d0845115d910ce39285bf0e310a7e20485cb10e50a5e4be892d10de22b445589f084c7078c447421d8e861a6c10e422392de164458741f3919616842bd4007937a001c23689b6800f26dc21889bd03e628740038369060a0d92003c9bd000e10dc218826303e621fc42d80911376144440585ab12de214c50e83f716f2) (ReplayFast.packedGroup 6 0xc5618a848686db032445a432f8fbe160218fc56b0ec903261c4838301910c564dd898b063d0c4e2ee82f315210bc60b887b103650bae52f82b285a330ec61e862315be08dc17989f2858f1f4c0c742a98fa6225439840e996722c0417880e915be2b4214ac7d312c620e457341a789be0e1c348417991461dba0b5c2cb10fe21da0a4c24f02f102be4c4898e808b27b450d404185360ada016c02d008a0b14165828d008226fc24e85cb0b9a21fc3ef83a7073226ec4be84f10a861862020c02d008a0b2c16289bf0fbe21fc43b849d0b9a172c32b8d4513f22d041e88651068e002c3a38b55022205dc17c8c210eaa11b41c48057161e33cc05f8cdd1ade38340958c270d5e26440508531015e2604619838d12be26ec6e18db10ff6378c609853b0eba306c617816b18260b2c16287df10fe1d1c4c0838d08da015c587808300820b2c162887f0e8e04ac6138b4107a22d54088865102ee0be460d8c2f19ba0d1c0058c210eaa30cc3fd875d137614ec6d88dc30cae35142368057161e33cc6b7828d0e9a31445a1878519fe1d7c17a8d2f0656052443f89e112b2024c01e85e50f72114c3ff4041916a03fc020848700ea093c585416b8cfa0afc4f88c51047a2d0c3c28cff0ebe0bd46978805105a169c45a81030293095c12e89bb090e043c0a485af0ffe04ec32581a702d504ae02b8259025622d404c867c847326fc35384f4844b26fc353895f130508562ee88af056d07664be86188257076409540af937e256c26c40458c5e0112050c9bf0d5e292a03ec215041e171a022c239005a01f414a83a5074e26fc4be86190d621f5c36284d5148a02bc050846d0c6e011401689bf04720e9c14a897d0c321ae435b828e808b015c053822500890a5611c839913750a3e2e488950b561f3a11cc46d0345089643f89bf0a522cd42e685cb0f4213342998618842326fc3538a4c83eb24241474179941e27a20a0c1711559049611381f480fb028401689bf0fae0a34236887f0422015c03e83a7015e29141cc83a507760ef44dd80a712fa239435886b70d72171c2d5822513ea01141c1854280fb21fc01689bf0fae0a3423681410486111c1df844b089e04944be817900ae21fc45588ad099a27c415e847d00f905e647286b70d7214cc2d589f4824b11b421e817900ae26ec0928153015208e450b80a709b6138c04c8b1a84871e8c1b64211937e172444a87cf0f461e842998243074e0844472424388da10f40b8421192fa294a0ddc07703e104964dd815307f1028601689bf0d5e02843a18b46814300b44df87d70552090c236805705be0a844c086af0d86256c10884d511ca0e9c05086af115622b44f88743108102864dd812508a602841898116824b3144168887f08da00b4154805704860bac4df89810d5e1f5c361895b042206ec2af8125051a0b7c1508de319e635bc4c7811119ba2d5407a8651068e36c461386571a8a38344dd8dc30a761d0c4b082c71682023c04481771a5e0f3417c8825059e2a2a092c125052906ee01689bf13021f5c236805705be0a844c786af0d86256c108895112ae135447283a7017a06ec22980a11226045c15e8313137622ac45689f10b5621043e7873f09910c4e236805705d61d0c3ff83cd090e1542121ccdd005a26fc4c086af15ca304c32f82a916aa03d43288347183e1d546138c3302220e243eb887f070614f45a0817705f21fec3ae8c1b185e1b0c4ad85290b96173429889bb0a76370c6f1846d14fe33cc05f8d6f06fe0e1c16880571b62135447283a70cae35147068c5116861e1467f875f04860cac09283750a1a0ddc287424385ea34bc1988805132628ec4e685a70b3e090c22987ff090e041418a80e084870cc44dd828d0dbe0b1c121824d0e9a100c515831307f10c563a68a8c8627052424342f599e620942b580e90eca2b7c3c38c450f162c8c3c98955112d0b4601689bf13021abc47283a706f90b1e4b08717049e0de214ac32b01ee0a5414741bb80ae0bac146887f10ea02f416389e501f606ec2d382cf1056296443185a0855326fc3578548854f000c56d4293803219f2148c7cd07810a063e98280842302a416f41a98b9628da0d1c1710421063e44a85c90ce105ee3d086a28283114c223411b892a1234521411782f6261a050c453088501f62368a1701520b7a016c9eb05960b143e989f913d61f4c01680bf144100b6417846d00ae27ac16287d3059621fc43b8389161e1fc405584c3074200b40d1842b0caa06a44f581a31bc60b1443f87d30caa10ec21584ff0a0a20bc5aa80f516821944088817705f2314414682cb023a11b402b887707122c3c6798d6f0fe20b2405583a1005a123c4c680a116ce020403e85a70236341c1708117131a0a8441587d3131e0a3443f811d124e337426183ef1b861d0c0a082cf0ffe24642d041418fa62d5407a8651068e30846138c330ff62d0c3c2800b0eaa14dc67f875f1a2a1d8c32b84c3079a0adc34d800318260e5460d8c2f188a2c8c6728cfb16721e441e98561048d045e4dd82a309760a9c155829109d60a3c272832b022e04ec2438959031d02864c687d309860e8415982bf025617cc584813513e226ec30b814116f2121c08b80ff13c213943a685a709da118c050860d013506a62858321051e0a4418a83130086040c24385af0976))) (q (ReplayFast.packedGroup 6 0x123c1238acf009604f404880890c360adc41d800300761dc4036860714e227340198603032503b64dd8943152e11944e683fd097626dc4dd8465015603b40b88aac81db02ac4db846514fe16fc2438001017e041c30b887f0fbe150c146801501da172c2e68ac681db0a1c1e280ed15f62ae441e8091133e03dc1ba840306f609140ab89a702aa12e415b40ed8fbe123c27285c7062625c4499874301d91396228848f159e2cec0488089051a17dc413861a897702a44db89bb08ca0ff405587df14fe2a5c000887f0a8614a416f804f056e19fc127887f051a1f7c14383c5127a1b2c55c44b9845a18b222cc95b103a207c403894d0d2a1ea2220c46d0345108e2c585a887cf14441f2813f0bf10f96308889e87bf091c2ee8215026e171a191c489024a14242508a31002a004c3ef8601136e26ec33e8928824b04f42fc408d8912128c00c8131011a049213ac4e5137d099613282750df9010e02187c306450f6634e8b0487a7306c61a87fa80bb019402e83368787114409e87b102e206621dfc4510fc50eee0a78aee815f0f443288be1167a307429c83df015d0e5640a845886cb0da41b2438d8d4a1a52197c44d08810be647e8dd285eb020c24742e185161ec2155cb55022226c2151c3990bee2332148c9bd0732119c222423f936e0b8450e82e683df26e43f0880a82771abc368412b937e25f44724115848e24c2026c5f70806013412b811501fd04765a08b5502220f0a06acdc30eb626ea057c3d10ca22f8459e85990b262bac609854107ce242c329409f8d62210204dc5ad14d5010e3df87c5064500b65548395005a1f4c510402d805a0e9c1cc89bb074219e2016c39505860b2404d82c50b96173402184cd0b921f7c0b583890cf22cdc3578af7065e015c05f82cb005a11b4133863313e20afc54286a10cfa04fc5b183d9077601ec24380d5018e0b8204dc043072a0b142e487df02d60e242df846d059604ac3578c27137614ec6e18b5501ea19441a38111168205dc17c80570b9a172c43f8d6f005a351432b8ac71122224c4c08db1071a04ec04d89bb13020e3416182c9166e17cc33e8083091d026e70686c312ae25446f189a119e602fc66e824f0e3e2a743228c5112262094697808f1012047427687b880870e5416285c9005a0b242e685bf137e1f4c0b5838907ca04ac6138c5105862cdc7078b5501ea04445a0865102ee0be443f8d6f0596351432b84bb1b6207bc0218dc1054627b43c0876b015e04746f1809b059e007c54082f4813737046798db11a8a0b142e485bf0256309c4df84c318a20b0c1648b371c1e2d5407a8111168219440bb82f9068e015c05f8cdd1ade11b41df89bf09860b0c1648b370136024c148860c813726fc26182c305922cdc17d82e10136020c247409b858619f404d8135013e0f64155823e877f27840858109090e108c55182fb104a0b8469780c706360a441ec42a383de2682148c1350cf908fe06382a2808700b41ca82c50b9a17244df87d302d60e2409584bb098602fc43f82cb0be604ec33e823f13da010c1e9423f93120e54162816b0712172402b85cb017e21fc165846d047e1c2c25c8632847f1d0c38b41ef805a0e5416285c90b7e26fc3e98cf302d60e241f2812b097636c44c488930cae351461384c318a2383c5aa80f502222d04328817705f20d1c02b80bf10fe0b2c396871f0e0a1c0c0f787030e0a093c1ca82c50b9200b416489bf0fa605ac1c483e50256262444988910976130c1618b3700ae02fc43f82cb08da17cc09d867d01062d8c32d813f047e1c0c3828a5b1312172402b80bf150a184c46d88d711a21b6c37180af0b4e1c044f08a9d02160f3c489872f0d2e220a11fc4b913e107be6e081ef0e3e1cb41278989184e0b0c1648b3719ba0b146b782bf0c2619f436d86e30106169c2cf865b0b8a1c0411f86fb1a5e1914540897e83df27c43c0876b1bc604740f785a701f62784148825d00460efa148c24f058a16fc2e48c5105860b2459b8b5501ea04445a0865102ee0be41a380bf19ba35bc4f0810b0212108c55188251a5e023c18d893f0cf907be493882d052207ba25cc76b04ce047446e83cf09721b6a1f2c395059226fc1618b371376130c2f9867d0106123a021c2c3059226fc59b805710fe0b2c23683cf13c2024c02182fb0a1612ac170842b07ca0f6c48c860b007a024c27544ed807a03941e7c109090e0bec14d82e080e726ec02b846d02a615b41608259079e13843d78109116a01cc15b42f59826306c617802319ba03d43288347183e30d42e78b430f0a197c3aa875d19e633fc3af82f51a5e131c047824700e913ae02b82fb05c20a6c15b848700e21ec2272c4e10a15138e4dd804701fe042c24381178bee0a6c1fe40738132045c039439589c60e544df86af0e86210209dc13b080e0f62271c395137e172c2e684e3074e0e644dd81d90a661e0407544e388da068a26dc08301c913662d58ab487db18dc10a424d889e140c12683ec891f04f450142d195560bb4168442f8bee0a6c1fc41d9937e13340ec42fb85f6246a1e9c76b02390f3654a83d6877f0434087848702760f5c1ec841f0c950ef61de82b280e701e403981b2877b2cdc05380808777015c4fe80fe874b0b8c05982de872b0e8423681a286f31cac3884035817600d21bbc0890f39) (q (ReplayFast.packedGroup 6 0x2fc33f832313ad02960848b6f051a1a9c55489c70e86066423186e30d6a044c2d386f10b5602dc19281210686267c4e480bf14aa091405281d10cfe14a44488893032a03f43938043007a01643df87bd04f619b204dc073137228c402e84a10926128c27f850501362044577829281e31fac4eb40e38b8a1bac2d3874309f50276243805d00320adc0538ab281372dbc00880b9078a02142e286eb0b4e147c4dd88ef0bee00ec0858ab301c609141b7840280e728c4284803f0fd62dbc146805d0942124c251895f00e626ec232809b017e0274284809b0b9602fc2e684a300ba00fc518853500e626ec232895f0fd60a3435384a1091213fc282861701e2185c05f895f0fd603cc3758091010a1e92079c9810e86118c2d385c50be202443d240f190220a4c15f801900ce1d0c0a8810913021e7c23182310b4e28ac2288aad03320f740b580a509de207c201810314da0dbc1a182d5072d02761fd809d078a21fc2fb800301e20cac3d2811b01221bac10e40f1807602fc3e8409d90222bbc149409b8a1200fc3f58a2100e612744dd846501362ab2039c95f0fd60a344be892d115a22ac4f8887f0b5219c41b1858b0f0501b600c8292809b01342848a310fd603c451885090a0a13fc251848900ba00fc026849316de01b44dd81710a6a0eec02b89bb0fd611b404e87eb014e0a4c039835105960cda04ec0a7052626042e285a710520a8454b894307fa027452b40f1937205ac19b406d8fd611b40b8828d08a201b43f585c908dd01b6036845108da05c415f87eb0ce216d42e685cb09e227c2036c0a70b6a21dc444887f13720a2c0368073052501b605380570d4e25f43f5846d03d601b44a685a7028e1e844fa406d814e278408786a7024611444be81eb090e24b409c89b907ba171420c841f00d901ce04285c501e2267a036c06d056501362368171007e0a34353805d094628c41c487eb112a015c587804d12fa1144175804d08a2225402b889311221fac1c48171007e0a34250848909fe141451882bf003204cc03988ab066e27c4510865513722224045833900aa0d0c1a588b5036e27940cc407392fa015c3f5846d0d4e232449689b9011616d44fa89f101e60f8c1e4833905fa01541a1834b00e622d2175c0a703d624b44a689b90b6a27d40a385a70b8a0a4e33e82ea828f1a9c0a3874d04b2118c37086130d7e27c438a414781fe011c28f8487028e0bc20f5c7eb126a0cdc33e82bd138e1022039c2571391013601f846d0712225402b8b0f02e2017424984a3146226ec0f5803f08da0e2444a8057161e28c424984a1094613fc282804d007e24ec2368389112a015c5878a310926017427f850500e626ec0b884a314620eea039c0a700e60a4c35389e101fe169c3a6870f0cc6118a0f5c1eb0776029a0f5c05708da0a343538073144a26042d784e3090e1d344f085a7013a118c37083f30d7e0a8438a871713aa07ac4f8404d9376015c2368171017e16bc27183370776121c33e89e1078a02743d882b707f600ec03882f300990a4e087831481bf05c41df403f807e0d3c01f89b70526037a1a7c87f13710a4e44484a1091221fc19a805f010a0a4a06fc9b7007e222402e84a1091221fc19a805f010a0064175403f8fd6037c4db8375007e017405382bf12ba1424439886f0d4e1e8c2d5880b024626041a787770b16116440b434f8032128424484931462287c1a785a30845037e5b789b706ea195401f86a71462037c09189bb08ca09845ae4423937620ac15089430c2e05443a184fa81bf1a9c33f824f0a12195452f886f0f422d7450386a700ba128c5188a5d102a0af415980190212037c091818d13761b644d28aa687cf019415b42618c7a110a01fca310a1226dc1ba886f0caa2dbc2448451067a21cc02e84a109460f9c25184a100ba28c42448451067a029c4db8a5f05660f1415e836b07ae01dc35384ff0a0a260401f8893112203cc130894d125a0f244dc8a1f066a0bf41b780d902420adc4e889c887cf297c05382b3010617c2130c26110a50f16049889a86f7114419e43758b9617343538375130208c21baca3108a22bb2118c95d0f522532036c0bb007227244a4893680bb12842448a3100ba01b400a8001002626dc33e892913760dd42e6823086eb1d0c353867f137625f4387832310290cde23681a28247257409143238b4618543bc829f8d7a1b9a118c6a7000227c42e588ad07cd01b60368287137108b6316822d046227220aac6a7056a1ea42fd889e82471fac4e240f38e3a1cfc38a405d80da26e4047806d09421224251850909fe141451889fb00ba0a1c4dc405d866a017419b8889024603cc09280150002004c4db867d135e24a44dd88a112fa1fac4db89fb0a86055214bc8150aed055e123803b0c910556083852902aa2b6c2ee862482ab26dc027815505ee0c4c4e482370c49055630a8518820f16fc05f824700ea269c15b40f78b7e02fc4bb40ed87822b4a036c509064602ac05484890926128c27f8505146226dc076850900020c8c05580a9051a12242518a31050e0a143ef860108a225f44db887f0a8603dc3ef860108a226dc43f838900da25f443f87df13ee0a5c55c88ad10c2108a036c48f159e012c048808912e2186c15b8935103620ec027806d139e0b7a07bc6710b9a27c414f88ad12be) (ReplayFast.packedGroup 6 0x312231bcae1165d18ce5f58bed0d121a3c4e545b38d3216ca19ac4d515d20cd2311c41f1371146628c89be8c3b26dc14e8a888c1b0ae4446859f0dcd182e42e89b885070a0c4d746078c0e2dd226fc46909bd15fe15a85ab0afd0d166ac83451ab5136644a84d889bf137c348460390e229dc43745fb874e04ac2fd406380c6356a208c4d509860b520a1c285135d04be0978142881b0fdc1a840d588ee159c22d80d487d30fa42068411129112ee00c84ba8c0304ac4dd45fb873226ea2cec3a711421672205c40b03a217ce010804c826b04d400a8b37098624f22f8c7431451071637181c50db517ae26a84d1098626e43ef82d48bcb1dfc41f8832862b1f3434583148b9f26f433e843c8b6f07742e345b38d2623fc0e645af8122023c3f286948b131fac28c441d883a252217fc96f0dde214448382fe80071a1c00181208b03114c2d9457f8ef60172296c52d0b3e262430a88e3113a0ae43f9877f11e11596266812a8ac30da402641d188160742269c98d09a50a4622882908abf0ee424b455d85660e8c5774551850e17e22a4c87f0c1515064de82c5153d09d64df84c1073609d229ec9bb09c20e6c4a04539817a2562286c6b10a1914664be83bb14c61b42287c567117a3592286c4a50da112ae28482c5095513ee35886a709110a9631a880e83eb02a40fa82a489eb26fc51784ae89e30e6c0e844ed90da230443b80bf111201320e8c2b70bee0742275c61702a61b6a272c7430afd138e4de82c9132d12ee4de8467075a111225cc28d0da512ae18283648953096402b81b289431144205404d890e013415b44938a3a26fa244c2470ab9079609c81b50331078e0f181e50cf912065b089be88eb0ad42b2884887670ecc5f5834706c22f1c5058bec81db03b44dc43cf879e26da1f2c15907c9046e08d89b888c70774458403f935a00fa220c441137903a607489b687530ea44df445982be13c219bc33713790176451805c8283119c0a041a3834626f20b5c2c502d509461b882508447088c4dc442792461d2a133c7d504cd108e57389b8883f26fc23a84a8880726fc36a8a790d510fee4a589be81670c2c05943c581720f121fcc6e50dc50a5614a89b887c31bfc44143c983b62d9a1dfc2c914bd056e3ec858881d7056c0754121824235621ddca4f137d0e9600e801703990e5e011801f03990dd657d89b880570f74015819a85d30b3c20585b105721354465402985d200a416f4351937a10f45038446869f1ac426a893909550c5e4c6861c862b248439742ed92420f0209dc13b137d0bae167868685ab260c4df429992fa20ca13dc9b702e20b2c236843c824b13441438124848b26ec1fe8a0507f107ae1d0837c83a30a2c1b54197827a13445078ae282ab0e6415b85f705160f82090cd5b13a60c5a015c02b1239045e1cc84030a4903f61418298815f02bc4dd40f38e26298438740d381a626fa071c9bf0fd6034e0508a7d132102d651f82b28167021437540af853613da052cb131ad1027626a84c70da9026e229843e811b16dc5604073967a19bc39940639086212c4e5405d8eda27d2029c6571a61012e4dd8117056d00fe0578b22806f096407c403593f20b2c19b89b6803300fc24484a3091e00fc0298acf1462114457680d100ba1224251804b01120adc041881100ba005c00c8063006a0b244db4035806e04f42288247033e009c01a406381060aca029c03f00ba128424484a300c6027404d80730a12018c3d187a10a6626dc53782cb00ba16fc05982bd0ff214f41c480fd1142023401080190566014c33f889111261c841d2897d136e1854538408d81fa2284284806314de02cc3fc853d0712017415e8811013a1e8c3d08533136e00fc25188911126029421c84b3049e1cac390808d09020acc02780370241029603187a30f4214cc079850900c629bc05987f90a7a017415e8811013a00fc24484a309fe141451880b5136e120402780a4816b03f425980b280e701b409f8247011e01d450487a30f4214cc4db82cb01c6297c05382bd077a269c3d485ab056e01cc53f8a1f01a602d44f1414785da2a42090c9b7084e273c0cb82a1006608fa083c09100e903f602e8063136e02cc15e89bb08ca0b2c4088aac81e7093c21c40e3811e282414940b380c61e8c3d08533072902964db82cb0b6a11341c489b705be0b8c0598313011e27ea04dc7a3136e023c504809a813b26e402e803f00c61e8c4db84a3091217ac0488a0901370a4c15e8ac680c71424052803f0fd6017425084890926128c518809d01c600fc28489f9011e091c05f89a70946122450487a700ba124c518806500c6041c05a89b70526171404c85a70e86026a071c08f0b9602fc2e68a09136e0a4c04081070d5e2b1c50f80b101a226cc071409d8946122401f85090fd627e4123808f00ea1e9c250886f0e5229a4032809c814b26e424e85cd0b962b1a04dc9b30a2501ce23283e5137501b61238a14807f00fc4db404d8116267a01fc03f051a1a9c02e84a10912128c28484ff0a0a28c4026853500e626e404d8617014a0174042808b00d9029605286170fd61a9c4ae8981129a229c07986a7024626ec30b87eb0e8605444cc86b5046103ce14982bd138e0552052c45101c6204414982bf0032019c4c083dd014a223c4dd87eb0d4e271c3a1821b01f2))))) (q (q (q (ReplayFast.packedGroup 6 0x344de80eb136e06bc0d580f10b961734266892d0986077441d87eb0dee024424740f1937a0e844db8019001a25f435786150e86064410981ab01d626dc4de80bf0b9617343f5843709aa133427086af00321cdc227844b01e205841f2854b027e16dc114820d040628ac1008948842709bc07585cb04c90646228837d081a204c196889d0ce606441c885690716172c2df87eb08121c5c2668233055e084c28084490d922044000889e84df18bc3a1861512fa09bc4de83a1136e00641be426f842622ac45689f0835703ac4de83a1136e0064006897d0966147c35786150e86167c31285bf0b9a1fac21b84cd035e11643178277001a26f44db80eb09661abc28f859f0b9a1fac21b897d0c4a09fc00c83a10b7e06bc22c8465088e114c1be81ab04de24844918b0b0e5a1c7c54e84c90bc909be35785cd099a03c40b083e50c5e00344de89b7035e1d0c30a897d035619cc3bf864304de23c213bc26504260df2132c00d137a26dc0d785cd099a1fac30a83a1003225f41fb844706fa06ac3bf826504ee0a6442c88610c5111663a18615136e11441be840d10260cb444e8673072208d42b4871707161afc1578500835f1734165867d08b22bf20d5c6150c5e19ec3a18673001a26f44db86af0b9a184c4dc87eb086e135426683a1003211fc078816107ca2a8409f82b909f2156c0d781ab0f79184e33d862f099a0e8400c868d06fa19cc23f80f110fe2a8415c855b035e1eda075c5cb0b9a13343f5828d137a0e844be86130b96173426689bd001a00043c087f501d626dc1d0828d13721304352461393e214cc2048613118a0f9409f83d708a11a961bd82928d43023c263865583be2822309c4d5150619544dc45cf8c261b6a006c00d13721f5c4be82bd0b9a13344fb88c909aa004a006c0b3001a004424180bf0bda169c28f40138026003459b82f4893701b41238137056e121c2e7433d8936132443b42e1826605b419e82e103311a7e03d85c68d2f0794243469184761b8a2aec52b0055054640881510ab91a3e408855c8d1b0b2c33e82bf04ce0ad2295c0d107ad11660b0852b08b11a2e44a88768d1311440b886608c53114c3e0457597d62fb41d2868d03a513e627c808f13d2268225ac2b50b5620542ba85488947131c1da8019075a12d2238caff19e61cf213dc08f00e908061c384710d2106ae31481e103ba077c4de84a3094a1ac416581ab0b962a7c1a8827b052626ec1fb8001099a1d0c40a82008c53128c25286b114d6219a2bcc58b0af1186e4dd829d09ed178e1dc8a2c8bc316fc3cc45db8746219a188c9bb0296101c18845d5817e1c3a27cc60f09f108464df87d704210e1622883848b77011466e8784865f11741974579937215e4003440f85de051a187c51d0a61097e39289b704be103c4df85bb061e288c4de8ac5077e17bc43345bb84be103c4df85bb0a1226f22e9c10b0b9f00ec07345bb84be103c4df85bb077e26f22ddc5bb0d6207742a08855137516ee20789bf049e2d6c1d44579851a1782242c9b90c361bcc1468484881f17642dd87a10f4615e4299840e8b77174c3f585db112a21e22c9c109153115e6299829684bf164c3f485db0ba615e444a8871102a097a2ccc18b0951097e3a488950ba617544b085a504be178a2c9c8950ba6176c4394579912a1fb4439450b97b219bc33c44e387a62d0a257c7d30fde26e426383b4880b142443943b5895e28c42854385874212e21bfcae10c510bae175812080c7018c6ac433393760a6c202824480a30ed440640458ebe33cc67f401d8c1e011200ac05116aa03d43998385002a1a3c4de8171003a01445aa80f50e660ccc5e38385037a164c2bc8718803b304c0ee81e1183631446138c2f164631141bf801d09c50dfe56f837f093e26dc23687f1052629fc4d7437f937a05c41bf89b6870b01445aa80f50e660ccc5e38bd90b32164c1d288e702220e142bc868a8afb26ec4c48b6d0c190c8e4c4869f0645014602889bb0d62077442a44e3848e2b7c01d868886ff0054271837f00262cda1bfc9bd08da173a168c3d10b3101460288bc70d620b4435885bf14d50b465a0811107a21ccc1998a010c7a15dc5aa41c38fe22a7a028c1df03c201444db867d137901464db805101ea2d540f081df0f760acc00089bd153e14240e1405180a20b4434b89b685a31eec4db40518e660ccc5e3805117b216642c988e7074a1a2c1688b5502220e1439287430d622cdc000837f0b760e522bcc7430d390dfe358871485a326dc1bf889505a10dfe4de82c305922cda168c5c90e861ac44de857d0a12193c558877b0ce101464de805105a20b0c4db42d1966e0b244db4015801e005459b4051978e1ccc19981bd0b260b445a088b70d1e014459b8001137a15e428481c38b921ac414b818f03861de2168c73303ba1d0c613868f137a119c16889bd06fe0b244db437f937a2cdc16189b685a315e4221850509fe1134628869d1646304c60d8c2f188a2aac4db805706fe0b44171469d8b7e2cfa34bc00f001a19f44de468f874226f2345cc1303ba306c6288c27185e2c8c5958c448d1330ec4ca81e70f6519e65f08b3c8cdb0e0c4db433383ba314459340cb87ee0d42018c031090e032c19944f18042008c00e84c109e1104e04884128cab25f43eb894c8ca718f4556464b9866) (q (ReplayFast.packedGroup 6 0x27c43e9896c82ff03243a681f70ffa228c45288a1137a27c433e864f137e082c4dc869b0d4103260fb87fd1146229445089bd13e2032433e89c70d3605fc4df86a082ff082c4dc40c983ee1ff415d88a3114a03bc45089f102fe019c2d388dd11ae0e9c3a189c70c761ac434d8713049e068445089bf137a07dc3fe83a7114622944e3869b13e21ac415d846500ae05c40288443056616ac14e80c91372120c0fc84a3031606ca0d0c66b00b20684301836d137203f2105c7d3144103f64de89bf098e22240c881f9026204dc04782930f4e120c0ab880101fa0f9a0d9c3f1036507e64df84c700d9032606482de83ef168c03341e990721a042a2417f8b4a019a0a3c9bf03c609d2077c9bd01de0b144db40ef937a22844df8509074e0d4423289b680cf16bc4de88a1137e236c46e88d9114a235c45183a7028e019c1a8850913e21b743a186db13da1ab40778171102a19cc3358713046a05fc0d0882b0c06146c15681e904f20ac45bd89cb04da09cc13e87bc81df228c45089bf137a0e9c2d7806706a2051c46c88dd0e861b6c4f682bb0d5a1ac45a786dd114a27c428488db11ae110c22985ad01de01443018191111221fc4dc8247011e120c26387a702ae29a456d40ef93e220540c086730cd6082c0bf882b0456085a033c9b7137a22844df87f10e86051c4de81f9087607dc096842b11ba236436e88a3114a27c44db82c5059603bc1d38b4f046e2e04033881503021c4c12589b507c226a44dc887f0c0508de0a38b4f114226fc46e88d90dba228c45289f1137a26dc16482c50596236c33e82370906131c043882b13f6180c37d880114d20a9c2cb4237937a26dc45188a513e20b1416589b910fe180a0fcc8dd028e236436e89bd136e0b0c16488db11ae228c45083a703f205c40b98811057a20543a1889d0ce6082c246860a83f323740a388d90dba26f44db85af114226fc46d88a511ae228c1d3858103ee04b43a181f9170201441f884b50c4507e609689b705860b24165867d10ba20ac4dc81e90a921ddc43f8a59096a16842a987c10712015c16783cf048e2ccc05384da83ef237446c88a313da1d0c36d40ef828e26f446d88dd11b2235c13589b901de1ac42c440ef83f2228c45289f11552051c2d789bd11b6237446c88d711421d0c36e882b055a26fc26389b70db627b415d863501de016402b832c81df03bc14d83ef0fba0fec27f85050e26092c414872d0e3e023c0fb8389099208dc1208adb05c60bf417989c881df26fc16f838910520fec26e84d7137e131c4db82df05ca0e2407788290fde13d427f824b011e07dc11b89c905de0bdc56d426b936e00b43a1862f113a19dc24641f9937a26dc48c8aa9114226fc3f882cb11ba051c46c86dd114622944f887430db627b431a85550a9226e4263808f13f61bec37f818105720f843b9826b0c3e07e2115c26d04e61ef20fcc88902ad051e3a188a1137e107c4de8509114622944f888db11ba236446b814702ea05c40b9884513da18f4335889d0ce6170c0d089b90c06146c415848d10f6220431041478c2626f445089bf083e141427f8509114622944f885af074e07e434d89ed0c76092c4de89bf09c20fec0a3830b12da26e20a3c9bd07620aec4db82b30cfa0a7422189e3089a25b40a387a7137107e630988a1137e228c45289f111ba236438787150dce20541278323045607e2310c8390d01170e24185c286170c2c2e14613914207744df441f914622944f888a1137e13844db85af137a0e9c1a481dd0fde107c4dc8a2106a1181e0a382f70bb90c4e5a185ba828f051c189448d891a20aa2f1c3970a8d176e31d8b148b8713840ee84a28b831ddc43f87c08b5f26f423289b68b1b309c3be45898e861b6a2b4c46705e1159600686af0e1d156e61788d481eb03d459e8899141a2da22a5c26517c222642858bc716d114ce22587cb0cde2f1a137c65f04dd09de22c84630eaa08a413b417784ca05da297cd171201143668b8a1889f3345c3b14045947a0112271ca3d1a0112ee3c28044895f1e146804429988e10a223fcc4716450ece1d98c1e88eb0ecc610400b8766002a1a3c347183d118e1a38c2088b30d1c005444f9402189a225ca0118390f461e8862088930f4432840f581ea188221bc12d0b5d10262ed89bc87f712bc4df43e58aca26fa1dac5c108e90e7e0b083e487371a244de432f865e26f21c8c1730bc50e2e29789bc86fb12ec4de433592b60cd219fc96b0b850cce2c489be830f0e6c231414f82da053a062c0c5030d08ce55b89be84270ed44df4203914a181a0fac3a70a1904d60078134816302c40fa4141828226f20bcc7d502f101ce62883d10ca20d1c5aa8203022201cc109833f0d362d0c1198a0113822f1a14cc77b031d01763d087e900b909be3aa826e84ef2d0c19f426f89c60cfa132c0f50ca108ce6108c1d15b908a661386590c95084e0058c210ea9080e5aa811102ed08064dd8399066506be26a84c307f506ae31c854e829f053c1cf4191910e16fc3014187860e1632072c189030e0392078c38913c100362e4800c81d718f4433400d801a26f44db80eb035e25f407885cb0b9a1fac2668191137213040d582b50a660afc1f28409027e231c0e3c551052506ae3c089f510c2071a0c8c97d0356172c2e684cd125a130c43f8ac912fa) (ReplayFast.packedGroup 6 0x2f1c1b08b5501ea118c08881710b6a07ac0c88b41052a2b746b78d311b6231440398b430b7615ac6f180af19e60d8407a846316820a5456e8b43137614ec6e1868309ea113467d851b1a722ce40b18169111a08743a18a8b0a8e101e1fc8869080e238226bcb1d08ee01a420083cb077a17fc6ed84d71b6a26ac6a28d4c898b135c48285ff077a13141e5455b837a19e22a7c3bd0795152e62886828a3712a46a68787096a146a0bbc1bd02ed146e3c5847714711316262850b8f1e01a429d8dc089ef36d426b445f88be1e3226ec45f1b9901a6034878c89af01a46e644b59aa635a2254cd510ed1116622c87568017002c3ab444f88b21d52225c00b0ea910de7068792881f383432044019c1e1e4a1e3ce0f0c8d0ef67078640875f024434a41e9906a07a21cfc15d086d0a460b8829087230e841d74011802226e219ec40f0c0d0b7e0ae839e84a313fc128417f82fe26ea16cc295089d0a7e0ef8390852b08ac2254211843a000a0f9c247027a02240dac1dd098629ea0d1c247027a2cdc48840d981b21002052c0a5137905de0bb8b3c820315ac3b340cd819a0402052c0a5136e156a076c9bf13020842052c9bd014a144402e89f103e602944db80ed00ba14444f8825900ae068c3e9887f12da11f40da82b483470294288805d024626fc4f880ed136e068c1df83b7077217bc25782bd13720ad43e9896c834726e405981a283e7176c14c41b5969622d20d1c46d075619f40d141538d361d0c4c4861510a619fc3bc85a3053d03b6052805d0a2227c42598743102a03ca052c0a50b92063c3f487ed0cb902964db80a5015e029412c89b700ae26ec0a98467137e1a9c4ae87eb0806142c1e388a90ad227c404b8529116902be4dd846702a605c425481b504b2015c1df83ad09ee02bc30d856904f21f6c04b8293116a12d416c8aae814b1a6c05285c9031e1fa43f6854e814b1d0c34d821d067e35bc5aa811104ca16042e685cb0b7e31444e08b41178e01cc26b844b08c62b7427e8683008a158470780ed0cc618e433283f90ef616ac28d8de30dd21bbc02184dd19ba339427182df19e602942a5833c814b31440888b551682135c5e3844b0d06339467d8b3904ca118c56e84fd1a620a6c12380a481db160434d87430e2e17342e585611c1e03b428d86690d820fe2076cb5504ca16042df8b4109ae118c088869b13822f1c2258add09fa314434180e3136e337467284e319e633ec19f89bb043a1d0426e8b3904fa01cc02282df1bc615ec1d681711ade02944b787770fa621fc220870d059603b44dd817103ca0ef2076c29501da243c0f940a582e234c469c81e51a8a02922c0c69b0e8619fc38786630d820fe226ec4dd0b3e2a2a2b8c5c9017e03e22b3c5c90e8a21021dec3bf00a2120c1d6833702aa0b0c1de43cf80720f3a26dc87f09b508c64c082308ac326043f582308ab711440b881eb058a26fc2ce86a712ba100a2acc45102e211b42da819089fb309c32c855a89a726ec27e84d30095153e40a854e8aab2d0415542a7854e2b42128c45504a1154e34d874504a5152e48785c08a93309c39c4545826619f21c6c6930d320e3213ec27d0a1905f6010801f002e02f42b0402380460084171416382c60594545416982d205f4545452f802e006c171450b93761b0c1cc898d0f5d0e6e4de846707320e6a27accdd19c90e3654d81cc867f221419f40d58b36160c1c640a59a9a3544052877501aa358c386812089bb3424322804312f6251a26dc7d30d15135e1158aa9178d061e24b818689932d641f344bd88e234e20d9cbe1036512d60a685990db112be059829289471a9c4df41238d4e048a246c65911a907ae162850903d500be05e802e81b303641b5447b96721432226c18307f50d366ac834d1ab50a6e672829a88771f2c5ac429b89c60a6a216c9bd0742247a215c9bd07420cda20fc5591bc617f220ac337136d00be04b81090209009e013802f0ad904561598811022909162fb8244811b02343a48b410f3e2f1c11543ed89860fb2204c3d31552304a1fdc9530a5d0fbe33787cb07dd0fc6490867287df19bc6288aa907a10f9e2c78abe87a3304c10542019376119410043cf821211ea1d7c3a7073218021b6c5c916290046047862a801f26f4008800f02e610220f2c45103c90d66165838906b221b21b4c22918260f4a191cce5095d032602c80c88617091c09e845102e223ea17bc15d02b21ff41cf42f38e2e258425e42ef99ce10b2172c45115d906ee03d81ba85c72a8c4db42df84fa13e215dc22b0a162f1a158c1af05e90ab65ec854a854f16cc3be429b8a5e09f66798cfa84f3026402b8487017215c2139c5c912c909b644385b884d70a341ba424b86d2175a122c39907b509061d38336846f1ac43a6870e846b2df44dd422b87a22cf444c8a0d05a107de20a81f6842f1a6c4e0420b96b22afc23f81f98b1e16320fbc5670006358a0d9cb3d037906863be81bc83171344539417f875e0a744a140ef93761194122406780ce26da064c0570cd5019e0fb87fd114226fc03385a7019205fc0fb87fd1146229407789f10fa625b20bfc9b90e86193c35885c481fb16ac0c840c9831607dc45285ab02fe03243a681f70ffa228c45280ef114227c41d3864f0d621a6c30182bb048e03f20c5c9b903ee1ff445188a501de))) (q (ReplayFast.packedGroup 6 0x101e228813d0aba2332025c94100950d66085810903a1014e21b875308ee0d6456a8d4d07e6014c26241b5936e058c0b4854715162234203400597b200fc1d2894f0a2a001404581b4857701545ec89b10575134e6138cdd08b22cb42f186f489932d541568bd905560aee15d8945163d131647683ab1bae107c1e544b588e60ef2254c89d0af9108643f858b102d0a064b7887f0eee0a02136c05504da0ab20b3c8e702ce253a16bc2f905ae1082136cb4104da2d5224fc65716390a7614e8292854f008c0b48461054d11fe596846115a111ce1f983f7012e23b2238cd4d096a11dc22d89ab08be2d24220446f95aa0fca04bc0971b61112e1d9844a88db11d42254401880211d2231c1b308e90f9e21d83e70b1a11fa230c0230a5e2b7a21bc1bf0482195c21b44279126109a0dac13d0369116617784bc86e3195c1b844578a76370447641f795aa1e3c1ea83cb077a0fcc1fb8dd511ea07dc47644438762170a220c3f3078e153a21bcd31165910ae6eb879715ad10a647683f6871b35141c642f193da0bc220ccc1300c905c64df815902e11006224855b00a906ce156826503650fde6ee8914878f376c1e343f39bb624521eecce709c50f566f1840087a3378c21b43ab9bc616f21c6c4f909510e1e2b584a886ff1be43b2437d89f21d921b8c4f90ecd0a5614a8adc86d711c4286435988e234ea1a1cb391a7509e61d3843e80cb0d0c032417d8d3609e200bc01702f90c3e1a1830e85bb0b744de420b841626fa1a5c01709e906860d0837e868705dc299433b9826270c4ca863686670fdc1a842f185e20ad20e5cb290de905de0bb80548393072c0e4430f87a206f20e1c1c313790bc6307846085b326fc16c86d085c3119432942dd88ca0e641a842d994fa1b0a169c2dd0885045e224822b08c60a5456e8b430536237c08b803e85930c3c4df42bb852a30ba029c9ab00a6095a148c1630d0d09f62cf86ed128d09e64c486150e861832139c5090a81097631e896082b71d0c34e40bb82b602ea12bc7970a1d090658984b4847f1bec4754239805a2f1a0dbc995036d084614889bc841714241d08af483f3115c1eb83dd01a2106415b41b98bee06e415b41e5856a27b430783f883732c3c1b541b7919e0e320d2c9bd00320e2a018c9bf1b6226f46f18509006235bc55e419d833a26f205dc743032203f42d680ba83471abc3a18960833b119455640e987ea289c1f940af982611241a3805507a6309c60d8c2f17b22f1c16880af19e62b2c02f8ce519f603a413e417182ba1acc29841538a7e26fa0a6c8df07f6008c2978adf157d017e609805518362f645e382d100bd03a60748b39004605a45ab4117804605a4594410591aa07e421440ed86560f5206cc62f0bc102ee31c8960815f23544ca88d50852233c28a877c814b36dc26e406580be0194264894505b101a6034878f0ba2370a04bc53b14650216145802a80cb0f9c02fcc27185e2afc2c8820a80ab112415d40378fa6046a017c02f0fa626f401b8895136e05ac02a89bd005e26dc01b88950fa605ac215405584720e9c2204037805e03b44de802f136e00b4052845102e2079402b846d0fa60e842158a2102d602fc1c484c305ca0c2c123813d0fe22c3c15b869701122c844f040319b621312017c02f137a0e441d084a2805f26dc01789bd02e2114423685b5006226f44db802f03d6063c3f687e9102a0db2018c9bf0cc209ca017c055155226e405289b700ca015c4de817108a2079423683bf0b6a00c412c8057012e15c445a8529137e0eac0174031806e017c4df83330fd61a9c45588ad048219842ac866713e20d6417083e3006100de4db8aa9137a05c40f2805504f211b412c805705e2053433e8336805f130412c8057011600dc2b8802f0176029c3018483050e276202ac0550e9e019202ac0650d3626dc02a89bd02e2219c00c812b115a22ac4f8815280630b0c4dc867d014e02144cf848700620a2c11f80c706d501565548bc706c22d5407a8463045226dc02b8111184e196422c8065137202946988db1137e26f40b8845103ca0efc0f5846d04a216d46b7821103222d0414a84fd0a960d04022856b00be121c6f1833710ce3374161850519ca0a6c3b38787015e005c02a80bf009a0dbc4c2821d0b4e151c0828257084233cc67d8b2d09ad015600b8aa9137e07ac4dc819104a20efc22881710982180c44484f50172029c02a8133093e06640d2868e815f26f44db80a5155226fc22883bf00be0cdc161817103ca121c4dc84c100ae019415b82e10372029c16981030b4e261202fc9b90982008405782e1090501564dc808b08a205c402b805f06760a1c02a834b06860a4c0998199036e0e1c12e88b4815f26e414580d880cb26ec03283991379019605788950b9202944dd8aa9137226dc23989bd02e2114425085b50cc2110c237853505860b243f789bf0c0613c44448553033a022c19d8065034502be4dd80af073226f2057c0af061626f2057c9b7137202944dd8473015e1a9c3f589bd02e2114425085b509a6008433084430ab20df42768389022e02fc33f89810a35045e084802108a2015c026804713c20dc41b7825704ba024c2a281168a3702bc35387eb0d9a1b0a27ac01f0be505f600f802102fa13b2057c9bb014a2aa44df89b70d3626f422884731a8a) (q (ReplayFast.packedGroup 6 0x1c5c3a0872700fe1d0c38b8005009626e43e9887f0d8e0b7c46d88d91065013e3a18005010a012c4db800d137221fc3e983a105d60b1c07980bf0b9a054c282846508a22cd402786a3002d01fe1e081e907e1013e16089b90fa621fc01782670ed6237446b8375019219ac339883b106e15b40d6868505d20434084810f056e06e41c08acc802f26e43e987170972013c36687a4801b26dc1d08509017a0b141c18301002e003c2068351146a11741b3802f0e86012c4db80f9074203cc1b685cb0b9a003457a84b7159a252412a856d019a016414984f30b0d012e00289b9016633cc6b78085136e14f410084871a8a36c432b8d2f0e8604440178bd918a20b1c0bd8b5516820ab423182ab00e6035c07980bf137611942708451074226e43e9802f0d4e006426781a50e822a7c00781e302d619f41c48893058215b4025805905b6025403f89430916039430b83d701aa19d206bc113178e10241f780d6822700bc5ec8b5508c6314414a81cd01af2d0c022844d063e06fc08940d5851a07a41ba40b3937626dc1394085800a26e43e9877706ea20f40f7887f136e021431d86390afe16ac4dd84e1075a119413984db10ee0e2413a80bf0582277c0254085800a1d0c4dc87d310fe216c027c6bb0d961c5a00bc35d03ed00160598111005e2f646288d45062a35bc042863d0c7618e43178bc7136e0efc2f78005028e03ac0d289bb1b820a645aa846319e6013c5a0829506d6035418a80850c7618f44db80b3077e17bc002804f002e0e2431c8299034a1144260877b0c5e1d0c43f80d70c7a02cc1df85ef098218e405f870713e20b0426b8001095e0dec097828b0656013206bca210c0609843d080070d460a2c143833106520c8412984af0fb6084c0998aef040e18b401540d580e62d0c0228d311b620dac2268183070e1e1c06a8db11ab2356c4e9884d154a1c2466e878b11ee0f5421b84c481ab06fc03184771ba637542208903084a151c4a98b2c809f06442df87a11605005e0428639062a18ec4db80050c5e1dec33885bf0b9616ac1238016800b02cc4db83bf005e02143178bc70c7218ec3bd83151ade3514128874302222f64628833f02a2109c091805d0afe27c435180d50312225444880d716aa33cc69882ad08da001423182950ade2d02002cb43068216ec0ca850516061c541298b410e3a1534027831f028e00146e08cdd0ba2137468486450e12010c4bc87591096277a0cac0b3077e17bc0754189810a18ec0a8805d0c7227c43bd83150ce105464db83bf088626ea089c78709f103e612d84de81af29dc3bb896f04c5021605989b7077e17bc18a874302f603cc1b680bf0b9617340a8800d05fa130417d8505010a0e2416080d70d621a8c00084af10221a3c1bd812f0516013415b831d01f2086410940d78e8603cc05f836d0582114426080b3077e17bc38b879f049e035c18482c305060a1c2a887c9079a121c3cd856d03120b4a06bc451098202cc1df85ef04a212bc40887db06f604cc097828b0a4a066c0ca804d056e044c06b822c810b1a6c67989b70e8603cc0a885cb0b9a0bf41b6831502f61c5c3a0824f0e4e02142d582bf024a12ba042cc5102222d540178bd9168210043a1879f178e0a545a180b3077e17bc2e585cd05fa0dac0c18073008a02fc561800d05f614140a38dc1098236c421383151ade35141288017057e12bc33e8483038e0a0c09c812109da0adc3e98cdd01f234c414d825505ae018a00bc4510982173405983bf0bde1dec4f88017000212bc408837b026602121b5c1cd05160b920a8c9b7077e110c4dd4147828e00640a8422d86de0c941164315895626da17ec5110afd073e59881ce85d726e43538019001a25f44af894d144225b4266857906a10ae6679844c839f33741b5414b87ba0c7c679814a80e3254c1be4063837e11dc56a83f3077a0f2c1e3878b0f0e254c1c6404f9ab2356c4e98345069a018c4218847109a212c17e892111e6243c18a82b91292272417582cf0d02073c027803b00e10bee00787b484eb21fc3e9877712de180c33885ab04c70d8c40f8420834f141423481a6828f051c18484831022098a0a8c2750612129c0a8427589c2177c0f1839c82a30544241407180e20bec397417b832223e43d1817a82972cc41fd82910296353423b89ab0969051e13a8147073b0e743ed41f78a122b1421641f38f1e07cc0fb44dd853623dc0df8b2d08ee353426e44f988ee138e4dd8dc30a76138a26ec9ab09b912f60df84f483e70f5404b81f283a72c7423b845b03a6025c2384069837e11dc61381d315aa0bbc03486f507aa15d40f940319a9a11dc01841cb984e2cb425e802302d2072a26ec45b1692117c26e44f58f0e11dc271c78b15aa13761ea81f2896b116c5a4878f07aa12d41e544d795e22c643ed44c588ee2b540f9c3f3077a0f2a0e6c02f17b204445aa8c51007e0e940f981cc83a706fc23b8ad503ee1e3c6a683d5165a0f2c2978163077a074c1f9412980b204a2254c0bf0b7e267a220cd4d08e2174401841f783ee2b546e9806908810a4666e8458819b1bac04c80cc829706fc148843681df0fa4020c9bb11de03bc0a5804080cf019c29643859376185425442ff92f60bfa01bc0371371046e4dc8bd90c62239c1c2811a836306c408d44959372239c31989670929) (ReplayFast.packedGroup 6 0x132455f8045004a370401883dd008634c443f860319e602fc0e78d4500c6374c20d8aa5083a022c00b834a808700bc002800b0e9e2aa44db83bf096600fc40a8001074203ac0ad8b41006200946e08bc706c231445aa82ad04ee2f642318229168619640888c2709922afc022821d0c7a09442288505009e06940038d6f1a8a052a01bc9b910fe1f4c01b8639102a16ac3b58877103e0dd201bc9b90fa621fc37484270e861a6c38b87270d7a1afc0ea899d05da2272018c02f000a002c260874f02221d0c34d861507f21bc45aa898904fa2aa45e38c2717b2314437a85150116091c09e8b3703f90096017800515522f1c1b08c5100161d3c5aa82ad04ee2f642318229168619640888c27136e00341d0803f01d6056c5a084c9157e011410e863d04a21144282804f096618e431d877b034a13046d8869b131209f454587430c2a0fe437889850b4e001c6b7835905c233741918d4506fe1e1c0188d3109de288405f8025006d00c66b788df006233742698cf311ed00c60df8030807f001400587430d3618541fc86c10e2d00de1ac840b03a2279c00bc327016d00363a1869b0c2a0fe437484b3130a2624213821d067e144402e82fd008616ac40a89f1030205f43bf838f1032207c00685e50ae500360338384801726f46e189bb000e35bc4db8005005e08745548bc717b21964613800b18a211941d6803f0c7a18ec31c877b19ba14dc01b802f17b2001432c8c27001631444db803f13760eb431e8cdd0a6e18ec31c8dc3000e35bc10e87430d36005c6d884f1094206d429d81a50232000c0ad800d05322d0423a84c90452235455f84bb064633cc0254037937234bc43f8657035220542d58cf30ed609b426d8037036211d45aa816311ce114c1148b691a8a1d8458f848d088a0c7c55f80190a761372025c8f71a8a11ec0314017867e00bc5ec80050cb2309c0058c51155200fc4dd8cdd0a6e18ec31c877b1b86001c6b7821d178e1a6c0ad800d05322d0423a8b550452044415d8b43157e12ec191804d002e34c443f81a9050216ac6798a8b10ee23dc23d838d0a76012a00bc02f000a00fc0268c5117b22aa434d800d08ea08a45a1863b000e18e414c811116aa056c12889b713760eb431e8cdd1ade08745e387430cb2309c00b809708a203ac0da8505009e35140294017805e00fc31d80070c720a645aa8c51000a2f64554869b001a11d41148b43136e337432c815b1682044461382bb157e0c8c5e38117009a002c29b84bb1b8635bc0348d591ab6274c42689ff0e12005a034c1010f0e3514034405396820aec55f832317b2045c00585370976370c1c38cf309b9013e1a2834d000604e40e48198802f145437a8016809b18ec31c877b0d36260411885cb0b461de433f86bd128d00fe002869b0e861c5c4e380f30b9600fc3f486c103c900fe4dd853b000a00bc10e869b0e860eb40da8aa9178e0d8462884331682015413b8bd9080208a45a1865906da04446138b5505762afc0228dc3000e35bc01f8db1009e00fc6d889bb0a760014017821d0d361d0c1d681b5155211445e3836118a210cc5a0805504ee2f642008229168619641b68111184e2d5415d8abf008a26dc2ea857b1b86001c6b78ac309e21284260804d090e048466e89e70f360c8c67988f700a611ec698832b07ae03940d28d4500c5014e66e88f7137614ec6e18d6f184e0a6c08087870f16134c120847709c606940c28beb0dea3514029404f937234bc43f8657023633cc568844d0522040424f878708ee1e2c56a83f3075633741e587530856107a01fc02f000a2aa45e3836118a210cc5a0805504ee2f642008229168619641b68111184e2d5415d8abf008a1d0c07985cb0d36271c6e180071ade0874118804f000a1a6c01789c70e8603cc2e58231137614ec10e83ad036a2aa45e3836118a210cc5a0805504ee2f642008229168619641b68111184e2d5415d8abf008a26dc2ea87170e4e15ec6e180071ade2b0c66e832319e623dc23d838d007e34c443f8281009621dc3d086c103c9013e4dc8d2f044621fc32b816719e61bd40c18b31089a0a441b88d4503a5012e32b8c27112622446a2847106861d4c37a894f05fe18ca01fcbd9080208a45a18659184e0aec55f8cdd064623dc1b0805504ee011423d838d09a6090423b84790f160f541e583bd07e62d2412b87530dea0e5c0908d4503a5005e1ee88df05de11641c6824109e9001e4de802f000a005c3a1869b0c2a0fe44db82c50a1212ac003863d0715001e3748615084e1d0c34d87170e4e0e840034017937a26ec4db8272800b00144de400d855a02345aa4005800a26e443f87d3074211440068639002e0b2c3d085ab102609844f883630862101440f826a802f003431786390c7a02141d0800513721f4c43f89b701d6142443789f10ed60dd441e82470986277c203400d8e8600141d0800d01e617343d086a308a2005a003c9b90fa610341a8867301aa001a006c005137221fc00687d310ee22440278dc1058e05ec5a08073022200bc5ec8b550e86012c04283a1136e0bac6b78db11a8a1a6c2318cf3084e26e43e9865710fe34bc62887170f3e1d043938bc705f201fc14a803f1686060c22685bb00e212f203fc8b90929013e3a180f30b9a172c017804b000a26e4213804f0f4221842d586a30c22)))) (q (q (ReplayFast.packedGroup 6 0xe9c26a80530c7a211400f85cb0ac5014e01f86af138e009c00480990b4607644dd819d136d0106228803f004a02643a18041130204ec35780c2808326ec04c82dd136d00fe284809908a20e8440987430aca26ec01f89b6804f26e401384ab136d009e4dc802706be0c0c18380991022114427d8391087d009e4dc8099004e00242d180250d5e260416c86c309aa04ec1d38099138e0f944dd801f05c226da013c365136d00963f580bd0fde02644df85090fa626e4336892e804319343dc4009804a26fc04c87eb00ca002428f80e300da02844dd83a709aa007c17089b6803f140c2838355017a26fc0d18084801300944df87eb018a007c361898d08060e9c16a89bb004e00ec01c89dd00ca140c1af850706aa02f41e483b1056600243f58b83136e0a240b7400980a60024209899f018e26da004c9bb017a00240928451168a0adc1888245008202c200fc027007600e44ee80c500ca0d6c1af8355004a26fc3f580bd09aa007c26a89bf16de17ec4ae895f1372114420589bb025622b445589f10d9a19fa00fc3c900f2007c01081090112014c10a84a9170603343028695121a0004038407989aa00944df80790b9617341f289bb14920a8c3d58413013a26e406482b680f319fc1c884d5004a26fc3f58451159204f44dc814910fe256c048839f090a0a8c004883b13760adc1f282cf0c7601e2064c13714e501e65338770804f0314032850306b6141c1aa8025137e1fac05e824701920244209800908a204f41c880790fd6042c4ac80cd004e10e4395819280f301e426a80a0819b17243d681ab09b101e6466813d08a2091c2c982b703f201e420e819f0326256431e83788193091c2c989bf0fd6174c06e80f701ce2b0421c89b7018e135409e8148818f0b5420186c313760e9c4c680ee818b009435789be80cb00944df87eb01321d0c357806d08a201944dd80c384f205c445589f11089019604c82dd136d0096032817302ea18f43a180050a12004c4088001004a159454989bb13e2061c061402580ca0014009881100020e8456287430a12120401283490d62263442284bf0b11030e30780c280cb142404c842c802f2f645b48065002d030e35789810b1102de0ba80c31255026616289b6810b2d14466404f88aa092201ec03d137e07ac4db403d8d5e0e444db82c5066d00260048201136d002600480c9016e26da004c451027a093401884b1018226fc26a84d1099626e42f587d30d6e1ae42d589b7058a026405b800907b6105c06383bb099a22ac1c189e30b9a0b9c234881500b225241528849106200f4027853910220d4c0a14009936e091c01889bf018213444dc87d3044a17ac358887f09aa0a344b8865b050a1ae435b84cb08a20264408868f040a07fc103800907760b142d5824d115609e4330808506b611744cd40c188a204f429588cc8133080405b80c9006226fc3f58099044a03144dc4099840202dc0648031137e1fac4be80c10106076c15e8451058a04f4126818b05ea26e420884cb035e21fc35b84cd115616ac14785cd08fa02641e4835306be155c223884908ba04a2064c3a707420e8c4df81db12fa1fac28c82b0816f0b140ba87ba81672d540888176810b02141da803d009d028e32d80a303e1018603089170cb6028e26a86b10d85027653a80cf066900460678010812b1fac4df408d944226da03fcc1300fd022e35884e4803b058400e408590fa0ed203fcb2d054e0a4203bc6090df61b8a039c9b90e120b8c41d88cb0dee135408340678876019a037c0a3023e049c4e4406d937e260409d406b937e1abc4c087df05b1013609c83a7094211444dd8525115622b403c86d70c7a066200dc01b00d60e9c4de86af1302271c02687a9114201b415e89bb000a1a8433e806f153d013609b84d1011e091c0fe807b1199006e03589bd0e861abc00f801b00e618f438789c70b9613343d489bb009901ce03583a7137a1d0c357801f130201cc00c89c709a201b403788ab115a091c4f88841080d01ce03583a7137a1d0c3578073074e22ac45689f101d61c3a039c9bb08ca10f43f889bd1376007c00d80e3009901be4c086af00d626f400c89c700da007c00d89bb009901b63d487f905b101ae03b808f13021abc04e89c700de18e4123813700da29cc0dd806b03e208ec312851d00e61b42037c6af138e01dc0478981013a1d0c38b824f00ea06ec035806f027614743078b07027e07c40a4869080ef1abc4c080050466271c36a87f70ff21474367881507b101be2b2807280d701bc03581f080e7129424c88ee80e3205411b4069837604dc1fa806f03e1019e60988d5036e0412025c22b11162c7c609804b05a1018e0168bd880a7022408480e0809f1144134404d89a20a8a025c02f17b1011666e829a8087049408a40138986004a01fc9bd00322a7a01bc0770d3d00c656780d105c90096261820a801f1144007867d0e6d005e47b81ca801b0fcc22b83f68017029c561400787421d0c00c80eb0ac9001601780050e861a6c10e8007001618544c284b307f200dc4de802f000a2aa4128800b001a11441d0874f136e0efc6d88c5117b22d54231822916862f1c1b082ad04ee04443a1869b0c2a0fe437889850b4e262413e84b3000e35bc10e8659184e00fc31e8639102a03ac0d285ab000214140ad804f1682) (q (ReplayFast.packedGroup 6 0x37421d810509760a6c028805b0f0e11dc006803f165a14bc01180f3184e314403f40dd81ba0aaa045c123137a027c4dc89b7005a00146098bd9089616fc395808b01b2337467988f70fa6195c6978247098636c46b78c510a6e040c091800518262f641d983d304da16b42724103968612ec14d805100b61e1c23b800d007e2cb4011852f027a00dc56740d981b20376091809f058e26e206ccb55022226f44db809f137200b40028c5101ba03645a0409f800a122404f85bf017e26f400281df03c20e84047824709862b3c17289a70376040a04fc1250e86027a092c0050911048e00489bc821f304c0d080eb11ee11fc148410d86c211241328123178d040632a8292801b36c427b850b001a001a00ec5c9003a0aa2078c87f0eee246440182430afd03a607489ba81df131c13d40df81122d92049c1f1142207ea02dc65716bd014614d8100809f04f41238a0f091d012e15a89ed0b9d00de01b87888093008c29783de808b195c08040358736014404a802f19ba304c5e38361068e113c6288537009226e40478247032e309c4de839901be1224185804f0c962d0c25d805101ae134446689250182031c6988d6f1b6206f401a8b4100962afc022810f0f0e063c0478247032e309c5a0804b157e04f426881f115b61c640868459163a11dc31280ee80930144123813d10fe01c402d816d029e1c3435880d70d8613544de814104220a8c1658053166a012405f809880b70144038887f01e2050416581250212024c02d412580a226f40a0887f00e20b2c1088b350616114423383c3048a26dc02b8b0e81e326f40a0867d136d014601784c300a2004c09240a39372010c4de405b8e8e21bc43b80bf01e10126017808900b6028c02489e0824b04f44de8141022a02ac2fc4123968216545aa40cd837e047a04bc8f7165a35344d58479169203343c780970852001a08fc47708f203ba08dc00713fe0fca089c0091add03be6d889bb1b8614ec077410f9a6235141c3404f987626540f3804e821b304c56f85dd0a91041e3a181e48207091c143828b05660f3c15b408793721a842418087056503e61c4877b0ce103de6288abe81e707741f640b9936e0b0c30e408783c20f1405c8087098e004424d40ef8f1611bc00340cb800a128c5724061800a2dbc4df4007800e032c1e8405b80b6018200ec159003903ae18780dc81cf130c2f589be81cb096c0d340679826019a070c3d304de0c4a06ecbd913621062003c3cb081e001c1de405380a626fa026c04d137d006e00d89be81af26044df40d5800e07ca068c00703a5033e00384e2819b001c26e40cb800e0f52064c71b137d031e27d89be818b001c10940c3890a26fa05ec1f5137d02de003848081631fac4df40a18a8626fa04ec535137d026e0038522813312744df408d8b5226fa042c513137d01e6003873480eb22ac4df40718fbe26fa037c8ad137d01964df86b90fce0b5202cc055055a2d045aa825f0a41014e2e487df0119013e26889a2800f001c4de403f9a8a195c592401980ea1d42008c0110671003e1df80a705262cdc18d4007936e001c4dd8019000a004c007403d89860e8409a8024800f001c4db402582e600861238406803f121c12380e08013007c4df804f003e002401f84d50042019402985a30b3e291c01e8025077e26da012c8150c7626fc1868305000a14240128099092e157c59b829f0caa12b41a8809b0196185c048858507d6059411a403d807a0efc4db403d8132007c4df803f09aa014c1868509007a26ec1d68497166e0a7c25683eb06a1013e4dc84ab136d00f600f89bf00a600242d2803d0e8600142848353009e0c341ab8065007e135405e85a7013201bc28480590a4e0cb42af833280df02dc08180fb092e157c59b810f026212b44db85c7065e01ba029c01f137e02f400485a70bda014c1db83b9052626da029c01f137e00242d380bd0bda008401f84d50a122dc457a8317069e014c00f89bf03be000414989b680a7014c2d1881480a71d0c03887430c1e1c3c3a181c50dc605740ac801f137e1c5c01f802112d21ddc0028509017a009442f886b0b7e014a038c9f10e1d019601f802112d21ddc26a801f137e001428480bd004a00242d3863d02ea2b142f688110bde29040008af5062e0d3c3a18a6b138e258438b885f10d6172c4f8860f0dc60714029c0530ffa26ec0e189b680a708bc44f82f1118617d42808b330e76092c27383930b4217a2020c8c711662c12010c03f09aa007c4df80050a12026422880130742204c172828d00822b144088af5062e0d3c000887f0e8629ac4b0871710d627c4157860f0dc609fc117897312ea13a4280863f0041010600f89bf01321424216403f803e26fc2848099085a00fc00f89bf000a0e84172828d0986030404c850908a2204c09e8013048e02f4012800902ea2b1440883a915ea000409286b10f4a276c4e38743038207c40f282f315b500fe00f89bf0a1200fc4dd8541136d00fe4db805d007e009400f89bf0eee142400484ab0a82108c3d288231042070440a8743138e1854387857f0ffa21ac58282030dfa22ec0eb403f803e26fc43f86ab0b5a00fc4dd8273136d00fe00f89bf004a00240bc89b713e212ac43c881f0845009e2df85d90cfd007e020803f004e00943a186af130204ec03589c70d86) (ReplayFast.packedGroup 6 0x140ae812d0b961ab425980f9108226ec05c80ae8023005c00389b9000a1a844de89b7077e120c00783b705860a0c0008015048e004405f85cd1586004a00bcc3b0f4e192c3588b43052e0a6c059872280272b6c083400f800e26e400286a1137a26dc1df8483001a314404784c71a62091c0538101166e0af404080ef0f4e004417185bf0b922d040598042801b001400389b9011e091c006813d012500360918111000e26e400a874318a200143508d3119ba26f40068c131ade26dc1df800f02ba0af409685cb00661ab4259877901f20acc33e85ef053218bc38a89bb1b8617645aa8bc708ca0a740868b4119e602e46a280f50bce00a41a380e1002e017c1c3812111ee0342007c0071372001435089bd136e0efc2418015048e004405f85bf0b9a2b0c00789b9000a1a844de800100260a4a007c107056a27b456d860f001e0edc1618282801f001435089bd077e120c263800f166e169c062898d0b1100464de89b7077e001c4dc8005003a048c00389b9002a05643d180fd0c060dcc008401d803200043f487a107c6021a00cc8150be1004600289b90d42023c26382470c92055c01c8483010e0ce4008800100322b6c35889c7020d005600286a1098e091c4de81dd0f4e083410780c50612003c4db4007800e048c4de89b7077e00143508483011e131c123801513760eb423284430e8602ec00e86b103c21fc459b829d016a2734141832b01b619240e1849100d205fc15b801f0c2e17541fc8261031a0dda00ec005000e122200ac007137a26dc1df80050d42120c2638247003a077400a87a6803b262430a8743001a048c02e8007137a26dc1df80050d42120c04784c70fa6091c2598815007a02fc2df85cd13e22b0c3fe89ed020e012c13887170b4e04fc4f4800f01261fc41db828315b5005610780c4800f048c0028c13058e2d541328347137a26dc00a83d319e633746b78d2f000e11dc00e802318a22d0c56588df00b500760918d6f000e11dc006801d137634bc4de89b7058e2d5400a84b301e200c402d8cf319ba2b2c46f82b908c200146098c27111603da003c0071a5e048c0028c13058e2d541328347089e33744de89b7002a0f4c3ae8cf3007e008c62887611686213c022403f803a26ec6978123000a304c1638b5504ca0d1c2278cdd137a26dc00a83d30eba003432b84b301e200c425d8d45063d001e0918d6f08f20034091801d137601746e08d2f058e04445aa8cf30fa63374002800718a200fc02089b7001a00744dd8005002604f426189bd0eee1f4c072804f0b6e276c45988bf0c2a2624104807d028a29c414f809b054219f427f833d1399010661384b3102a03c401e8bc7008100fe0918d6f007d01062df8b410e32043a00ec123137a0b1c4db80550b9a02fc23283ad000a0efc00687770fa600740ee80e509c20ec4020808313b619f4159829d09aa2734000807913e227b427f833d00920c6417b4041800a077412388d2803b01544db89bd08ca0eb469783bf001a1ddc43f87d3000a091c6138063003a058c0b4813d08a201cc2e585cd137a003400286b10fe22cdc130800113e2041c020823f00fd01ce06f8072809311944a183fd0436087c1f48a2a804700140ee800d0eee21fc3e98247004614bc02480730bba1354044862d107a108a03fc9710125018e09180050b7e2d04163811116aa26f44db80631a5e33cc66e8c51021d018e0888b5507fe0aac0318bc680ab048c4de89b710fe1f4c51086030f420b8401e400796921e3c2398006808700146098449068e0f4c5a18cdd11be33cc565401d98a2048c4de801d1376370c67989b710fe1f4c32b8c2719ba00340028c131ade010c0918d6f19e633740028c130b7e2d0422483470b9202cc1e98b431596237c120847701c2011422d801d1b8600346a2803f1a9a2d2406a4043808622545aa8265002a0d1c1e9888b01c22d0c56588df0482011423b845b1a8a00fc04b8b49157e1e3c46789950235010e4de816b080a2a7a00ec12319e626dc3e986570e86309c66e89bd001a00146098d6f0ba201742598615131203c440a801d178e2d54018836101ea2b2c1a3844f07a6237c3ae82410ec211dc02284791a8a00fc22f800707e62d240528dc108d6004c3ca8c51007a1d4c2df85cd13e227b415f81c50cfa05045a08b5517b2047419d8514807b25b42f8403b9826222c07b83e7187630f41d288e707c100de0a68386806704b40af85cb0be100c60028c13178e0d841a389bd16aa00541e98c5116850056156823901e900360918005048e015400989bd007a028c00682c716a900360028055137a0e841728013048e00f408a80a9015602b42288acf006204f42618033024635bc00280550026091c4de803d014631446098bc706c20d1c07a83d31686010c6978cdd002a0a6c02d847703ba309c3588115058e04446d8844f0a6e12ec32b8d45063e1e1c6798001001a048c6b7800500aa004c12389bd007a028c6288c13178e0d841a380f507a62d0c0218d2f19ba005414d805b08ee07746d8844f0a6e12ec32b8d45063e1e1c25980ce801b0e545a08719021e00fc006403381be00dc05b8021007610d40c98033139901560458b410892048c0028c13068e113c4de80d919ba027c69789b9048e36c46b78657136e33cc01688f717b2015433783d30eba))) (q (q (ReplayFast.packedGroup 5 0x3ac47480ed1a5e1134022805b023d000e00080690195000600089b909a2023c0018aa9009d000e4de89b900960e4409e82470226003c6a28013000219bc5ec801716aa06cc236846309a2023c698836900d2085c3a18055007207c42aa88cd00ee3374033807b00061d7425d831f001e00e46a2862f07de00cc15c80cc8003005c5aa89b909a226f409e84510096003c1c88001137a26e40258391027a1344047804f136e01841df803f048e023c2a880c10c0a07f411385dd004a002a000c0150e8600e401e864f0002013200ac00f1a8a26f408889b9011e34c401c855107ae337400a8247011e35644e98121064a009405385d2802b33cc0098bd908c606cc1b48c5116862b2c236875d0976271c5e38b69137a044c18f80150b7e172c5a08019022e033200ac0130e8626f44228bd908da1d740348c27048e044c628870f0e2a193c5a186390976005401e800500c60e9c366802103e200ec166837700ee0ae447b8051151618945968241023d005e01189bd0011004e01f80310b9a00342e58043003e16fc4de80091ade02fc6a2801719ba26dc01689b91a62006c009802f011e33cc6098b5504ca0d1c5a080b307a609646138c5111162d0c0708acb029a00dc08f81bf048e269c09040138e8626dc00b89bd005a26e400d801f0062173400685cb008626ec05f8035071201044de80310b9a00342e580431376119c0348029001e169c2758829054208f407489f1044207b400940419456042c0848154806b005c4de802d1372006c00f80570062173400685cb008626ec23380bf072201a407d804701fe169c085848709d610ba018c00d002e1d0c420401f802e00342b34017807e005c2e585cd001a00d402189ba802f26f4004800d00d200c400b801f074e0b2c20a4031807e00bc4dc808f137a091c0068069006a0c2c244813d09a2065c4dd81f100622b6c3124031937a030401880408067003402e8033138e017a032c00100c9014e000805280db0004037401b8002006a035c00100d501a600080d680c7000416c405f80020b2202ec00102e1015600080c88097000406340498002030a021c00107c9010600080bc807f0004071403d800201b201cc00101a500c600080b080530004472402780020282011c0010139007e0008098803b00040464019800214c200bc0010c3100560008492802700040424011800201d2007c001012900360008516800f000403840058d860006091800f000200142df81910f4616b400c80270ef100160078001001a001c4dc8015184e31446988005048e33746098b4108920d1c008800f001a048c00389b9002a1d0c6288cdd137a) (ReplayFast.packedGroup 3 0x2444f889bd08a20024000800710fe19c400e8049004e207c1d7400b937a000400289bb00da00444f880030012013c26a8065003900164db89bd08ca0004003800d0e8600f4002805d002227c45108845155900164de839908a200040358007001a01a400284d50b62000c0608119119a26dc0098bd90016014c5108b55017e16fc66e84871682155447480ed1a5e314460983b303660f4c0898b4301c203ac14d804500b6047a005c9bd07321144000806b000e0034034800509aa16c400180c1023223340098743136e1194679811317b2304c1d98653155a01642ea825d18a215dc1e98b410aaa2d0c0708b55090e)) (q (ReplayFast.packedGroup 1 0x144dd800900d200343a1803d00d6017431280e7074e00444f8837701822114420802a80130004003803d001600144dd806d00220e9c001813d0316) (ReplayFast.packedGroup 0 0x1813d048e26f42288001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088060000880800000000000000000200040100004202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088060000880800000000000000000200040100004202000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088060000880800000000000000000200040100004202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 58, 76, 86, 101, 175, 183, 187, 205, 206, 215, 219, 234, 250] 0x4000400088060000880800000000000000000200040100004202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
