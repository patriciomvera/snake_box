import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba1542681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2744a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235c4c859)) (.fork (leaf 0x20220430841) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c634c61883)) (.fork (leaf 0xe619431843) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1762744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5388f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3184b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c23746d89d)) (.fork (leaf 0x15e2444788b) (leaf 0x138840))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11a804)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe15c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10d197) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0xe618c29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda14426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19623445883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1b434865) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239464869)) (.fork (leaf 0x17a2744d895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc56891) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e31c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x107147) (leaf 0x73066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbcd722e2)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2d45683d)) (.fork (leaf 0xc217c2b81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0x10a16f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b45588d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b23544c859)) (.fork (leaf 0x15224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1de39c578a7)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0x124818))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb7d68236)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023045c8a1)) (.fork (leaf 0xd619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19a2b44688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xda19422825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3946686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a452889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc0d7a2f2)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d857) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da39471865)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45582b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722d459895) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x104139) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d81b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x107607262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3344684d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb5d64234)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x10aa13) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22644b889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x15a29416825)) (.fork (leaf 0x1de2c4578ab) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4c821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f636c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11762726c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ba36c668cb)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee37c6b897)) (.fork (leaf 0x102a03) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a453889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be36c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11d88a)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba13425845) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b633c6584b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1922a444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec5a8b3)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca19431845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b43584d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224447889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb9d6c236)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3446684d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1c22844e891) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f841) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b454831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc2d7e23c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d2394718a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d234464889)) (.fork (leaf 0xde1a433827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e25c4781f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a899)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d459833) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10a175) (leaf 0x106605262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe15c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3746688d)) (.fork (leaf 0xde1ac3182b) (leaf 0x12a824))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e478881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb4d62234)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422644b889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc558a7) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3346588d)) (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f636c698cb)) (.fork (leaf 0x15623c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ce35c648c7)) (.fork (leaf 0xea1a432825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17a2844e895) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43a839) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x79072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e195) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1a233464851)) (.fork (leaf 0x1021c437869) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10914b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2f45682d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b633c658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2ec568ab)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1c61cc35863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d81b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3546689d)) (.fork (leaf 0x12223c46889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8d6a236)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xce19431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2c45782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19a2744888d) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1d432845) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457831) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2d81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c52865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e234467851)) (.fork (leaf 0x10116f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c23827) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a899)) (.fork (leaf 0x18628c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2d4598a5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a473869)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc33857) (leaf 0x132834))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb6d66234)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842e859) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c71867)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde19c17827)) (.fork (leaf 0x17e2c45788f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21e434867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021f43a86d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c457891) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c6789f)) (.fork (leaf 0x13625c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc29833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a23346588d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x13623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394668c5)) (leaf 0x1ea2f45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1b434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae34c63897)) (.fork (leaf 0xee19c2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae15429813) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc568a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b435865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x6a054)) (.fork (leaf 0x1ca2d452825) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14224446889) (leaf 0x13a844))) (.fork (.fork (leaf 0x108159) (leaf 0xbbd702de)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c631c61883)) (.fork (leaf 0xd619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3346288d)) (.fork (leaf 0xde1b435863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb2d5e2ba)) (leaf 0x10e1b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10813d) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f81f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x2022043c841) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c456891) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ce38c51863)) (.fork (leaf 0x1aa2744a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433847) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762d459893) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0x123896))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x102175) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x102145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2444788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb4561234)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13225c4a889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c678c7)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2744d895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1b435865) (leaf 0x12c828))) (.fork (.fork (leaf 0x109147) (leaf 0x7506a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbd5732e4)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c43786d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10114b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1da2b45282d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce19c23827) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1622bc568ab)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33837) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x4f01e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb8569236)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x202304588a1)) (.fork (leaf 0xe619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc4782f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15a2744888d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x10d1c7)) (.fork (leaf 0xea19422825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3945686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3785f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc48831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16626c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e234467891)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3344684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x85)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb6565234)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1021842f85d) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c63867)) (.fork (leaf 0x1422644a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235469895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2c4578a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21c434867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844f891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1be36c678cb)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1b432845) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x104a07) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc54831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2402803004003004)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a625449883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbf57723a)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da344668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x11e23445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba354668c5)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca19431825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x20238440861)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43582d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5d03a)) (.fork (leaf 0x16a2b452825) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224447889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xba56d236)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a631c61883)) (.fork (leaf 0xd619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0x131832))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a23344684d)) (.fork (leaf 0x102169) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227448821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744680d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb255d2b8)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10313d) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4781f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043e841) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c456891) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2644a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da394718a5)) (.fork (leaf 0x16a2744c895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a859)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x102139) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10c175) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xd618c2582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x20238460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb5563234)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de3a473867)) (.fork (leaf 0x1722644b889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda19416825)) (.fork (leaf 0x1622bc5588f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f636c6989b)) (.fork (leaf 0x15626c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1a233c668cb)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1be35c63897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2102202402803004)) (.fork (leaf 0x15229c52889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11d80a)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2644b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1a233448851)) (.fork (leaf 0x1021c437831) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b633c6588b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2ec578ab)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1b23542c855)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b435865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba3546685d)) (.fork (leaf 0x14224447889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb956b236)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xde1ac1782b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432829) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2b44888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb155b2b4)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432825) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4d897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x134838))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3582f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846c8d1)) (.fork (leaf 0x1a62cc49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2744a815) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c48851)) (.fork (leaf 0x108a0f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646a859)) (.fork (leaf 0x13224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2cc52895) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x87)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x139842))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11b806)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023045e8a1)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2fc588af) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c48821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19a2744688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ca1d436865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021f43a83d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c457831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1942682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625c49883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc05792f0)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ae35469853)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1a432845) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1cc32863)) (.fork (leaf 0x1822c4578ad) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x101147) (leaf 0x72064)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16224446889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbc5712e0)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1b43584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1c22844e821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb355f2bc)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b235c64859)) (.fork (leaf 0x20220438841) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11141d7c5530a450eae4ed89e315e10e964bb83a4875327144de8af086eb0dd41bb829a874f09c44a083a592f60a821d1c67315a10e8617e829a873f1d6c5c88754873b18443068ad1020e0e6e0978131053d0e6656c8555013208a21cbcaa30a550e562aa85228727246c48e829c8723148c1c7c37106de0a6a119cad904662cbc117427195ba24f41388940871b3dfc7c742e785ce376a1c5c2e71bb10e261738dd6870f0b9c6ea438585ce374a0a6c14d19dd0e0e0a68cec87030534675437f829a33a21bec14d19cd0b361668ce086f70b3466f4379859a33721b6c2cd19b50d9e1668cd885a70b4c661436585a633021b1c2d3197d0d861698cbc86bf0b4c65d435d801632ca1adc2f318b50d661798c5886af0bcc62b434985e631521a3c2e518710bae1758c28868b0bac61342ed85da306a17ac2ed18310b5660582f505aa2ff219fc2f517f10cf6567887086772b2c30942dd959a0b72032cacd00c90cd64d88bab13690cc6569809b08420482196c75b16ea1d62195c36d05350ca63708758864f1d74369871e8647214c523888886330a9430289230bf10bbe0928ad285d337b44378dee85cf373c0008dd085c7331436d8cc6806f2b4c0908037024d027604e8ad885a732dc1538cb8859b335466b817d8dca2b640be8ae0858b33145948cc6857f33c467981a7834e1c0c56a414d99c60ac467240d38c8e034c56d41139946328463a8b2318ed002e0058c9d1919002e18c811305e631741788c4f05de30fc1758c2f029a0b1416682d305c60afc0058f8d1f162efa005c00b17990afe15f8bda85c70b9c5f242d385c62fca166c2d318050b161628c12829b0ba4610411385e60bc417282eb05da31c46398c5f18c2316c6258c4d188230ec6148c1b02260b541668bfb17fa2fdc5f5814d17d1044e6058c0502262b4a18cc2f305e20b946438c8918ea31dc17d8c6d18b6313461c8c31161e30ca17dcc7718ea317c58e8c6085eb0bd45f382a317d10bd61668bea85e731441568c5285e30b941778c3c85cb0bc417982e505aa0b346068c0f180e2fec5fe8bf717d6052c5f442f385da3072178c2eb18550bbe17782ed05d2307a177c2eb18590bb660a8003182d0bae61182a518490ba616282e518210b1616982c518010b4e17182d317e10b8e17382e317c50b9e17382e91f163e245de42e980162f2a173c2bf17b10b9616282d517fd0b1616982c517dd0b4e17182d317c10b8e17182e51f123e1c5dd42e580162f22171c2bf17ad0b5616282cd17d90b1616982c517bd0b4e16982d51f0e3e145dc42d580162f1a169c2bf17a90b361628bdd059a0b4c7c18f8117690b4e0058bc2859b0afc5e842c5858a0b347c28f83176d0b360058bc4858b2f4c15fcacd179d002e5648bc0801300245b4800a857700245b3800a857300245b2800a856f00245b1800a856700245ad800a800f00245a0800a800b001458080068563001457f8006855b001457e80068007001457d80068003000457c8002854f000457b8002854b000457a800285470004579800285432b3c5658aec853f2b345648aea853b2b2c5678ae885372b245668ae6852f2abc005429593f2002a143c9f5001509f6443800684f7221400342799106001a138c87f000d096643e800684ab21e4003425390ee001a128c875000d093e4208002849b20fc001424b906e000a124c831001508fe416800a846f20ac00542278df2001a0fcc6f7000d07de37a800683eb1bcc00341f38de2001a0f8c6ef000d075e376800683ab1bac00341d38dd2001a0e8c6c3000507063608002837718d400341ad8c66001a0cac631000d064e3178006832318b4003418f8c56001a0c6c623000d062e2f88002831317bc00141878bda000a0c2c5e90005060e2f3800683031794003417f8bc2001a0bbc5df000d05a62ee800682cf176400341598bae001a0abc5d5000d05562d3800282a7169400141518b46000a0a7c59f000505362ce80028297166c0014149800e16640024147800e165c0024145800e1654002412d800e1644002411f800e163c002411d80061634000411b8006162c00041198006161c00041178006161400041158006160c00041118aea0022087c573001104362b780088213159400440fb8ac6002207cc561001103de28b800881eb145400440ef8a260022075c42d001103a6215800881cf0bc400240e585de0012071c2ed00090386174800481bf0b9c00240dd85ca001206dc2a70001035e1528000818f0a8c00040af853e0002056c29d000102ae14d800081530a5c00440a783260012052c1910009028e0c7800481430634002409f83120012044c1870009021e0c2800481070564000408182aa000203fc153000101ee0a7800080f302bc0024077815a0012039c0a9000901c6053800480df028c002406d81420012035c09f000901a6039800480af01c4002405580de0012028c06d0009012e0358004806f01a40024035806e0002019c035000100c60198000805f00c4000402d805e0002015c02d000100a60158000804f00a40004025804e0002011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd8c1ab8cab1946328431f83571956044c6568ad3191a324463d82ed18be034c630463f95a204dc569435786ae323231dc28504c918e656d87f1172e1fd20e3c1c715a918de4e38645066918d6182830b05350b96570855d15c205ec1724633819e032c14d463195a2200430683c08c5f2b4c147805d024118b669287651a4d10f621e829a8c5700242bb4127824e2b4a2d4c2a3111e173c2d446298eba0ca2313c39f03a61d841504625930a2634578462389a22b8a2fac5f518110d5e1ab8c948a7714ec7a9461d8a763d4215fc2bf186917962f28c448c372b6404d828f0451185e56e885713ae24f21a6ce3f069a3902309ce9112fa3a4a125c9b104961642308c773040e0a84307c005053d180e6da82891b6517fe6c38d631ad517f671f89011c8103fe4c38af081fb2b4407f8b1901f913fe54284ff15c117ee16c849c8bf305ec24d45f789fa13222e6c3c70b9a0a822d0c17915b113262688b4b0991141e4bc897515e1125e48f83af875e2b921aecad1020e2c1408143598aba08a21a3c505033a135217dc5b1119d0a264128adb05122b62179cadb04d60972178c219042e0a6a177c49715c10b9628385a085a70a8c2d442cd95ae1ea45c787a4858b1b443d040db8106036c14d414d9246248414e412b95a60bbc589812a821738fc1a88e4081b326cc5d789ae80170b142fb814d059a0bac66982d306b20d1c00582e505e20bcc6598cb505f6042c6308c5f194632846188c3301b2197c568410b987231341ae8c5f194231040858ad286bb316c6248c5918de320c6468c98868f0d1c634835d022631fa1acc35d02260d646418c9b001632d22fbc1ab19f90b166888d0f0bee33fc1628d008bef0bac667837b07060d960d58cfa85d70d942fb835719360bac1ac8c848bef32c41ab8c9519190d5e1758c8118fe0bec176c2d518c90bae16a834718d50b561ab85f70bf20bac17685f505a917e615f8c368bef179462345f5980a174c60345f39b82001c6e145f19bf600146fe45ef9c12226470545ed95a63b0c2128ec08bd717ac56f8f2714e23c922f5cf2509563c9a29dcae51e9e14ec7a645e99ede0aec7b8435b9eee00247bc4359868e31bc1ad85e505e2312a1a3c3590bd20afc1a345e98bca312215fcc3115ae30cc1fb41ab99e206ac67882bf15b61c2467941ab95aa33cc0d58ae285d337bc1748ae105b637b2114c22915b1179e36c87a08bcb310404e8c428bc7328465186bb0bc31ad415045df9c7239347278e3f1c8238cc5a78e2a8bbb16b433545db9126272c2d788ce8bb316e44e584d88baf0a842eac2ad053d174616883050551173642888d68b971e9c56b45c7920e0a820c1c75503a6060c15045c58b4a1eb421645bb92762b722d3c79f15ad08261048aee83a71d440e987548b4b1ec43da83c68b3b35dc6bc87b915ad0da67488e93131e2b72195c369065514ee29d859d15bd14a62948ae48b470ec406f83b68b430b6424a459f8e362b520d3c1a70e122b6a2cecaa115ad166e40087ff100a2b4456a804d0201166657184e90342132a2cbc67115a112960bc822881831294253829e817b02f4060829a8b2b114c228829a89cf136c2738aee8b27245448b82a08b2324f456e458f942e2b7a2c6c6b70d722bc22c5ca49148a290c52382a10d6216263598af08b0f3c245258f0a8a330e941d985179316264415044e3936e2e244dc44ab89c62b8a230cae309a22d34265424395c20b3c252849d165a125a094cad902e608f4115405193ba279c5784041859e0f441d9403f9aee090c6bc403d91220a7201dcf550abe3d5a013c4fb004d00a66958d40804f0b641a1402582522b4a011c519007a2b5401f803b15a2014402080270052008c0128ae508c212ac20c85170da62b5a28bc51715b1161656d86ff0ff1145e5688ad515ca12ac4e5846115a215ac28b8ada8b072b8c222858189f615ca2bfc94515b915f64368a83081515ee57184450af313f42b94517911a1024322851684bb097456d457595c613245ae84cc8ae71324571456f9e720adc79d456d967a09722b5cad3050a04aa2b3cadb050612b22b2c88d136d158e7848f0b14aa295c150456195a60a3c095455782562b4a29fc2a10a7b21444a2453788662b7a092cad31622049228cc0250046014428c82ef0a6e2b62230c46115c514e67318e788a6f2c4456945339d9a0acc767451b9eb2146a293c4450a450b8628782e0898b13147b1451b898a3d8220aca3b15c1093e12784148a332c4c56945178cda23440c783c68a2b1e0436245138ebe1d8c57845099e1212a478544f195161322272c8f516ea23ca26cc8cf174e2332262cf5d05723d7a25ec8fd14d22342256cadb041e096a255c80d15ad11865378a7715be10e42654455832a07cc150444f8ea22e4c3a9442d91f623f4578442b90de2b8220fc1ad0541106656a871917261c5a20ac1d10539103e6bb82391af1102e4768ba711d51026568880707fd097e12f8ada874f0e9c56e425b84b62b6a202c4991692126a201c2b90acd10062938ae487ff2b444e586450cd50fde3088adc87eb2b7c23d84810142129414f43a186020e821f9cad50b6e1d8439043ef82f612521f3c6e30ea10f8e3d583c687b323bc5d188f2878f23fc47c82a0878b2b6c10b81b704b50f0e2db88ff11a50f063378ad0877f) (ReplayFast.packedGroup 6 0xc3c14d46f790ce19f237ace9f1d0a399c73846a995ba270c2c8469f95b61bfc3ff86488a9b2b84251854d09391a76570855d02f2125234dcee91df50e1e76e8eb9070d1a6674a8ea68d2f39b474346959cda3a02349ce451cb51a461748e2e8d1f386c71745f39c3638d22f7c5f30bdd1a366be8d928c2b35f46cc46119aa6359a301cd531ad90d7e1af8d40835706ac68e45f19a0a34722f5c1ab1a2d17a66828d168baf0e1434f8e96870b0e1434e8e82870b0e1434d8e6e870b0db434c8e5c86db0d143018e46868b0ba42f88e3085d30ba41a2836d070a3792174c2e91c390d162b783450d2e36aa2b7c5690d2a36522b4c37d0d2635fa1bec3670d2235a21b3c3670d1e35521b3c35f0d1a350a1afc35506fa34b21aac1ab06ce34620d5c35f0356341a1a9c355120a243c1a985d68a2b1dac0ff86108a1f1c2c4ff82a70dc61b4428a42bb901e0aec4e98a75153a2af2214cab70f790a4e55b8614811b0a4c046408b8852022a18ac4290629019e28780668a8715a42a144bb8ad212ea161c5690585091e2b4824685ab0b5435442f585aa324417a85eb19510d7e16a835f0bd2324a29dc56f0a751a962b786a48d431a8435246f39e0e3c5a378cf051e2d1bbe7838f148ddb3c1478a46eb9dc63bd2374cee31de51b9e758838a8dcb3a3c75146df9d1a3a8a36ece8f1d411b3e7468ea08d97398c73d46c79cca39e2362ce3b1ca11b0e71e8e508d8338f472946bf8702389a173cd9f05cd1ae66d082e68d6735d46c546af9a92357a356cd4b1ac1002e0058d388d57002c69b46a999220d7a16ac6a905aa319a354cc6318f90d6e7b3835a87073d941ad437b9ece3daa1b2cf651ed50bae1758d20867f0bac68f400b85d6002c69142ed867e3422175c6a906ca0e0c1bd82ed05d63342354c33f1a191a9e19f8d0a86b73da41ad44c59eb6131229dcf4b0a751a967a4853a8c3b3d1c30e46a39e8a18722b7cf230add1a86790856e8beb3c7c2fa45ed9e3a17d22f2cf1b0bc90e2e75f838a87133af41c445339d7614cc2f68ec68a6714cc769469f9cfe1a76735869b9cb21a6672186039c5a17c61748e18870337ac1c0437f9bd20dfa1bccde706f117be6f1836c85d30e142f785f11bc20ba46f845f18be237fa2f7c5ef1c190b9e6d882e686c336bc1b043499b5a0d222f9cda906890e1634b83850be6369c3018db68be717cc6e246979b221a566bd86939aca1a466a8868f9a7e1a36694837d9a2a0d9e0d58d0286bf329c17a41ab8bd606ac1be8367199232941af41ab835633d22f5cc8f0bd3318c63c42bf97ee0afa1c6cbf5057d0d6e1c6835b0bd23dd21adc35b1ef90e361c685eb0bd23dca2f5c35b1ef515be2b78f370bd63cb22b7c56f1e8117d62fa8f350bd63caa2fac56f1e7d17962f28f330bd63ca22f2c56f1e790e2e1c585ed1d950e2e2998ed687130e242f68ec8871314cc76a4387870e17b476243878a663b421c0c381070e0ba46fc43878be2381a1c0c5ef1c290dfe1bf838105d237da1c0c5f11c090dfe2f78e1286f30de41bf82e91be90dfe2f88e0286f317bc708436d86da0de41748df286f317c4700436d8bde383a173c2e706da180c6df436d8be637321b0c38b06c2180c6de43618be6372a1a4c3890692180c6dd43498be637221a2c387068a180c6dc43458be6371a19fc33f07020bb46668378867f06ac67c42f585ea0dfc1b6836119950bd60d58cf6857f0d242f282bf068a0bd419f85f488971b7456b443f88962b8421f8a0115bd1a2e79784ff1e6110962128ad287232b942a883908d132b942aa839082b70a9c0d7817502b503fe7488e9306d203fa2fdc001112a21a442142f395b6069417945d195c215442fd458d8002174221bc2a7086e05840ad407d854a02cc04a807c8b170a9404c807c886b290c522858d0b150aa600082af086a0aa2193c32715a90dce572837307290c8e0028322877f0efc57244c989922b8a343c6590f060c62035c07300d60ed2036c06d00ee0ed21ddc3bb16260ed2342cad70f522dec3d34125824a0092058c2ad016114ae2958ae48a47148c572452d8a5a2b9224ac49515c11a0e3d28ad68d031e8c56b4007800e20d233fc72115a919f60008842856f0adc548467b94322b7a33cca3715c10ae615c8ab08cef00144444571857615c2081c10315a119ae3358ad08cdb19b456846738fe22b6a338c94315b919be49f8adc8cd30004154461f813a2b3c30f466792822b72159c2b313f511ee23d8ade8ccb0a9c0ad442f856610ba331c2b10df51986152807c820f041c568410182022b42082c10515a100e615180388903120456f447988f22b7a23fc47f15bd11f623e8ade893b1274570449b89362b8224cc49915c1073e0e78ad48393072456a4075800601d20e2c1c515a9072e0e58ad4839b073456a44d189a22b8a265c4cb15c5133e2678ae2899b1334571465f854e1b12116c22d15b108be1178ad8845708ac56c4299800e0a62118c23115b1134e2698ae28caf286c56f4655943a2b7a329c71d15a9194638f8ad48c9f1c6456a464d943e2b7a325c2bb157900260048ac28c931fdc56d46478f422b5a31fca1515bd048e0918ad28243048456945258a4a2b92130c26115b5098e1318ada8b7f1fe456d45778fe62b6a1b1c7ef15b50d5e0048576809f013c2df8ad485db))) (q (ReplayFast.packedGroup 6 0xafc2b48d9886ff1fb41bf46bf8fda1afa19fc2e3067d0bb617182ec83570afc17181aa85d70b8c175434585c61fb415f83448d230afc17187ed0d210df617182bf06f90e1615f87ed05c60e121b6c2bf05c61fb41b68e5a927f0afc17185ea8adf0b8c15f856e927b0afc17185691b2524ee17182bf06bd0d5617182bf06a9044e17182bf02250d9e17182bf06ce35b2357c00b0d5d1ab600586ac8d430e34350453b871a14ea352c38d0d4917d61c685f48bdb0e342f646eb8d161baa374c68b0dd10e264178388871720bc759838a92671a2c76f48598d163b8231ec63d0c820a722acc85915b910762ac84f9083a0a441ab492d95a204c4024810686570a6c195891f85ae0ec202ac1c700aa073248ec43115c1245e4258590922b06dc0dc829a922717fc6a68d5692231edc3d982a088572a142b942db85b610aa486c1051606040a41bc869106d242e3378b9b0ccd242656980b9024d241e1e980e3053d240e56a867f171a167a1a9ce3f06a63902474cae30a0a06cc2b94813938e204a1e9c3cb07a62bba1fbc3f715ad238e56d81b10506098a470cf111e26161c77c8efc91bf203432748db9e1203ac78548d9857e0b8c1aa862d005123362658b61099923161c68f0310f61bcc35285ed098a1a8c28d88bc9173222c447829c8d57292c2588ae080170b8c35588c51a2622fc45c800a918b0cfc00548bf83de33fa345cae31db210fc76d42e3998a1a2c6628cc7117e0b8c56b48bf82ca2b52345cadf0896331a1c6c68b15c50afe15f887115a216f41c647ed8fda2b7245ecf6d06b522e617682ea8f871f0c56e419995b602dc1458198916b18b468048b395c20b6427d849491632b7430589910b7503ae5318a61054103a607580e9076d01b647881d3078d01ae035806d020d22be6518137194122ae02e8ad2914f017c32ac043007109ee56f82a10caa214c13d88d691472b7442c88138c1a1642255ca710955106656a8a6f0db21062255c4ab15bd202e4058813085909664688259119d07ce32381f30d05165e56b880d0b2d011e0238038913b21a414e41d583aa1d4a202c0c1080914be298852e91372b8c0d2888989c2132a3fbc3c70fee0a82414c3c710511fd672f8e771d121fd2443c3c70542214c46b4827904e235a442c4ff11dd0d3e1a7829e864f2b543ae86d3064e2dbc33f488389ae2bba40bcadb0506205a440c75d054121fe060847e90fb3c0c37987ef10f73c4478985091dee3bf2423c8470cf921e677e8f0c82e32b840b884a7080921de7388e851d310bd656b868117161a0a16ac3c711e9044e16a811305e911a6234849a90eb09ac4108ad690e30e3402782be90df387c71948679e12298c78541ef9a4a07bc69348619d220f5c749485d8092073a42dc55d05b20ec45ac83bc90933bac77e484595a6026c09042c195ba216456482c0908734943b98d269083105c41fc0250b460e6a41ec13115a5145e74885171d2520ee0dd81910ccd20e62bf81930b2120de425867c86070c24181829a841b082c106829a8163023c058483591de2e8447848338d9a0a720cccadb04d6066412f48319a4a1dac693482f9d6a1bec75b47ed9bba21646ef44a389461fb2416cd770f6635e2415c39b02011fd637286f50dce3ab437483890fe920a615085cd10a2209e5b788d4904b1b5c524863e90431b6456a41f583ea172a40fc1a715a920767448e9c90332b6c14588178362096a38ec4fb09a50186030871c901f0a1425647fb81ea2bba3fcc3c70542218447a47f790a6234a0bbc64f02ee19423fac6ed1dc21fbc3f9ceef0fe33c0478847ef8d4217b426286a306ca146c1c147ed89422bba3f1c28515a51f866ab8d6a887b10f457147d791a22e6c46947a595c613f43d2479b8c16251a2cbc6d30c8d060656885b511a21e6c0c08b770b2d1f562c781f50c991f2e56d825b166609822d5c5ab05a51f2642b817f919e05fc46b453f95ba0e9c1d2860b0a7d1f0e1d282a110a219c23decae3034a1ee657184e108c11ec656e8857153e16423d5c5b914de233a3d4cad113aa16e43d3cad10c1a203433547a595c606c42b947a395b215740bd861a8f3f2a8c56e479d95ba182c39d479b830205fc33647998c8e06442e5478d921a2424578461795ba2a7c30b478b8ffe1612061c5230aaa2b6205fc0bf01860a6a2e3c5c70f661edc3c545c78f5e1edc3dc87b30b8e2bc23c5c90b05411e1e27f850511d5116622c84750a591df61168b2b045d1dee10a82130df1073e56a81c9164e073a2bcc19d0af11de627f84fb11d51dde2d782d28ecb1c34385829c8eb71c3c265474f83420a6a129c41701720fb20c1c8eb11de094c0c147498e0e1c1414e4007835a06ec00347478b620b4a3a0cadd0c0a2a7c39d47038c661c0a39fcadf153e215c33d473b95ba215c354473785420f1c43188f48cab2b7c326865510a61b5c150473593fa27fc14e4733909a19f2395cadd0c161a0c0dd86668e5306c40ce8ad50ffe069c2df472789be10f22fdc84b0bf51c7e4fe871e8e4b291c52482a08e4321342fd471f909e17ea21ec4cb166e134a21dc43b08791c7602180c3033600e238dc2d70cd11c6657285550a461c5e10a821305351c460ba86648e13079c0f5829e8e07105c1f646fd850609ac0cc8264808b01140d980388df7275c56e46f9861a) (q (ReplayFast.packedGroup 6 0x17244fa4a8592222b5a53fc6e10ece1d62471cae309d20694265481795b6238c58d881694cf24e45d98a6693ef225c4fb477f9a4a1dfc6934a77905a2b5a53acd571ab2353c306835e921f38fc4878e4094e3360c6a6861094772b8c37f8a3b0eb525663558958927324e449b863e94db225c2e788ea94cf24e449b858e944b270c44684e2890f3bdc2438ef8869f3c247858a571449042e71f8e4102160d3a531cae30e3a2cd42c14a5b8cfe2dbc3284a4f88f605960b28ad69497270c2b24a498b921d843aa43ab8ebe1d8c1d54959895e2562520cad9050a28fe1178087045128f61428228947713a456a497f95c205ec4bf456593c215924f4c08f13d102865708173014128e63fe881b0c91164e71f85931c8128de04d841707611ade4e68ad70f3e103a358c6b10d6e158a42ccda504ee368a175c85905d628d468d42eb85d634ca51acd251a4e2cec6894a299cae39544928adc944b3c242548f0a8eef19043bb4a2395be1b6442b8a1f8c7e2ecc2c74a1d8c1a1e9c3358ad51002069456d43ed87da0ff41f88aee87df2b842a983ee933f224c2d5471d888a1c72453c649133e16fa3c2c1a9114d07b63c28ad683d307b40f48aee8e2b2b4c20b80368e271c4c38a864688830bc42208664943739d47888e891e023a744fc89848adb34042f88ad51a5e34c40f78d130bd1031656d80c504d6097e56d856d04bd26760a6899c943327444ce8adc901f203c56d4a179d323a6c3098e7d0d29285656a875d0daa1942509cadb04ba2c7c13146eb952a0ae2359c6b31ac635ba374c5950a45063e336818f0cd50e2e1c586ea86f30e2c374434986920de219fc33f1a6521661758d348dd72164375453390b23bc21c0c5331d2a3aaa1bfc37f0fda0e047144a0b86fe3892499c37f1c4514ce299893287133abc1c4476d95ba145c3b8876d01fd205605d8ad2902302ec569427790222b5c40a827715a1204656a881115ad19ee05d8ad2816304b433d4021804202c2082cad1026221ac082472b8e562b5a4f7c9d5141526fe1b589be900b2004402416d82ba05b2453c0b5114d24765718a8b150624742694837911620da2bcc57915c51e2e3c58ada81872b943c280c28bf724842fd472193fa1c82022c30100891c9e57182ff0e4d17e657085530bf115063cf8540935b01744f749a78b62269a254c4b70951242e4d68ada8e0b242c56e465f8f021b34382865e8e3f248438f433b87ee0cea15ec55915920af2042c3f7159202122f8c6a70be12846569808f024d08ce1198ad8941f111c224829a941718345054a0d8b6a2352505c857153e251a503c6cd0c8d280e2228ae094032b8c1d089fb89be132a4fccead071119ee33d8ade93ef173c0c1467b8e4a1b5c33d49f58ec21d5a119c285046511062208443053527ce20d83ec81a70324066829a817702ec0698ad093e32b4c0938b0900491b9e37386e893df02d40cd865493db161c57049eb86aa24ec01481ef1a2527a656981271616155a4f2ce9913bf24cc754853293b7296c785477d8efa2b62440c761110104f66518ca1027a2b4a4ecc9d1066a270c56e49d78a12158c57049d39c7e2d3c72046998d320e1a4e8c92515b9273e4a4803d912600f24e6cae50a4a2d5429549bb938e26ea4e2cadb06c62e04324479f8f3e2b5a4e0cad3050a049a0d1c19f03460a6a486c90d15a126fe56e89250c6d0396072829e936b35ac6c048df95aa16e446f40d581aa1be24d7c5ed0fe721643f948139e2217b224ac9b9170626ba207c81315b900fe01f840f15dd02c61cd80b081c31254070849a92531b845418753172e1d5a441c92712520a7226ec4dd110526b61318b1b04b51c6e223871a8e03173c38085ad05a5269e38085a8933b271c4d846db95b2157425244039aee24446bc420587aa100a100c201040a2bba0b2c1650db62b524cdc0970cc121ae05980b5053512a625484b515c20a7c52a886a932b3a747888ead1e020e244c2c8591ddd260e04d89669303200c535864a92ff2b8427e8494895f12bc5258ae092e3196c32c829c92df048458c812292d71ffc323444b95be112c31f496985b60eea4b3c3b7168a0ed24b1c09b076d258602d812492bf026c569495d90021834335494f95aa13a44a7495981d62556001829e92a3000c1e8829e929f01340e3494d80b20a7a435c0030541028605082ee8cfb21ac33e494b93c215f2116cad904622c4411649498c8a272c4d8494591221cca4a1c28915b2026c114465d8c8a197441e810688132b442dc8408907b191441e8ad0900b2b443ff880515aa0124080416d82da0684332416582ca112c56f48e1913a00dc2d1829e817702ec56942798bfa39220bfc8d702fe09e4150421184222b6244ecad3025e0244093487d95ca083c1ca41ff9a4a349c0ff8207053d21c621081c981360ec204fc1c7013e0722417c88d139626ca3fac133026a2bba3f7ca8307ce17ae44e840a85c30ac415040678172034456880d30b7d019603382e100ca004416e438d8bd60e3443e45eb95be0e3478186f311c21fba1afc2e31a262b444388c770bd600a445a835e8d170e34417868b1c9e398472487f492830e343f746e7905e1b9a1c3c68b105e0e1a2f2c38d0bc914ce41785328d4f0b8c35345ef8fda17ba174c2e30fda0afc1748e3486f31fb41bc456985c6) (ReplayFast.packedGroup 6 0x365c1a44b5b805235646b5414382862bba5acc2d10cd12d5e6808ad51d32285c4308b330d2607fc347856f8ade17ba3f8c7f112812d4e25a84b7053d152e1e3854a8d573c243558f0a96a30dbc38d4b4f8b921d52022c05d016a0112388c2130e2116962d283e280ff14741c7807f08f5043e569809b133e04ac08787f4917b22f414d499f95a604944cf896e9697026c4b7499f82221fd2348c5c1133d197e371865e868b1a441a28693069a385a5a4c05113712d1e36b8a2084ab1a3c349425184aa09442bf42f595ae182c41d82f4968b25ec3824a3d92de2b4a3c6c78d11e9179e56b8a9f0bcd165e6bb87971af100264118008870b2b5c40685970e560a8215fc2bf070a39f4309869890bf28f456c484790be211a5a1c36b07f6094a58ac48108fe1e7c58a439586d60e525a0cadb15862aa22ddc8570b7528661b58a188b672b543b085b30b3d2cf6322880f15a52cc619b8124909f344c427416982d20f020edc1db02410b163068a9f0589213e49f8b308def213c37b4a4f8c1a293a2dec5bd13aa215c4674b3b8f2e0a7a59bc861053e2cce74883d11d252cc601488b505c525467488e9310c2254428b4a4795be21545234b1d909e16423b5c76b0ee60a823ebcd771b01152e3eb85b50b9907560fb81d48a5f09c441d82a084c7098c56d427f8a9614ba133c0231639098e133827f04c52cb6348869296570dbc0698ad2960f29345298af08c87190c2d7866a95d3173c3a84a75909e103a514c905054127ae48c89e1136d22f61c7858c8d471a8c28d485995ca14c42a5852a8fdb14c429a8aee8bbf1e7c54f847a8baf2c1c574403b945200ec2ef438d807622f21c3c03b071902ee58380bb14e90b8e58380bb13d50afe51480bb160e21641c387ed057e0b8c2eb8ea685cf28a401d82e6918b00ec462468b945200ec345435f81762c1c1af48d9960e02ec46c494180762502349ca290d250ba658380bb10b20ba22b4c0bb160e15a2365ca290d9514e65148538835702ec0d5469181762c1c348437d81762c1c1be438594522c1c05d8859070924fe05d893e8adf02ec583856e927b02ec583893c927702ec583893a822702ec0894029960e00a21b3cb0701760d9a357cb070d5d002e583800b1a923582262c03b0989146e01d851a965328a472f4b25960e351a591cb071a892c865148e60949f27543d845c5859a293a2a4cae50a62152429643e38b8a0f8c2164b1d80a600e2292cae50a5a2cfc2924b1b84e22c2a22ac27108a92c660f6820f0c712c5e0b08664949f1a0c342879f149d2c560b2864694230a0409c8a10962705ac33247fb9002271c322845486db11fc3fd80f988f603e423f4345960e28a405d83450d26274c1b646ab8d560ab40754b1195861e2a2d0c5a1128525fe2ae897e942b02dc56946158c2a0d2249acad5009a2b540b084ef89de071a073cadd15c613442b984c906ae12ac44c84dd09ce2b7c50a873b10ae24d455f40e581ce029c14f407780ee01a40724b0f90ae2afa4e9c9d31c5500ee01d8ad88d5b2c1c6a386ac961b35c42ff48338c0e2c2c113c3c116da0e8a0fac22703e91e5e1208ad888ab1e5c318866b02d211522d6c5ad10652c2e32384550d051c460b0871096132b74428833a960f34ec0f68d3c960b2b8c274843c9227358c6b7891296032b941b58555158b2b94562852280af015c14f4aff85a20a6a57ec9851e012bee44a889705390ea61d4857e948f2b7c523864c8e9f06a43a74af98d1a17ba57bcadb050a034c3e54af58c86225c3804af39506218c44b85cf11e12bb643188f095d7052c4784ae9817618b456a81ff027a27aa573cd77047a35e2567c2411a9a35e46ab89b4959b2b6c14280d10f952b2e14281a504d602dc132435581762b4c64688af06a92b2625584cc8e4f2b8c21c8726957b191455e4ac78aaa186a560cac10177317c63080bb15a508466ac8d6b14e107b610881ed15b528f604d8a3c8c4324cc71b433b95ba275430685ba85270cec1498620958b2d7c2944ac38f021e0c14e466f95ba16ec5d7866e95772aec5714ac1822632323decae308721ef255fcadd138615fa55ec8070aed2aee0d288a189d2133244fc89f114219aa55cc1af03660dd255bc1a903420dd2558cad30aba026c1d98ad305b60b3c16c839b156223c2170c3d113160b82558c5d300492abe027804d11a92ab62ae81c895570b642ae887095532b6c400863895470b6c4784aa1869236046cb436182f210da1a4c85906910b9e42c86b31ae20b9c6c286bf1b361b141b0853912661b3c71b86e71c9a1bb47308a1b128117be42c85ee952b21641b046b990b21ae2548c85905cd0d1642c83448d232164348436d90b20db2547c2d909c920ae568809f1055082e36d820b15b10b86170829e910b13ec4424a8d859219a2545c3b7076a109416d88f4871b3bdc57085331e020e343798eeb12823b9c2c38f1088030e3c20049c195a6026c4e04a8995c610c427084ce8fe705ec24f42598956138412c85b915a91b1e56889d50b7219aa2efce1f1c72177c3608e610d8e39d43678e890dce3a7437689f90fe6250245ece711d161b9437386ed0d42131445e851b0d4617b47888f01130a27e474e86f5150f184c73e4937878e17342db87d6926b064c49b893502fd1aae25786ab053d10fe21f8ae293eb)))) (q (q (ReplayFast.packedGroup 6 0x16543fcc38f13351e6e2ca88bc8de7085c1d0431f863e0c7407e469392f61e6a28dc3c717ea1fe215fcd131a022b541718b570c22277c57c85330d1e3c0434986f3057e146a5fac5c910692fce287829c97e3172429f4bef8352132a4a2c735128a0a725f6c63313e52fae25588d697d312ac27485da92b33c247858483171a25625f3cad717cd258e2aa896297cf2b442244be5853a1cd4368858e97c71e7c4e64be181a62b4a5bbcad90aaa084c5bb4bdd90da27842878bdc97bf084c1df4bdd94da0a725edc215077d2f662748b61099616640d4838f0e360a6a1c1c1f707490d961b2838296b30e3c5ac4bd7871e1c6c38c4a7181a618ea3ebc5a50b951da653887d68ecf1d9c3b48af097ab2b444ea85af12b9122624584890a450b1656b878110020b125e9c11319192f4608985e8979f38dc5e6ce4d1595210e1b58842921f0dd41d7451b9dda3bf478985ed0a760d9428d83829087154429145e5970e2ca4487868f08062be228dc51b0bca3c3478785090d373b9434d42bf8d2a0afc42186989747143c5d14bbd93c22892259c4b315bd0e7604f839c8a8f151c56f4ba38e3e25c25c5ce8b1d392dee04d89f0840734941018d26967b0a9c4b84b25958616d458543f5825e04cc09883f49647270c55f8b2196f619c2567c1fb053129c66b18ad917462b3c5384793971634923b5cf0912b23c2a35ccd250ed6349a22acadd0f261152032c5d305b601921bfc6b906fd2a46548837e8d7f1ae435f44c595221afa1bdc4c506f50d9626283648d972c843654acd964239da565cb211ce90cfe19f8b2485d70bac5924a959b3a2a5249acd311645157e2af8ad8870b09c41c24521926a2b6203fc52100fd0bd617a8adc8ff71fec5684a8b92ce2a2a50eca1d15a11ba63748ae492372ef456e448189022b7237bc91b0ded190e3218ad0958f204459e4a67958e2b62527c20f159525fe4bf8ae08e3b299c56f44438e3a2b8a12cc4df04b102c60a280b08043007c010431191320c420cbc443032d11265278adc844f089c568416d889205b2072c07901c929fe024813103d6016403a45ef959a17ba077c0ef01ea11e623c8ade896704cc09a87f506da1fb4259847c84232b4c3fa89088077358c48982111b36365c54a803a92c32b4c09889608607206c53f42c795a6106c05c821504260c0c14d8669066e0b1c528c36d0249170652882b88b5717042d54b07960e3c2a5e5cad113aa25742d78ac297932b4421a87250c12089a5a9c2c70cd12a9e569841703b72b64569828f0136076c563493d927a17ba529cb531e1108c6114806f046128a6553800890ab28a442a4a119b021852358ca1115a516267848f0b14a63c2c2b186b1149a162250dcd63042121561d2872510aa0a822b4c6ed1c9a25045908a1a869315a41a4495d92ba2b425e3c8ff0b9223da3f8c6ed0fe127be1d289ee978b00a43014bc393c229b2462c9df11892c0e56d8285041e1f2a566cd4d1279219656d820f1599215643288550ced073656a845d08ca072e0e68b03039515b62b68b229653392c59448c59dd614cc4624bbf873627c249ac55106d62b4c51b82d7082e026c5638213042a18cc317832a8a8f128c5df43f5826a0fd20cfcad504d6067c49a43f595be10cc3f683f4811b02342a3433d85b60cf2421c8311086145a5e0c2cf07752efe3f6847c959f00a40028acf03fd2c9e651813f194126f62108b90890b10dc0b0848508fd1206428898b157d11f656f8481164e11f24dcc9bd13ba26e25dccad301362cec2e98bb8977b182c4c8870497771e7c2c84b5996b21c625dcc3b111c20b6c15883c711e113b6276853507fa09d42b8436d95be04cc09a836d0735050e09881eb00e905060a0814290171e7c58d43e395ae0f8c4058682976f10b44774bb595ca0dac56248779c663a7472489f910ed17567848f0b0ac612dc25a85d497632a7c56f444181920334069816108812d2e4b78ad296772d2c56947119aee35e411ec23d1675065e0cb87109753105c4b140db95ca0dac5808719042a036a5d3cae5041e2b124b7c09b051e25ba43bc38b070e2ca443b89de9747358c6c08a711746100a5d2cd631a022b546c08a71105a178c171468d8bde1a345c9cd771af2100c120823d0c1d2d7e2998f0088f311fc5af84788baf31d46808b93005200142eb4ba3908600a20b4c1690cd50db60b1836c84f309e45944ba19c662e1a5bcc41716f12e7e7488e93079b0f341ea8aee96c738ac2fe8b6289df2b5402684ee9737366c54a42e187ae0b8248fc55105360e3c48f4b959a5e2c8a5c9cc7515a2340456a802905c620c42f14b9186e22de25c6c09107ae0eca5c5c5151a4d2e1e7248b28970b270c4b88334970717a40144b8180de01e44b34b7f9b2e00ee499834900752df6027804d119d08067488e93166e0f541e6820096f3025c1d8454b93aa152a4a3c1ad128d2dde0ba861a96a72d4c7854b758052356216ec2db05b92dce01486108c3b3a44749886105c1146e30e851a96e3388471942e193220b825b5ce3316d33a145b3ce49165239c21edc99107b52d9639284148d5b349469381ff055a1daa1b3cd0105da0bac5928ac10ada2c8c6ae8b0d1b362a544998e370d5a1acc54886bf0d8a14e473e8ad505ce1a2c4308b331c6607fc70f836715412d8e719868a96bb) (q (ReplayFast.packedGroup 6 0x9441b5836f06e228943a7842506c20e3c3a989c307ea2b44563860d12ba18c413885b50bc11d4e37984ca84a32b4c4e1875304a20b523a9ca25084a258c12846f3805e00cc092436184260d82128c91b04a1067e7528d0105da0bac6ad8d6f1b0a002c3598a9506fe3d0c78c8e7d08722b542fe8a25084a323408985e90052184430a8a0b0d8612141b783710e9e399c3dc85391c5638dc3458e331c3e388470b8af9033e2802242cf431e3239f421c85230762399c19c85391c5638dc3458e331c3e388470b8af91b1a226c10c86f2839b1d4c3b981cc833f067c6c6445586de0dc43a78adf09c210e405a886b00fe12120e8c55515ae2b44400860d01862c542e289d515c22b7c32381f315a605941af82d508f62eec382872b08aa212c1eb863d09521b8c0e88414910b1e7c292485d8136168c4788bb90ba6044452840bf818a0f1c05f47779132132a390cad5166e080442e471d9c2e2dfa16ac36b05a91a46445888f17c918be54f80c48c2f358c1a4451f8b9e1dda261c74f09950d7e16d886d146d0b5620b8962818b182c5a240bf906a270c5f840bb907205fc2bf409795c62b5405d835f018a2b6456b8ad309fe141426180bf10ae13f45708a9f087e10e405882d506d615544e1809b082e025c24083b6818b0d7c57180bb111a13f457089c310ae2b5456b8a9f15b2147c1b5862f018a0c3418787188a3f2b545fb8a25084a2b4c14781e316750b5644689c313c221b434982d4817f270c4468bf708a6114442b8bbd144a10942aa8ad315ae0a3c4d6886b153e0e3c4b18bb91161025e1b5845108a602fc44689ad04a62d0c2ca86170f3a025c1fb82a1078e198446a851f02ae2a8c5bc462f953e1e72062c19d0996031425584e1104a0f1a2c5ce99071114765328a430c990f565698633154d0d7e5688ad708910afe019862e818b06742658b0517d502ee57184ff15aa2f9c56c80bb15c22b5c54f83d5018a14745718b4d15ae02ec5708ad517ce2b641ea8a9f1386215c59187410f621e741fb82bf06be2b4a15fc36b07ee0afc2c681a9034202fc14d82150b1514765d18721111a143c3a0879d0eca0a745ee86910b9e0f842aa836b03a62b4c14480b9082e2ee2246c0b913e5031656d81a501890f5656b8ae301762b8456c8be709fe2b541ea872117ee143c5c28ae11746143c3908a9f0e821e743b2829d0b9e1a441f086d703a624a43e087d303ee1a121f0c3c715e60a821eacad515c62f9c56c80bb15ae2d3454f8ae11386215c59187410f621e741fb83d506be2b4a1eac2bf035206841c7858d0e310d7e3c2835f042a16521afc45308a21e1443588bc857f2a7c4e1885713360afc368803c857f11843dc84ab0e3908b65058e3682db3a6c1c440bb95b22f9c5718ad515ae221405d89c306d62a7c2a984f909e6215c2248b230f621e741fb8251025a0ac4569836b0172105c04d89630b460f54170839b125a243413983e107d902ee56c888515c62b544e18be717ee2894569809b084a2b5c3d883f7017606a40d084be8177399c57184fb0bfa38ac56c8be715aa270c5fb8a2515a6293c6c68d0105da0bac6898d1b191a044c2f489351aba22bc56b87b1017635c42ff8b9b08920d7c27f8a9f110a353450d8b5d141638dc7268acb00161acc1bf86c50a7239f474486e50aa61e7421288571646256463b874101363c64752822d016a02cc48f82a704260d842d08f4302da3b94373848d105a20c41be8af91c4238cc3458ef90e421d9414e85cf03a508b67338ae309f617f47158ad917ce2b544e18bf7144a2b4c5278d8d1a020bb41758d131a36323408985e9126a35744578ad70f6202ec6b885ff173611241af84ff110a0fdc6a68a1b16ba282c71b8e4d1596002c359837f0d8a14e473e8e890dca026c2a9842510ae2c8c0208c770e823c64752822d056220b4418839b06fa0494486812715f2174c1448e2103a638cc3b28b870e3e39c437a8ef91d0a27e41c5851d063a385c6b182be8a3b221456a8ad915c62d8456b89c317ce13ec5fb8a25084a2b4c224885716461ec41fb84ff045a04b436b809b0aa60104158839b024e0a2409285d303aa14741b88e7d1cce17f47158a4f1b1a340417682eb1a26346c64681130bd224d46ae88af017635c42ff8b9b06be353450d8b5d141638dc7268acb1d1220b463b883106fa2be47108e33170e1bd400586b306fe1b1429c86e51d4a27e41c58e711d0a1d040e987650e3e3be478c8bd91c2e358c15f451d8186258c34283cd05c1094627d888d09fe0f1c5fd8250897f0e3c48f807d842a01f2246c04112a23a744fc89850dde25047888f011df2123c5c689550a310f3613b892c845b2b8c27d8ad917ce2b544e1888d17ee28945698ad70f6213fc27984f9153e221404d8553084a215c59180410f3a0f1c5578bfb06e22ff425f839d04e609d41e683b315620b6c241848d11e2174c4cf823b040a14741164bfd96c2132c5ec8bea97f70f1c5698425111a258c556848105b60a845fcc5c911e12fde56d8a4f15a522165698ad917ce2b545718885177a02e44f08ad7111a2d8442b8b2316ae255c1b58b510ef21c642e981a90ca92fd6306880103e52d5e1f4877b075d221656d81a504d6097c06288111495094627d888509ca172412882a0933711843dc84ab09d220940bf48bd88a6) (ReplayFast.packedGroup 6 0x32343828ad30bd22c0c142809b14262bdc49a85d7019a110413b81611aae05ac335822701f235c42ff85b5118623040d68b9b13ae385c188854b1e860dfc117803b06261ecc4308247048901fe240891b054101560198adb012e2b7c21c887d15b100ce02a8ad5012e00cc56f843909c22ef41f48ab70995015604b8ad915be10e4442807f039a2b5404b803300aa01fc1588ad915be10e42708bbd02021184074410195c227845de843915aa13842be8ad30ba602e408084cb0352105c38c81250cd20b241cd4101861a0c3c06d407f95aa025c56f843909fe2b5c0198ad9110a015403f8ae081d32b4c20d8adf09c210e4276850109ea12cc05c81a9169a0b1c092827f066e0fb433482810e9e0254484407f938622344f0886d178e14fa02acadf08722b64442855300aa02fc07a8ad115be10e456c8553017e2ef44468adf0872138456c805509f213cc4f0888501ea01fc26580e90ba61de416d866917b61d3a074cad301722b7c27684e107ea10e456b812507be1034486854707ee09cc14081f30202155c40281bd011e21fa05fc1ed0a4501fe21c8b571779015627d888d15be10e456b888509fe02fa019c9c31a020bb46898d1b05d62b5404b8adf087213846a68d5b15ae3b9c0058e7d15b2155402a812d028a0ac4418882d13ae2e546ab80e90f3e177c442839708fa3d0c0b0836b06de0dc4107807f090e3a943a78e671b1a3c6426587b91402226401780331c56385c27185fd05ce10945998b37024a2b4c09f839b107a18c2074cad5012e2b7c6a68d0105da344c68d805510622e54096814513ae2b5c4168ad90aaa3b9c074836b039a074477b8ad3191a026c08985e90052286c6b1819e81d3015456c8ad5012e2b7c77380e903aa2b7c21c84e10aaa2b5c06180f515a20ac40a284ff111a2b4c04d8417146e02e42d1833917720e6c14481250ba6074c3ad830d061e036a0eacea51dee340417682eb1a9a356c6898d1b10622e546ab8d710bfe002c3598ad70872030c07a8c77158217a40148a1b152a0dfc568812d028a275c416855515aa17f4512842515a6323404d8a4f115e0ec46c6837d06722d747158a0b0d8a12120e8c36b144a1094569809b15be0dbc1b8874f06c20e3c27c84f309c210e427f845507ea049c09286f30512174c3ad81d2839b2b5c568864501ea103c4258bca81d32b7c21c84e115ae030c07a8ad1056205142aa84ff09f613cc27c888d01d22b7c270843917be2d5c5f78bd681d328942128ad301360fd44b18aad0b46120c16b847d08f214d40b2816110d62ee409282890502174c0ea87ed07a6172c0748111900a0a7a07acbf515ad015656c85551cfa270c68082ed1a26346c1758ad5012e2b7c21c84e11a9a356c56b8ee7001601543cf8a9d152e177c442839708fa3d0c0b1816106d60dbc1b8820f00fe121c4a88ea50e9e399c6c6811115b2155404b8adf08722b542708ad700aa0e5c1078d8d110a399c1b783710e9e0dac75285df02c625443cf847d090e05847a18e7d1a020bb46898d1b05d6002c6a68d5b0d663b9c2848ad3144a323408985e9126a355c6b885ff17360dfc0e6842509f22b7c21c84e115ae22141b783710e9e1e7c23e80f50aaa0e5c03f83f50de6132a0e6c5d71e32280450d871c82232b8478c87b9099628047158ad3005e00cc70b85fd144a026c21280250242323410d81131aee17a449a8d5705ce3c2c25a8a4d0736014456886bd158e18c202acad913862b5404b8ad704a207441b783710e9e0d7c04b8adf15aa094421c8ad903a20dbc1b8874f0f720dac512842509fe2b4c04d84e1099622642aa8e7d13862b5c02a87810f060c740e6891b10720ecc42582db158625c43b285cf05a622b4478405595b213fc04b8adf15aa094421c81d106de0dc43a787b915a6293c6c688af06d628946468425013617f427084cb113238ac7528f191dee2b842aa8e7d1386344c7738f430222353468082ed1a36044c2f489351aae399c56b8ad509c2047c15681470c1620ec39584030d0209dc4008165129e015463b8e1714a60d9a088c3c7062a044459d85d3005e23c414d807f05b6218c0b0822f07660a8418b847e86bf2b44563860d1002103c5ea895d0c6209c44258b24863b1f4c3e88334862f000c07241cd9e862b5456f84e108720dbc1b8874f099622643dc8ae10aaa13fc1e3831502222cec2e9802f11e20a6c03f886302c22c5c29582a108fe05f40e643159cce2b7c56a843906de0dc43a787b91c5617f468082ed05d613846a68d5b1a26346c64681130bd224d46ab8d710bfe002c3598a4f1b1a2e6c1bf86c50a72132c1b58ea51e323bdc773836d15aa2b7c270843909fe003c0b0821308f611fc07780f90cca14d428580890fea1444286831509760c4418b831d09de09cc577842f07920f4c1af436d871e280402186f31c2e04c4097893314a638dc7268acb1d121b9437386ed12823c44780898513f23a74599895106da09d404f435f895212e20e8cadf0872138427f875315be10e427081d108c216340d4871883a32b842aa8adf0872138456b84ff15a622340e8841705aa0d7c27680b912360f1c42e47538ea611842c681a90e311d4e2aa8ad715a6289404d8425076e0ec416d888d0902246c15085e1878e2fe2128cad915aa025c56f843909c22b5c27984f915a6))) (q (q (ReplayFast.packedGroup 6 0xa9457083e10eca026456b43e18e3e2b7204cc0990cc20a9456e8adf0a1e2a0c1fb879f0bf6215c5d1829d17ba02c433785ab07c226441db4a0d94722b6a503c42d00a20f624f5c2cf02e60e6a4f4c169163526a65718573166a134a4aacad1100e05a22afc1ed0abe148a200c40115b5213e4278954893b24542b9449995c21274597849891df169447748d396da234a2bbc285041a096a11dc39b04761fd21b1c57717320d8a336ca6f15aa2b8c3a789a88783200433683c10b6a181c39242a985ae0aa20d7cae3035e114c26449db95c6137c21c843c93af2b941b58ba68bcf179c56b49b3802e00441c78555076126a625584ca933f1e7c292499b884a105c4d940d195a6034420b836b15b20a1451b82d5013600dc06f8a41053d26565ca862d0ad925660d2870f15b525566898ad519fe18b45c1494f8c6a160a4a3c4f309f21fd233ec84d0cf9250616d886d076924f656981350822049a496c17311c124a64508b5c8cbb3a6c4ef40238046197241fc39b15a621ac41f490d851204aa41fc29b00ba04aa20fc169083d166e1cd859a8a9718d42a54797907e2b4a048cad3025e02421d4c507075107d63cc81f5054100863cb802090e315544384909911a24da2c6c4510b1923560be8228919f2b4430689c7078123062ae83bc91432b043538d1b172a286a223cae105ae111c4bf488b85ae2ab23b0cf110bda1d8243fcad50dfe0c9a43cc5b914de1c8a42ec70f0ae520f61fb870490772b8c0ce84f709b7136c266431d9c56282c18e482d91fe2832304cad10c12251c1e048059ac624f20e5cb071e1103ce0e58ad481e303c407981c68fe739f45b147ab95a63234457893e8ef32b8c21884fd09a11dc670b81d48ec31a9435183648eb727442a8852c8e831114571422395ba248c3a041ff83fe18b456a4221844608840904753813a0482053c0a7011208aa38ecad902de186a02bc1cf013e015a36ac3b7084a23aa34dc8fd14fa23c227fc4ff0d363c3a2e1c5c315bd1b3e537824686b32b640bd83588d7b24645de468b8a721b3a1fdc3fb06ea1232339c19d0ccb1c240f2454b8f0a0a6a235cae508d611145708ad708722b7c54f854a8bcf18142f346518ffe1b64328446d8e9205da235cae508d6141456b8ad905ca1554339830b060a1c641b8838f06da05d410984d10cca27341cb846d0956288a339cae50a0a23a42b981af16b10bee17d80ba8cd724645498979161d109e2a7842706ad190e44c89c309c519063b086528bff12ac26945c3953e152a2becad70da619440fb86848aeb18342f3446b88d62b922a5cadf14de288a288c9d50b721362254c9df16d23a62238c42509c511ae235851115b210e418580ad08e206bc1c7871888e310e438c8461071e11c4254451195ae156456f8a9f0db229bc511858f087e0b9456c450d92321a4a285cb81053d11ae56b855908d610fc21c8adf153e1b64537858e88d7141456b85590a161434269846b0aea06cc0d7838f0a2107460d881d10e5114462928ad88a1b2b7c1cc8a9f0db2287a285c2e515b10e0e342865102ee0e0a27fcae11df2142443c44ef834e15d225dcad10c1a102225cc781140d12ce29f83a5164112a6109815a890f118c24e436d83660db2220cad9051e1102242cad300c60a3c1bd44839e3217b2240c9db1e1111fe32d8659128911f601e87aa88f32b842a888b285f72ebc491814d007a0bea22ac19d1141110656c855302f608a2217c6d50c7d10362a987f288031ffc561867287eb270c01e89b687db355c4da8b5c868f13a41a343df8be218b45ca43d58aaa10021e9cad3025e27a21ccca7309a50dee569842116750db60d7829a86cf10e4269435f953e1b4430688010f410d6e56980b915a60a3c04d841711c10b7640086450ce5035e06b82dc86ab360454a433b8b8623c219bc933179d0c7671b82639cfa098a18bcad10c822f5210dcad113aa086a18ac4ff15c50b4e5688c7706a90b1e5d6833a857f393436542639c2e17f470f8e4d0d962d8a128c4ab09d2091e42b88ce848b10e43dc4227935626a41b1421b8c8605320eace2b0bfa09520e8cb890c91073617f8b428217042c15685928393262c584413f827e2b8a0dec3a50ee2141a0cfc0b715a5066670f8b6a82d72b5459b820102c301240e2413f85fe238a07cc37b06b5035642586a881230244012403395aa025c56f84e1087200cc21e8899033a03e456889d515b2065c06a8adf032e10e42708ad715a218344ea843d11320674400813f15be065c21c84e1087a0c343bd83d4827f138c56383ff15a6109431885b501360afc1c7888501862c6a06acadb0ace035440a8b2b00aa26dc5f08ad3084a031c2aa81c882033d0c34540f995aa00cc04b8adf09c210e421e81e101f2078c0ef8ad9032e04043bd83990df104065128425167503e60cc8ad281d31bb473889411d16265202ac9c7158e27aa01dc21504262802019c03b00aa2b540198adb034a270c04b8adf09c210e44468ad917ee2b4456384cb07d227aa01dc05515aa00cc56d81a51b1e270c68082ed1a26346c175800b012e2b7c21c84e11a9a356c3598ad71dce39f41b5836f16aa3a94733803b00aa0dbc56a803315b6069404b8adf15b2083c1b08af715a500ee77b8f190996118444c8ad9041e2fdc131839715a21834563840f1582) (ReplayFast.packedGroup 6 0x7d656e814d0891020e0418adf08722b8a041cae31a023234089856d14362b540418d130bd200a456b851503372b646b1820f1a9a36341f640f18ed22d72041cad505c62b4c21a8d01191a044c2b68a1b115e236463b89ad008a22644e585d7086a0b8c569805d191a044c2b680b50106051c0cd8d01191a044c2b68a1b15a622bc46c8c770ae22b5421a81a9135a130456b880103da03c420a8add02ca2a7c0fa419b9a9a355c56c820f0ac236344da8b5c81073234089856d086a0b8c5698ad7087211146808a1b115e236463b8571010610fc5698ad5135a2264151850f1002066c14e82228baf20b447f85b516411056569843515aa26b426081a90872340464681130ada286c45788d918ee10fc0788add15ae059439f42e3991a044c2b68d0115aa286c63a82e315a2328465186bb15ae10d415185710a1e10fc04185d70bd2344c35a880115c6111421c87250c02066c14e822283371c940cd800d109a07b418a8869082a2b643a287430e72083c4538786909b227c31a84cd0956213244fc1ed150621a420a8ad90e8a1d0c39c820f114e23aa426c84d0c99180621c8ad7086a15c421f8601023622e2300cad105460a7431e8ad10c0220041ff889f114a193221acb5908a22b8a1e0c435078115c62b88ada937724644dd4b598e2e2b625abcd1b17292d4e0a68a24969b2e6c2b88d8c936b087c6b18d77136919363268ade9437286c5ae8ad9041e363258fc2fd0cd1287e18a881e8eab0c5427e86ff0ea9081e50f8ade82c313841038160951306a4544472195aa2e7c139872094bb2b9438b83948aff2b7448c857e94b32b64528809b02f2247a36dca5914ba2bc2293ce2b0bfa2e8210bcae515b6085c1078ad8842f2b8c5708ae515b6149c1b78be115ca2b6c570821715a62c7c56c809b0db50ede5688add11461ea40194079913215ea037c06f00f20eda3b7cd251a4e1dbc3ba8af092532b7c1118928968b271c33ac60d0ce9192e559864a95772aec5714b1396262b8a55dc2f915752c4e28282f908a9294656c855510bd243e2938ae491bf2b7456b8ad114a227a243cc52315ba2494512447d872a2b920c7c80113961bfc36c85b9081221e40c786011102214c23e4883921e2b9232bc5010cad1c8e14e803d1105195e2a783568c9b19345c7865687d71b64391434995ce183c201425784ae2b8c21c8ae484af095c1f583489137212c561425784ae2b7230aca6f0db2237a12bc6150692226412b867b138626c41b98ad88c2b095c3f389cd15ae1e7c30a825706e62b6230ac19f13d10d2656e8b1311362b5425d8ad685570aac5a9401d91b235343088ac1003a286c56b86150692165c201800503fd12e625c8ad693f727ec5714b13816e2b4a0afc15f16252ce618a89a8966b29bc31f4b2f95aa1ffc20c4b2b95ae1ffc2f34b2581362b4a591c29d1172147a28acd271a4a35dc6bc85970f6e145240fc9a9103e15ca590cb9d11a12c6e36c88e882eb2b640ba8a66893705cc24d4b1795e62be22f2ce33170e17947204af38b2e2bca3b0cf010dde1d82195c55d0655128657084f30942126258ac8390afe262415045d195c213ec22285d0961f0a241988ad88a4f15442934b0983520c0402344939dee124c77c46cf8b621b3a1b3cae309be0d9a583cad50b721062579c40315b2000c573829e8e0f045401e870695732b8c31a85728ae3083c56c426f84de15c2086c1ed075d02a60548109021a2bba558c4ab062a1342553c4ab08c1220e441867c93df0e4c4f74267861e099a551c05902552a7618789ac8a87150c56c4a998f3e14b2315c4230c55150e2a1820f15c91de627087788a872b9433d81a50dfa2b1c56842df8a82150c16f4a9389ee140c5774a8f853610ec58b4a819386091a482c2db151d1016570843108091d1e571830714c50d1e235834715a917965c385e5120a38fa383c7070e8d29ce16c8421077929ae1d089da94a30b140a6482f8c8a2ad44f3882e91d32b543a4864e90132b8c18588e88c97275454c8a6b1012192a526cae309fa11142684a41957215ea4f4cadd15a219144e388010c1a27a431848d391a6235a0f3cad502c6079c0794a3995c20b6434e4a298426085431a484f9582213a46cc8d905c62b522bbc2d90aed288e4578ad2927716e440386748fc70f1c1ec46918ba61f8c090433f867e349417582ed1a0233fc59c8d2686bf1e041af43a987522b7217dc2fb15b90fee3488ade85ef0bdc1fd44b389662b72494cbe515bd0d261a488a192762282421c93b125115f62be8ad48bc304b42f043d587aa2b9233ec9fd0cf9190e183864285bb0b7456d451f8e1a147a22ac45515c50d1e17c8346904b2f6c572451d8a3a2b7a3c2c82515bd1d4e5ef8ae4818b031456e466b90862b92317c62f15b919865408a288bf72c3c56e436386c62b6a2c6c36f0b1917e61448752861319ac56e4061861201821efc30b0f0900761ef856c8033007400c81fe8aef15741d944c795c21d042fc41d982fa07643ab43e196f62b4a121cae10aba090a06dcb2315b90266571830f061a17ec106830707ca0fa41f5889915ca21f406d83bf087e131c2ca8ae10aee2b942aa852915be0f84152876501322b5a2bbc57715a517ee5718307061e0c341f283e907d6226456d8ae50e32036c2aa877b087e16542228adf0a52)) (q (ReplayFast.packedGroup 6 0xdbc56e8a8509860a8c56a873514ee07b45954a7794ee2b6a547caad15b12a365448ae309fa12442458a33145a10fc56e8ad3151a28ec4a187510b9e1cd43438ad6951b2b94569849114a22b6a544cae30922122c57282fd06022a145698a8f091628cc5728ae309fa0bf41808a85092212241c78add15a628b44fe85a115122a3439a4a8f90be2b6a546c76515d129e65188ae309f628b4536873514f22b5c3438adc95132b5c343885f15b52a1638b8ad894f312445728adb14ee29445694a77841e2b62261c4c315c529ae04e8ad315b20a141078228898713a426148b984462b5a399c8b90e65296e2dc89cb11a123de541886d11ed19ce27e867291d3143c0fa47b59b1a2b5467f862d05da2d5c273411382262e5449a8a3517a11eb63bf8d1b126a15c46808bd0858f0b1c56e46af93ea2dd43168d00858f215c54f82c7089115b6357856c89cf236450186b3122623a2023c4e715a900e6023803885671eb40ca81bb0f6a2bc402882b283571dfc0d54a3f9c9e2b2a51bce4f15991b2e72786ca94173934566404994160122510ca0b1c7124ce49980489437360c54a4a179b062d7219fc33f1ab5283e19f8d5c80170cfc00542eb85d6356a501c2eb1ab92366175800a8c072364301461191b218424fac8d91ab117c656085f08d4f2b043534113822617c233ec4ab062a134a0c7c18f15a11136537867c83a3005422641b5836a07422dec5bd15c50ebe1d78ae4887710ec57149e995b22b84053849a936b29ac57149ad93d22b5a4cacb1515b9261e1d08ae2929f2c4456d48a1929e2b8a30bc8a10c2d15d62ba8ad688f711ec56e46238c462b8a26dc4db15c508ce56c809b046509161228ae2872b0e54572462b95122b8a146c28d0c55260654d89808e0f045c383496f8aaa2b622f0c11f0bc1249e5728555042a0dc429444c1862a1302133c0cf04cd223e447851e8d8304b436048c98d7a2b72463c8c9118e193a100cd8d15821a9c17581fd132a080233ec6d90e4a215c54f8a2087d71bfc44083ea84d72244493867c84030804135492995aa1ffc58d48e1882e25ba2b6c6b30ad909ae54888e11735097e135825e91d32e6c548456d8ada2a42470cd5d12251dfe08986a68693165c00c877f069108060058d5d0d6507f65698c8d115e06aa0fdc20103f607f45cf47a795a602e420b8ad90aaa026c3bd8a3f11c116b65688ad7101a18343d385ad0c8d229e7158e3304f11bee52d8ad482071bec08145bd89d216f2452ca8313e9227e2168af114f223d2429c6ff0e1e1ee456a484f9506292431482a08cff2b5c56a87ff0da61a140fb867e86af140c1ab484d8d2e285a41bc74f151d14f656e82b100360a84170853c86b70dac1ad405395a60a7c1cd8053024920d62ac8032827f2b8c21c813e8b77226417f89b688f72a7c2dd41658b3e0594255847a8def19245c485be8c4713840ce8622849b27f437b824d106d19a6446851a890f121c33447739a4a349c00c87730d5520b6572836b0a5901a638786228097012c034812490432b5c3408647100616922b5cad3016e0e6c2b5449d893a2b8a3c6c017001e004c572859514b91e1e5618b2a8d1f2e1c59489d30d1d160e57181b90b051da6429867713162b7239bc3c707b22a0c2e487368ec32b8c0ce8a4c887710ec3dc4479940611e23a2cad10c8a25723a1cae1141e22ca39fcadf0da21cfa39ccad50232045453785b111d1098613b87ff04c11b0e5698417024d1b060a48a848c1f3a444c38e928bd326143b044db89ea136a252cad90aa612922c8cadd0b2200ca2e3c29106ad16462ac859084bf069412f45bd8e9e13322b8cd130c5a2d5a2b6c9131735139e2738aef09a203dc07940398caa00e42de8ad08983174c1a0840a875f1c5c1d7449f884a28f2226c4fd141e0b5c24f44158f3e2732120cadf15ba11245f188571242176c494421f909e1842037cad9012601bc11741eb802e0044572844d0721066e56f85ff1352208410340838d6a1c5a03ac86d150629b2024c6c10d86274c71b402995a6020c6808ad503da10545708c8d022615b450d85710bd207bc01482d30c8a2b646b1819b041e0a3c6bb8d7915ce167456b8d4d1b1a2aa43d7821f0482355c5ae8ab3156a35ac571860f033a223463a873915061304001805903d604c40248403147a01d4431874489832a0c0cd8d7715b235e4120821f15ae2b9c59f84c1053e1d0c00285c90b8e0f6441a842512de168c02e838e8e8b10943c645e9991a044c2b68a1b1a2617a23a1cad90692066a39cc4c110121ce400a8b588e732b8c2828ab88d6b108404d82d1136517a656b8d0115aa15b42f4819b0a2a00a2164c2c9151a038c1dd441595ae10546808ad517a615b450d819b0a2a00a42f48d13033a2b8a307cd0111b22e94593860e8c032b042f445618ac219c220ac415022632322efcae309d2293220acd0115aa15b450d84151a2617a40148ad70a2a066a2b0c5590bbd133e17e830116b1105620a8ad88983003c00b8b58886b0dac51b441595c613f41078d8d16ba15b46a68d57136a2b5c147817b042608542a98a1b15aa07bc01480831a02066c1158d7914ee1edc21a88990742105416944358af22b5220ac3c715c6272c26884ab09c2234456f85b5110d0fb63228aa885c72b8c27484ce8107020c570844515c5) (ReplayFast.packedGroup 6 0x61e4e8890e830b2b8c37c857a82cf2b4c0988aa282a317c45ca8935146a18020a7cd4d142e358c5b9409d85122cea03bcb95117e044a031cb73117e1842013cae109f6126200bc70917821c241e483cf03d100260048ad6802b2b5c004c22315b22b9400a836f002a1cd415189ff004e2bec0048ad3029e2b8c5728a31146628b44fe843f0e2e054400b87a5050a2b745e1806306e2059c471891512162b543808ad0802f28b4519814f15a61cd4151801515ca1c5c2a9809d13fa2b6c0aa85cf03120e3a00ac735054610fc1d78ae50aa61cd41518ae3002a005c10786e8802f2b6c4fe8a2d14622b9439a8027029e02745ee8017002a2a12004cadd15c610fc004830105fa01dc1d78ad882ab2b6438b844080ef28b4518802700ee2f0c39a88b880ef053c0aa8735030a274403b41558b9e2b94571800906020e3c1b88a2d1462009c17e889911d610945698ae5146628b44fe843f02aa2b6c0c381670e2e2b620c4c7650b41061e57184fd035d059e08a87650c71055657282f114b105465718ae513fe27f44088971030e2b6c39a82f102a2055440c875105120f141c740099132009c004814f146228b40b3889900c5059e48c89e1149623ac0c381510e69018e5728027029e02745718a3113fe28b403189d1029a059c03189d115c61d4c56c4167950a209456c406395ca215c4e18027029e2b8c5188a2d087e018c39a82a30d9e2b5403b818d02ce06240a7800915ca018c39a82a313861b3c56a8ad3013a2b8c56b844915a22b645278213042a2b6c238891e8313243c1c881eb06e206840c48193031e2b8c0d084e1086e1244268418f8bb6187c3c282928313002421f84ab03e213420b3ca9f15ad01de4e187b115ad018e1118ad6804f2b640c48ae50aa6053c571843f12ca256c03b818915a6053c04e8ae5146628b421f8063031e0a24142844f15b61bfc3ac862902ce2b742e9814f12da2594569842115c6190c01385cf10aa186439a418f95a610845728553029e0274571843f09160884572814f013a122c21f8ad30aa62b8c27d89ff13fa07b4107821514522b5c56d88a1103e134c1cc86d90ffe25c42df818f00be0e3c3cd899f0ab21164103418f884202742fc8a3d004e00c40c783210f3508864878391045208bc1b8805f044200c4450407795aa298c514852b0f3e17ea031c2d90842154c57184fb00c62024220828f081a084c51480a702460e3c013807714e5082e403858483132b940a7809d15a6129435a8ae309f628cc516843f09b21cd40c4818504162b7455589d1094a2b8c2d7821301062cac45081a915a916be21f8be30e75082e56d8285122a082c55c44d988422b9425282a3010629642208adb0e1a18e2252c55105b226f20dec9790ece06f2245c213094900265718009061e10fc1868a5d15b1064e1e38aeb03250cee56a8a6f09b1064e1e3833b0fed0026572836b087e28c4572814f0c7a064c3a389a9091612442478a6b15b6061c516809d0b5e278430c852d0f3e2b5c0c28189145e2ecc4ad888d0a36139400486d7156a20822d7ca890761064e2d7819309162b540a7863d030a0624572843f06d618922d7cadb0b5e2b620c9cad515ca0dac572843f0732134c0a7863d030a06241528551105a189456b879f08de2b6c36c8651032518f65718ae5029e02745188a2d087e1cd431e84fb0916123c5e18a6d084a0dac1d8463d935218f2328c559040d18f631e8adb15ae2b5436c87350ffe1ce231ec5af15b118962968ad70f3e1b644b545dd85ae29722e6c63d100e17722d7cae5087e083c1ca449d8ca22b52217c62511010db65018912829f053c56942bd901a2c1a0a7c14f0e6a088c56b419395c62d4424e414f95ca064c56d814f176610fc44b82bd041e2b6215ec2a315ca15445718adb0a4627341c889d115ba1e7c0db84d10992284c255846f150217ec39d85af127221d45684193832610fc15e8add15ca2b8c48783710aa214ac0f5814f146628b42378ad709a21a1c387836d0c721cd20c9c43f057a2b8c48789d10cde2b942a8852b0f3e1cec2fd819315ba215c33589fd13fe25c44ec887913260dc40f5888d029e2ecc2178ad50e9e134425587c90b9a1e1456b442f95ba215c537842f05f519be15e814f146628b421f84c903762b7438786390e6a1a1c56b45c78846171a31ccae50aa20a8c2e783910b4316843a841bb95c62b940f5890f09920dc41b64191832206ec33744d98b6224a2244c8571386235a15ecad7057a1a1c56e400991ea23ec31c800910061ff444f85a50dd50af656c809b15ca2b5c1098215146228b439a82a3071e0af44fe809b146228bc51689e117ba108442d897312322b7215ecaab1509053e57184fb09fa12442458ae5146228cc5168bb3087e29dc53c84890a562b743cf8857124a19ac0f58371111a270c39d8abf0bc220e40f88887029e1cd41118ad683e310fc572848915ba249457184fb0cda28245378097057a0b0c189831105461cd41118ad6829f173c15184d9029e16c43ab8ad503e220dc49c4a7995c613ec5168a7915b62a3456b89fd17ba088a546cae309f62b945188a2d15b20854592821315ae2a1439a82229513105c5694a85854629b4212891e94f32b941078ad88cd327843344a77951a2a2453c8425091e122c57289e115a62e445478ae5087e))))) (q (q (q (ReplayFast.packedGroup 6 0x82a14bcb751789056614b8af0822f056408b43cf8aa210cc2964189944206221a8c9d506a10e8e57184450bed0e3638b868885eb2b8c21c8888841b27444db836b15c9055e0ac815706a104de57289270b2a1492097cae50aa21114296411782ae0e8a071c3a1160903760ac8b0a803b32340898d4d1aae35ac56b8ad3003a28445938b92813b2b84253843302e6154c177409795a6023c0978556806b0374071833080630c6c04b84c8805b045c08c85cc803f10e42228b6515bd001656b81b903522b540d98cff05da15c468982f50c0208345728adf08722b6c0168ad915ba12ec1f980051386069c0dc8ad315b606a456a87ff006200b432285b9157a04dc4864005869638840dc81a915aa069c17a8adb15ba12ec01a82a315b200c40168d4d079e0014212809d1579001663b81b9035206cc0d382f5005a00c456c803515ca3d0c2aa8adf1dce2b5467f82ed0ae2344c300820d1b1a280c4898b9b1442002c359837f0092399c29c8adb15ba12ec1518f19191a2b4c0028ea5115e2b6404d8d630c5a363456d8d130546006c00f8ae714a60ba451f85fd15061af41c68b871cfa10947388e891d0a027437286f514921b9c4fc861d1d3223121c6cea515b61ffc2fe8b53170e1e04366838d0d3e1a1477b82890251001600283ce87e70e2423e828903da1a7a1e7cad50576270c56d80d10ffe22345a987810d9a1a7c37d868510462c3c3b185a505661cda002cad515ba0aec56d84bb13860a8c56c87ff084a027404883630d3e014c4cc8ac3000a212c42780db13ba279c41c898d0f220e1628986fa826f287409b8b4485eb00d45728adf03722b6c0d48031005a0a8c0d38ab3156a2e2456e838507e62b7421c8adb15aa2b642aa8b2515ae1ffc30583cf05120e2424f8a2516a6274417a43f395b2223421c8adb164a2b5c06883cf05122c3c24f8736879f2b744e18adb15aa1ffc068878b129e2b640f688911242212c2aa847d139a036c1cb89b717760a1c1e6c78f07971bec1f989950a250f263c787910d510e1656d8b8915aa1ea456b420d8c5a2dd4106428d94f61d62106c62d1b1a358c105cd6b029d00d601a8ad883ab3a2436e8e9d0dce27e42f44121923a19a201ac1a919fe0bb456a81b30ae2280c3168d13024218045ba8b0d00161acc0dc8d8d17360dfc7a18adf15c2142477c8ae508723b9c01a8ad71a9a2f140a780491cce075429c84df09a63c6422183151c562b4c11685fd179a2b444578e2b19fe31dc56a862d1ac62b6c0688d8d191a0d2c71088a71ce23a2c372828d165a35dc6bc87b70cd21fcc5a18ea483ab2b7c01381b303522b543168adf15c206e46c68cff1a26048430082ed0ae22dd46a68bc5029e280c5868b9b1c2e387c5108e6700161acc1bf8049041a0d2c2f98a3f0d1e39c474586e51e86142477c8ee703aa3c6414641d9923214fa090c1b915b619140d48ad5100e2b7c5708ae5087200c401682a30aa22b740ec81ed04162b4c1448ad9164a2b5c090860d084a105c1c289d105ea05321c2ca2515b90bd654c84b883b32b744e38ae50aa206e456d864503522b544038439006a0a8c0d389cd05262b5c3cf86b70c1a09c40ec884b158507663c582f5070a2b4c44085b30b92250c33e81d8877324845a0438995a6105c59d428d8d2e0a3474f838906bb0de42f44247884a105c51241a18c2639f4742400f95c6004c00781a10875079e144822e80a72b4c05a8052820f2b5427081e6820710944f0895f0b45013e568835d020e040c027824687332b8c28289a886a3200433a434b95a22b4c4578c77191a363456a862d19fe358c2f74343966a2b7a198c3b316aa0ee2190c649138a0f32178c4e105e10c165698417177d0bc60d488cc81a32b543ff887e80df2b641078ad301a20a1420b806e85b3003c38b815a857338842f94293924a148a146c84d15b90186235806115a909763088b73027a1e4a112c55b0519069e0d3895915a9082e1058ada84433c2452f8f0a841b0afc09d86ca83e305442b88d0083d318b45e88b72835f026c53941939a261eb20c4cbcd147e04ee4e98e3282732b4c20d8960806f2b4c04d803682472b4c02f8330812700f4423829c809709dc3ff825c80572b942aa89d6804f00ac0138ae105b213ec572820f0b060622015c02715c20b6427d8305061608340c4402795c210c427d8a3915ca009c1858a290d11009e013842115a5009e57082d90862009c01580c109f6012c5698adb15c20b6427d8431004e00ac0608ae51472157402d809b06860d2c1a8809315ca2b842188633105a0dac2434093911a024c46489b2812721ac56885ff1352024a025cad30096016c1a1409394b62b52015cae1086213ec51c802b061618d45728215072100ae5698ae10aba13ec2e38ae109f60b64218854d0056024c1e584dd09a5024e57084fb0862134c0c9809315a6108457082d90aba0ef42bb802b09f610c42a68027147222cc22e84dd0276048c56984211022049c012822500be0f52091c12313862b72091c9d10ac900ae56984210d6204e40498281024600ac570843109f628e40d7838f15c906be56e881115c20b64218802709f628e426984e108be2b5438d886b0f522b5a0c9cae1060e157421884fb05b2009c269845d1059063e2ac80da831b141c15c418995c22b94222869d0d11) (q (ReplayFast.packedGroup 6 0x2b642428e2b1b1a34041768c8d02260db45cd8ae515a62ddc273816f1d4a2b8c56a819d1e8639f421c84e1020e3c6423784d11cce385c27b85030bfa24cc31082bf179a3a2436f8181016a0f8c3448185026d060656c848515a60a3c57285551d4a3d0c73e8167166e3a744fc838b070e277c74c8e851ce2149c70f80290302076a0c2c53503090606212887882eb17f42938e7d057e282c09d8e8913f21b7c1ae416f95a62b5457280cb15c60dac05c841715b215541f0828f013603541ad85a30f4e05bc129883b04560ff411d40d58ab60d5a065c0cb09762b72065cad31b1a032c06a8adf1dca05d42fe86a711b234040a88a030d662b845728ad515c606742ef8e17098a38ac3628ad1139609643228445111a06042bd85511e323d0c27e8ef903be3a9456c836d0f46111c0bd828f173600a438b80e1063a00bc46d82ad0ce5077e04c8ad882eb2b845728ae3088a0b9456c40d595c62b540ce80cb0ef22b82065cae5019612ec56e40cb95a2191440080cb15ba271c467860d02d20f02065cd0102a22b8c56a819d15a23d0c06a86450d4e20046c6843909c22b641b684e70aaa2c945cd8add138e233c30681690aae2ad455981751e3222343b082f509a2162470b851f1dee02640ef81e111d224cc75282291dce032a2abcae30c8a10e455489bf018514b62ba802d158505d64ed82fd06022b64221871702ea2b4a23dcb270b262e4a237c19708850f065688add0c1a272c56f846f08f606b439242e79cfa0b9c752809915b1035657180d508d62b7206acad115ca2b8c4008ad5033a03541228adf07822b94122846e81ab2b44572864515522b642aa87830f0207b4400803d143214a43cf8add0c1a2f2c10d80d488df2b7c5688add089218342ab821a82bb2744224415b853616540ae815a827739f409d445788de115c296459f95f2262c579413b8dea04ec744445d9cfa1b7c7448e67031104ee505813b146d0da61b4860f08b9164e65186bb1941075602482510a7207522c2cd631c5639f41058b731c3e17947198a371d121bd22c1c0d90cb62d4a2bbc2c503e915c658b87708ad328942b2c425093e017448f44b7878e2bb415044699dee39f473886f51d0a27e44c283870fe2277c7848f0b1d32295c25b895088bf328c6508b270d76187222ec7670ed90946715822d04a1116e4a086d4860b2b4c05c83048867116c23443e3832e0e3a13cce211c6609e21d1c5fd165909ee6bc86c11aed098e08f812d0b2509462fe8bcc8387040457241bb953e1ffc36c8b2b0f3209ea0c2c029020e1c8470f887682873b942e1802904c504065688ad9090a040456a87ff15b206ec10781ed0dfe1d2c37b410195ba0404570871f15a22b642e9854d16961094512892308b9038e571804501c50406571819d1c5606ec6468c7715a21a9c0fe807714062b646a68913169a083c6c6856d15a60a3c10982150ba60e8c0bd857b0ec2061470b83e3111a10cc2fe89c30d7a24cc0e182bf02860402071c59501c5050e42b8a9f15c60674526825902861384368820682032b8c56a819d037600a47158ae11df20e8c52682591c2e387c71981008287215c571819d0746293412c825111ae23745a9410195c62b542708ee51d4a39f42fe888d15a63c6456885d31386215c3e48b7d11ae24040a186ab0201066670b819888b327244c0444d9406244c5a640e98a72062436e86e701d104f65b9813d127d10de30287a087c713f40ce81e483772b740dd8ae10e3e088c22e427b8e6a11320e0c9c30afd06ee57181c115ba270c42b84fd088a09ec56a8a6f111a061c51288dd0376235a13dc1c11386215c0ce888d04b2061c51288dd0746235a12cc4ab149909460a589c304a108c61e3867683832b8c222866a836b2a7c42b87d5138624643e4869304f5055e1188664819f19140678ae300ce1d2c2a8844506d602fc394857b061a0c3c38c8ad882a71ecc36985a6819f019c06781ed15b205ec5338ad2819f019c56e8ae30c8a18343a58801019e06d42bd8a4d113212ac0a98adf0b86215c0048a9f0c962b543268be911a6081c52286d1133a2ad41f141538c8a12ac4008ae3138e055c30684e104b22b542ec8a5b1276237421b89b6819f2b8c39483a280cf191403340cb80520c72033c06715b1024e0a6809280cf2b940a9836b15c61d2c40085d315a6117c06580cf0b2a030c39e806682a7159456e888d15c627543068ae10e9620042e98ad316960a3c21289b7124624840a9845d15bd054e446820d0aaa174c21c84591532030c2df864702a607045a9456595ba27542aa888d15c6055c3068ae10e9620042b284390ad207b45e583970526245a2b4cad3051e174c21c84590e7a16fa2b2c317105e200456f864b179207d42abcadf13fe1cfa22cc25710fa1164106454d91c22b4a29fcbc5029d117e569841708bd136677b8ae10b260d3c2b444cf8d1e39c208bc1170541124668d8076890f065c37c82f488e329a42cf43c195662ad44e586450781117e569828f1089082e6b1820a88bb173c5f94459884a2112221c43913b626d417e830106e21c62220cae5088a220a11ec2c501ea27ba11bcad9046e08f43dd443b919625721c9c393109612ca21bc92f161510ce31084cf1c2d10361a489f51ad50d265508349029d0fce3888af88313387c0c4420b96ea) (ReplayFast.packedGroup 6 0x33fc0898ad518ee0b4c206408f95a6026c121830480f32b4c20b89f080c30184571406783562e52022ce17008901865698ae5002a039456e8a9f00f2215c0478a9d088a019c2ca8ae1087210fc05880cf054a06744f080eb0a0a01844468ac9036903ae4368a9f08160c54564845507f606d2067c44515c2226418389e107b223fc1d281c0811f00540758079019e023c0ce886d085622344f0839911d503ae04780790af22b82047c0e5002a0c1c04780cf10da2784541840a81c303b4093408f81ca0c3456c8079153a2b8427e817b0aa60384047407995ca2b545378add10ae1b6454f8079087e10e42c7407995ba0054075824d00f103ae0aa8ad515ba2b64072801515c2055c37f8a4101d501e656a86d90ffe1ce45618a6f00f103ae56a8a6f0ffe1b640bb8ae109fa0fbc16d8a9f098e215c00a810d0f3215f41c1810101d608c20abca9f15c213f4263855302f629bc42b88990ef60c3c18683c3092e055c1ba862f05b203ac219844a82af0efc570415595ba2b5407281550e4e170a0aacae10e82005456e8ad508d6278453786d90ffe2b6457084fd0dfe0b1c1f7864f03860b6c45d88a911e504060bb87990afa0a82030c061068e114c17b40cf819e040209bc67b07a5013e13b804e821325c420040e993c222343f140e5802a1af456e40cb8da21a02047cad9051e154c0bd819d09fa055438b808f012a055c0ad894c817b1af456e408d95a2271c3a2405d9df22b7c2848ee71e86387c2938add0c2603a4733401595c6032c00a844515c9005602e8ae115ba00540658ae315ca114422980bd15b2083c37e8ad50872170a02ec0cb15c62b9421c8adf00ba1b64568880115c22b7454f871f138e18340168ac3086e0d7c14e40719586237a02ec01515c62b542a18ae515b2155410781b1019610e4228845315a6034c538809b04da1df4072805d05361fe4493807102120232072cad110022b7c57089cb111a175c09b408d8a82023404240cb802a2b8c57281670aa2032c56c828310fa05ec4bf820f075a08a2065cadd019603942e1416781962b8456e80e50b85050e4768bab11e1032e5698ae315aa223400a8ae515b221f41078a4f13a21054065413795ba0f04467405d80ba2c22072cad901c9041e26b84f709a1040e26f84ab01a9039600a8ae5041e2b8c12b887d06e62b742aa8397111a032c0d8828304ca09a44e6853510b22b4c04d893d1526089426e84d081972b444d686450fce2862033c0670385025e43188f9064501e62f3846d0375016600586b31a9a0cfa00bce171c5617f419b401595ba2b9402c855115c613f456c8ad30b8e032c04d828f002a05ec22287ff026e14841ac8b77042a040c2b2812f110a289449189210e921bdc0838ae302f61484569809b051e0d6410a846b16ee1594512892112461d24081855109fa1ffc29a8079054606cc05a805d16a61cc404b81e50d9a005c37d407995a6026c1478359042a2ddc2b2855102f608ac57187ff02aa247c16b844703a210441dd84a301ca08e40b385cb0cf61d343a586cd00f1041e2e1844713d2038441f40d59386242202ccadd002a2b842e18ae515c6016456c8ad316ee110a03bc68512621694413405995c200540a18ad901961214646877f15a6026c1478ae515c200543ff8ae308722b7444689c3026e0354089807719fe07f40ce84e118ee1bfc57a80670c1a191455485b906a21bdc55a8ab3097a08fc02c84d1140e078c54b849f09722d4a06ace7d15c62b6473380cb090a17f47158d8d1c2e32343bf88d91a9a0bac35984c50d8a14e44898b9b0c422f3474486df1aae2b744e1888d15c200547a181071dce3c6402c8ea50dce11a429380d51c3d050e2e18adc826f2b4c04d828f15ca15540f680c3072a21e45bb838f1156127a06acd631ad62a846bb8d7904f62b9c2cb87b712a2136202ccae508722b4c04d828f0aaa0dac02c882d082e152421e853501aa135c108410794de1f2436781ba80f31c1c2f540459c3e149a00acae515c6011400a84fd088a2b8c56a819d09910166572877b1601005656e8ae301962b540228ad915a62b940ce810715be096477284851a023234089807901360a3c6c689c310ae12243e4890111f2100c53f86ab0c3a3c642bd8d4d1aae04dc77c801500b219345bb87a31456289c10a8565081504de2fe8d0105da280c7158e1711b23d0c73382e6820f2b540ce877882070dc44e8856881c71204110805081b32acc22c4059819e070a022cadd01962b642428d8d1a020bb4646811306da2e6c569809b051e2b942aa8b7709ce358c0b78ea51dee2b845718ad503de3d0c73e810715be3b942c38a9f1e32036402280e3071e353405982150a46355c73381670e3a08bc21f8d6b166e07541058aa1111a215c02c82d31af2167428e8ab51566019c3d78a0681b33c64570810715be161c77280cb15b212147158d8d1a020bb4646811306da2e6c569809b051e2b942aa84e702de3a9477b8ad503de3d0c70b89330c420c740a1820b0c360b4c287888f03ba127c5a9405981962b642428ae10e3e161c7158d8d1a020bb4646811306da2e6c2738d6315a63bdc2fe86c5174622344e18d01022635346ab8d6b1c56026c1478ea5019622bc6c680d9066a127c081892300b21c44550822d02ea388457c861118ee0b1459141078196))) (q (ReplayFast.packedGroup 6 0x55412281a915b2020c569415582a22b5c03781ed15ba0c5c56f8a9f11bd05460378adb15b2083c57240199a02323463a8d13044a006434641478a020552091cc7502a2355c6b58ad106aa286c23d861080df01bc5724019991a2b4c00c822a823f17f45e6410781ca35aa069c20b10dd030e2ae830b0c6a05e43a1406f95ae041c03780d315c610e456889cd03461e7c56e8925018603d2069cad715be041c5688ae301a62b84091406f820e01bc56b811f028d08a61318ae2812710e456889cb10022b7430683170f5218c448c816915aa1f0c04984b309c206542ac85c4823f2b8c21c8b8915a220044e68add0f3e1ea456a811f15c610e43dc800f15b206a4344411f911a068c4928187132e030c570811f0e6d068e56e8317139a1e7c56886b7113626b20aec57715b9051e56f810715c62b4456b80d315c2048e5688add062e23a208fcad1023e051c419410795c6048c21c8ad115b2041c56a8ad715b62b743d48ac7036e06e4344412395ae2b440838ad515b22b8c56f8283034e2b1c3d48adc820f2b8c56d8ad715a206944e581070872138456c8ac709a215541b98add072e0eda083cae315a62b6c5688ad715be2b6458180cd019216541b9844881a7243c0ae40b195f214542f7408f81622b6a03cc53f0c5a1454680808e80df2b4403780790c8a276456c8555158a2b5c037807904822b72049cadd0f020e4c561407980f22c0456c407995ae01bc56889bf15c6243c5708adf111e23a2037cad100de034c03c809281a722344f0849512322b7203cc96f176901be0378e2b0bfa363c70b86a701a633fc0a88a03036613143628ad515ae2b4473e8ae31a9a2b747338d57122608a43d482bb0a722e6c773881515a6188400b88190376344c3168601178a053c70f804502760de403c809315b600ac56c40799d4a22344fc8f1900f2041c118818713ce1252069cadb15c60694049843909c21ddc56881a315b1024e56b8ad115be0a3c0498ad315b62b645818815019a03244ec85550dd22b8a058c0d305161f2a049cadf15ae2b441478ad910ca2b4a037cadd15ae01bc1568add15ae01bc18b8ad1024609e404980b115b10ab625d8ad4816315545da409382462b7456b806f062e2b4413c874715c22b7456f885715ae2a7c091806f062e2b444008ad913aa18341ca83ff0c8a10fc28785b5155202c43c1809315a20c5c4908b408127182404982a084f319145548b410f0609e2091c7bd15ba2b5c037824115ba2b7c56b806f062e2b440918ad884832b4418b8ae313aa191456f82ad15c223a2091c36b15c60efc57088e880df2b6c56c8add15ae01bc56a8ad3050a2b443d4881502460a3c56f8ae308720f14344406f95ae01bc56d8ad10f7a2b7c163406f95b62b645688add13aa2b5c57187bd034a2b1c03782ad15c209045718ad908a6114457b8ad280df2b6c2aa836b00dd068e2aa8ac506e20dbc50c81a3158d041e73e8106855b061c19a4241954e0902147c2bd15a90a0e30a8ad483e307c4772427f8f3e14a213cc11d1242273a083ce7102763a1408341e388721492083cef715c23b9c56f89f915fa1bc40f1810684df3a142fe8b6684db27e403c426985d606ca132c907077905960b286fa84c71d3c3dc425d82fa20da12cc51308e22bc207fc823103603fa112cd1315aa34043008224849b145c1b4832883c73a447498861035626440f183648477218411d422596e622d411242319cfa344c7388e8504622794121c3691a4d08fe13c8e7084772ccc0ff423986e22452118cc8d15a631d4568865d13ca1a543b8845f100908ae59388048453215c5378510844b31d45688b731062184412e81470bc5084671583a283fb070c37885871df107c628489ec83df1a9c0f841e5941e244a083c6dd13ca1b9c77586f11dfa3c4c083419d80c22b8c0ce8ad883bf14d413740ed85b62c7a047c0ed1541017671586210bfa0afc5708adf0a123b9c77c805d011d076e48c84b2838307940a840e98bea03a20cecadb041e205a074c1850381023e1168e1f08ba38cc3738b870dda04ec0ef40799dce0672030cae5002a2b740308adf15b207bc571801513c22b740308adf087224645128ad9011e01e423587ff10da0dac2a68099018622142e984c1018a03a427781da83df2b5403c86bc811f005456e86bd00c22b7c5718ae109fa10c40478ad882732b4c05c813883cb22fc5ab41e383020d3c40941e1830203e2083c1ab020d07060c0836482273a141318b6680cf044c45f8066833b3bac0e0410783c20d9203ccae308722b4c05c819d090e13b43118107012a0ddc10a80790a0609fc3fa41df835627e40ef836483c317b40c041df935e06020e0cee715be070443d85ed03020d9429d86f10386142477b41dd9dd607020b8ce2b0bfa1b12047c171011d076e56a857d16de19fa0eace990701074629986ee8387261437741c1930a3c0a0dece8b1d3d06ee74486de836b3a2474f41b391b21aca005c00b0d6506ae7a186a0830b3d0c35241819e861a8a023c04715c505ee4b3845a803f10fc00f41778ffe0faa0bac00d0ff1046e08d873282df25d40de415382a62b5a0b3c2f115c5056e1e78ae4822b045419d402d805a2b420abc6f715b505562ad85c6824f2334571410189162b62076c0e50c0503ae32d870681cb05444fa40cf991a) (q (ReplayFast.packedGroup 6 0x161c7728a631dee271c05e86450c1a20040b48631069a39f473380190aaa2b4456b852915c6007c17c85230872114c22889c70c8a18c4274841315a6051c43889830c662fb407d83f90a82151404580cd035222f40398084819b2b4c26d84cd02822cc200ccea515a6323400c81e3179a06ec37386ed03560d940c0820315fa27e440e81b51d26218428b861d1d0a06b43c9827b0199035e5718ad50e9e007c17c8ad10c1a16f41228bb10b210336593822a81932b5400e801f15762b8c05e8ad715b21554291843915be2a7c56882c50c1a20044e3821b0b2102f600e8ad115ae18344e38ad515c6007c56d80bd124a1ef456f8a9f0b222aea05ecad5003a2b8c56d8ad9041e21f4229823f15a501c64f2823b04b100760648ad1138e2b642aa8ad715c6031c00e837106de249413484390b2a2b7c1518a9f0e3e01c200ecad701922b443068801138e19140b4863115b2155457180c7019a10fc21c8adf153e02f45688ad701922b8c306880115b2033421c8adf1a26358c6808c75138e19140b48d4d191a089400e86a705d607bc4898ad30246031c2c38ee5088a3bdc31880d71d4a05c473340bd8a5207b458580bd148d09a65718ad50e9e2b44306801f0986132418085910e2e0e5a0b8c6a705d607bc489826906fe05c46808ad51a2639f412881c90dce1bb40d583650302080c57e89f9103a06d474988610a2e187474281ad0f2609ec593856f0479035e5718439088a114c2288555003e0bfc16a84350e06037c07d80d707f20b7a066cad115ae183440089c70c8a05a43188555018e221405f80f50d0606542918b190a4a202c4cb89a50e6d03265688ad70c1a271c56c855515aa2b8c00f8adb034a083c064843906e60e5c2c884c881932b4456c8ae315b62b540d2820f15ae18344e3801f15be2a7c569880f019203342ca8373099216420f8c1f11dcd002e00581c18382283a108c211141d0a5e402823c829f053c437428f86a612a20a7c297029d096e4f18660822f031c31481170c4d086656d82190192096a03ac9e100e909e615c84ce81a7034c5b3426d9d0a2be411e4263847a3a1212cce7d13ca19747488e9316661a544c58af300f1090656e83a7074a158211fc6b515ed08f6715823e84132a7c29b839683c3080c10481e0818f031c569423994720e3a115c22b16cd08c61b782a882a31dac0a888488457185c4028e2105d1070635381c103dd08460c9877f09210616789818484173c4c24142099e220612101cf110905078e7108a2083573c640d541bb857e06ea0e4c539037503960728b0c80f30d141084045808a01e20bac25915a905964818164823b072456e40c381862b82031c063043d046e00981748233047408d411582320452022c0450d5d06ce1bf8170834715b40b8415d85f213ec252874f05c5055656e8a9f163903a677c8eed1dfa3c4c27f80e8827b23943a8413b95ba2a7c4908a74818f2b945708ad9018e2b6c142820f15c6085c0f583bf047212b2063cad715ba2b645708ae5003e031c0f6812d153e0c5c46f412d95c6085410983a1088a2b7c01d80050e2e0e3c15440c795a22b740468ae115ca2b8c2228ad90aa6007c1b983971186103a05ec01f15a2275421d40939a4a349c101820880df2b8c274874f024d019e6b18ad90e220a7c09e8af880bb1d7c3b1842e808b019c0f7401f95c60114049886d15b201bc572805d028a04b45688ad7018e07b454180d10dc2007c09d80bd0ef62b7407a8885156e0bd209dcadf058d024e5718ad100de2b5c063804515b201745728ae101a207b4222813b017a13843bd8add0996024c07a413b95a22b5c0228adf058d024e55b888480bb2b8c0228ad115ae0b1c56f80c700ba2b92041c5e1105101763228092808b1a9c56b80c7002a07bc50181b31cfa2b4440080830bfa38ac0378e1715ca0174489844d0d7e24cc31082bf15b2083c6c68d4d008a01bc56b80c700ba2b440f6815515b90116773804515be07b41b58add01ea1e7c0f18ae2808b3a94417864516322acc78c8add1cce12ec00b8d01005206ec70f80450dce04ec0ae4155953e03d202ecae50d4e2b5c063801503de280c0d98e7d15a2200404185fd1c5601bc70b805d02aa3a9441789cb0c8a2b641078b191b1a353455984c512263c643628b4d0c420afc0d18ad1018e2b5c44788e883473b9c56e8e670c1a12ec00b81691a0200a40dd8517008a1b9c40e815d846209b20aac15d15ae2b440aa80c682bb2b7c56c8ae315ae2b4456e860d00de2b9459f836b018e20040f681e30f3e1a0c3238ad3175207243fd405d95ca1a9c56b80c7002a07bc50181b301062b440378e1715ba01745718ad7018e01bc5728ad906d62b44570855115ba183440081ed088a2214341864715a62ea40e487fa80bb3a9425d8029111e17f471589130d7e2d3478c86c502ba01720aac88f02b9031e0378adb15ca083c56c40ab818e02ac01989a882a321844f24019991a08946898d0115aa31d456880190b2602c2041c08315ba2b5c56a84bb15ca01bc56d820f15b1020e572808315ba2b5c0a88ad1100218344ea806f03da0554571824509c210e40d48ad914521c5c2698645081224643188169101600cc057852482ab020c56e8ad702a20c5c56888010c1a275403781ed15be19140b48a9f0479020e0378ae515c6) (ReplayFast.packedGroup 6 0x1ec2a9820f15c6111429583bf009607ac5928371122a132427984f915a628541078285046618ec054893c80f701ec56e85c315c101ee56c804b01de01ec56e8ae10e3e2b8c57280b70a1e2b645698a4f022a1e1c14e407b95ca2b8c56c80f915be2b6402580ef00f503e656a8a4f15a503be5728ae3041e0efc21c80e706e22454500817914a22b4a03dc0f900962b8c5728adf0872137c5708a83016e2b64107885904ae155443e836f06e22c9448a84d11402057c569828514a2235403d80ef0ba6113c3ed87d913b103be56f818b021e15ac15a80ee8317101c27581de82a70c9415a882a816f02dc57141479ac62b646898ad519fe048c5e88348827b054c56e41139cfa399c13781b481d3168c28540e785fa08c2060c1db15b902de56e8ad901ce2b9456c820f01822b7c42b8a9f1386170c36c8ae10686154c3a082930bf620e413e8881042e051c2db82a1016e2b4a073cad504be067a060cae508722b64107819f15a6203c0dc81b70d1102ee57080c1086210144f5849880372b8443089510a2e1db400d85c9065a1d540be840480972b8c4468ae515b2039c5728ad9041e02ec56e89c3009603e421c837313622b4c3e687d90fd21f945278ad501a22b74572820f08720dcc4e1855510fa0e5c1b783710e56245449b80e91051039e56e8adf10ae2a7c10780bb13862b4c5278ad501a2170c53780e715c1035e473813c81772b945718add02262b7c42b8a9f15b2083c4e1888d01ae0bcc56a85c314de2b840c380ba82272b8c56c820f0aaa2b141b78371122a242c1428ad28217399c56e881d036a044c28b40e995622922044cef91cfa385c28b89e516be03a434c86950ee2095423c85d10112042a05dc0bb016e2b4a0acc15915a9041e0f78d13127e041a058cd13031602c20cbcc8d0326344c3d58107820e22d45ad418b843e288a025c04b15aa2b645728ae3149e2b4a0adcae50aa2056c22b8477038d039e0c380ba81ab29bc56e8a9f1386215c17d40b7949e02da025cad901f203543ae80e714de1b6456e8a9f10ae012c103863f03ae067c0c587db0fd60cb20c5cae515c6083c57083bf06e207ac48a880f15a5012e5718add153e2b942aa820f14de1b64562837106de22340cf89150912012c0c58ab30fce2ad43eb418b833e203c569417195c22b8c061858081ab2b6406a818b01aa2b64572820f15c6039c21c817083172b941078ae301ce2b7454f85c30f3a061c5704171882a0dcc3ce40d581aa039a0acc5b70c81035653780d515b9054e4e181d8829f22341e38737132623420a3ca6f0db20bcc20c8653034e012a0a0ca9f1386215c28640b781a202dc142820f101e09840d3832681cf2b8c56f8add15b2067c07c81410f9e1f6c3f58b2515ca10e4107855510fa0dcc42c8879072e0dc41b7842515a624544e08691050a293c42f8133026a2b540be814701cd050656c814115bd051e18a844e82832b9421c887d06e20dbc0cf8915101e2b4a09fc5fd16cd048e0c98d1315aa33fc3168bd116b503e60ce8ae481af02dc56940c9971606840de40bd9c560d2443780c880ab2b9406b8adf15c610e402a80bd15a9035e5688ad7058e0052066c43913f501560668ad9002a2b745688ae3034a223402a40cd803e04fc56f8ad7002a0b1c5684015802a2b9203cc81d036a21845998e8503fe01e200ccd131a02006456a40c98bfa2d9a038cd4d00e22b5a047c23d01173a140de89f9071627940e88b5f03c1021673e8621179a072437386ed035603e40c0820315fa27e440e81b510c22ccc74281ff029e2d9a03ccb670ade2dc201dc09f166d00b60c081dd040500664f2865d1d223a4c430869513221e4c03c401595c62b5c00c801515a62b6c0d8828b043200b400f8b77136900b60168ad7018e170c56e402d805a155456c402d95ae006400a8adb15b22b8c0d885670076083c571801f15aa13a40d88ad1032e10e456e89c70c1a0e5c01682fd17c100ee5718ad70032005456d8ad90362159c00f803b05fa021201dcad9007502165f08b7715a500ee56b8019002a2b4456d820f15c606c400f8ad509d22b744e3860d15be2a7c016845108a6023c569402d89aa0dcc2c8401995ae2b4400c880d15c6031c00f8ad901162b6c322802d0116006456d80c8805b2b7c21c8add138e18344678955005a02140f682130076001438b838f0002149444285ad1016062c18c408595ba1bfc2aa8ad716020dcc1cb808504e2199c56181ad052a092c1508ab3156a1f4c36986290b4e29ec124815881932b5c568880d15ba04ec4e3860d0a59022e00c8ae301162b7c21c80bd95a22b744e38ad70c1a2b641078555072e0dcc1388667101a2b8c569809b050a08bc0a9852306e20dbc48a8ac7083e233a045cad715ba2a7c00c86d915a2203430685a7138e2b64107855515c62b4c04d8285045e054c0458439158a0dcc1b8836f0a5e2454563816881172b5c56e85c3018d02164e682931015007656e84d10526164200ccadd15ae2b444e3801d00320dc41b7892501ad006656b80bd15aa2b8c00e8ad9003207b410a80850872165456f82a3153e237a042c215003e2b8c17c84c30d6a2b4a00ccc7503de1a9c6a682eb019236342b689131736344c680860115aa2b5c6b187e101e2012456c855515a2031c571801f003a0be4291843915be)))) (q (q (ReplayFast.packedGroup 6 0x22dc5a3406780562b6c00182891296174c1c486bd15b9000e1448ae10242026c08080031556017c1c7403f938600ac56d8ad50ffe22344118b97016610944cd82470cb2196c3e8824f0df61a1439688ee8007000c56f806709c23b9c56e812115c211140158adb051200fc00280b500dd00fe0158adb00c2358c646819315c235343f08e671a2601646c681e5173606cc71582890136040473e8445071e0ebc059852501ce0b5c20b8423082214d470b801709423a940e4803f0dce2a840da819d13f1019e733802b15b6018468980591b1a32340c981e5173606cc0908e7d028e09440e48cff17a22b543168d63024603440018adf1dce2b74715828915c2026c08085fd088a35345b98067001a001405a8a011c2e034c05e83791d0a06d40b689f90b161a547528b330ee21c541f9406795c21424144802b15b6018404d81010bfa39f42228ef91b1a344c646819303ca2e6c1c783af0166039c16b84171c2e0274752895103b1000e0018ee51df2048473e8add1cce07c401b84e115c211140158adb0512019c05a81a900dd019e0158adb00c2358c646819315c2154c6a687e11a2601646c681e5173606cc7158289013604042fe8e7d088a3be41c783af072202cc292854901ce0b5c20b8423082214d42338e17002e12841778ea503921fb43fa803f043a09cc5508067053101be0b380b709a200bc27984f9108a04ac12381330fda1d6a033c1fb03b100de0158adb00c2344c02c8d8d191a064c0f28b9b03662e5c56a80d1165e0a0c0a3834b0b6e094411e851703922074742858b07161bb40d583650302080c5af89e503aa3a9434a81cd0ee1000e0158adb00c23be40908e7d031e2b7454f88571386223404d8ae1088a154c1448067001a004405a800313a217ec3ce824700822cec01b889d005e0a7c336806f056205fa001c02b15b6018477c81211cfa063c570844500ce06a41518add153e03644e18e67111a026c2a9810d0316109420b824702522d4c49087c10da20b143cc8c770005062e05a8add153e215c1448b3b12c600bc45884f1177102ce144809b0202154c1c7891f042a02cc0c5412980562b6c5cb82dd18ee2a7c06c89c3111a109420b82471336160c49087bf0da21e64001406780562b6c0308ef91cfa063c56e8a9f10ae03644e18e6705122b8404d8101111a154c1c783af021a000444582d7076a22c40018c77111e15da001c4171d4a00ac56d824700c2358c64681931a9a1f8454f8d1300b236340f28b9b036639f477c8ae105121eac078825103921b9c0fe87c1025220744fc8afd0de206ac1b281810406082c7848f0b0ee6236c42480a7095e000c4f2806704c507f620b8ea5048e109454f8e7d1df2208c2c1899b0da21efc32386851256169474984e5103a27e457e86f103560d940c082031e123c2c433822111b629842578003067a08dc214887282533a4c49582cd03e604a44a8418f95b603647338add1a2601646c68c8d032607945cd81b31c562234411881b172e2b540688b2f0506051c1a58a6f0b6e09445b8823d093a145c0e4810b1d0a1cbc39683790b16063a0f0c09b097d063e57e86f103560d940c082030442038c5db41218242063c0138ade831f2b8409084fb088a2b84210809b00be28e41c7885b15ba246454f85fa824300ac56d81210d7a2b72090c09b13c22b84222855300562b6c144836b013202e41c48417083a094c05b889d0d861c541fe8add02662464442812115ba24640628823103603640f0412195be02ec09084f30982151c4ab818e83d32adc17a41219232031435e8ad501a204843bd8ac483c3215c48c888d13c20c2455f842d075225d40b78a7d14ca0adc36d851a83bf34040158adb00c236340ef413f9ac638ac3f080f110de04fa0efcd4d016107660c481d8835b00ac0f681ad0e2d0766437881d16ce27e474281de834f20744fc8ef903b22bf478481a6836b2b8477c8509036900b628481e103863a140d589e5005a0d920f0cd0115aa35340d241a783fa069a0ebcae306e20dbc037874f03ad077e4f281b883b7278456d8645168222544dd41d99df22b8440e89f915fa1bc40d583650302080c1058f0b10ce2124258828e83af0d841d041d195c6114c2cc415d82ba2b8a0e2c1dd034d06de0ee81b6837b2ad412d41b987162d7c0dbc1d1034d06d63768afd034f06ac0d341b195ca10e406681a90e3106b602f8156834f080c0c083648343068456d41a597a20114437813e823f084473e8e6701ca2e6c4998621023e072437386ed03560d940c0820315fa27e40ce881d0486210a0cfc753104a0e840cf41a18c6e191457a83b8833f2b94222882509850676437811283172b4c04d8289125a250a02fc05f016a2c3a070c5170eda2d3a04ac07d012a03820b9cae1094e126a0afc25d065903e62e9884115a5012e07c8a8713c900ae5718ad915ca00ac5278ad280572b540af8ad900962b7401585c282bf2b64572820f00962b8c570844508f90486081812082b3130432a40cd819a2b8a07cc9e50cba3a447498b330d2a262c2b840ef95aa223437d88c70ec61d7c5a440a195c205cc05082ef014a0712069ce7d103a06d44308b331d0a07fc06940b7813624f2054c6d915ba29bc4e1885702b212ca03dcad519fe07a2025cae515b22b8c0258ad5149e2b4a025cad915ca) (q (ReplayFast.packedGroup 6 0x6041018afd13f220740c48e1706660d04171406795ba270c01580671122212c4d88137053e0b2c1d983d101b5019e0848ada80b3163438b838f07aa01643cd404b8aaa10e456e8919001e0e3c38c858d05a215641de897d01b500fe0158adb15ba1af4033802b15b6012c56f800906d60a24001837b15ba246421c8885018a174c068803e80b301f43cf883c806f10e401b8307083602e409c84ed03d226a41e9848d0a4a13d41f880950a621fb411487f504e60aac02c829e80cf012c56f84390512002401b8307083602e409c84ed03d226a417a83d3091a13d41f880950e9e0aac14f85250a621fb43fa827300b308d4567404b95ba24644e18009000600ac56d80611046206c5cb850f04d6036418482c70446050442b8a9f0f6225c4391803d0afe0ea41fb81150b5625f44bb816f074a29ec5218a6516fa0ac437086d70cc618fc3ab802102962a040bb82f906ce003c0198325056a0abc082829e807f22344f083c711ed00de28084268013000c0158d8d15b601846898c8d032607945cd80591ac60a244578e2b036617f44468a8300ce39f42aa809b00123bdc01b8adf1dce2b74733803f1d4a01c46a687e1009615546a6802b15b61f4c3e08b8915ba270c21c888d00c232346b18823172e0a24689821f18ee183403784e100ee27441b8836f041a1d3c24f82f5005e1c5c1cb88d503ce00743418271114a244203bcadd0c1a15546a68ab3138610e4541888d110a148c3418213042a1694545811d00ee2b7430688850d0603d44478b8913862a0c2dc893b09721c4c06e8195029a053c4c38143114603b40d840779a022f445b98d251a4e1ae43ba82b28097285c116825103761b9c0254071911a000c5418067001200dc56f803f1dce3bdc2aa802b15b6018456e806518ee04a47528e67013639f42fe8d1300b23634646819303ca2e6c0d98e2b1ac60a244578d4d0fc201c4078822d04a206ec373821f009501c67528e6715ba39f42fe8d1300b23634646819303ca2e6c0d98e2b1ac62b6c56a8cff01a2051c0d0822d04a231dc1a581bb16e208f4373810b1d0a27e40388afd10921bc40c2836504160602037cd1300f501964468adb111e19141dc89488097012c57e89f9103a03247488e931666167c11e404b8de206ac1b281810416080c4248f091e16029c52a84b514ae2544579826d13c900fe56e8439013615540158adb00c20a2405c843505aa105c1b583890e2a152405b80df00ca2ee444e83dd07b500de0048ef700ce39f40158adb00c2000c541888d0bfa344c02c8d8d191a064c0f28b9b036638ac6b188af0a1e161c01f8b8915ba399c11189c310ae2a7c38f803716460a7463b89a70f56065c68080f1045a09440dd8d4d01622dc411e81131d0a01bc20b804a80df3a944fc8071037100fe0158adb01b2000c2c380610a1e002477b80670136155473e8a83111a17f468980591b1a32340c981e5173606cc7158d63115e00fc56e8e670446270c5d18857153e1c7c591829d133631dc2e789a70f56065c078822d04a206ec0258ea513b20ec416d869b03be03fc047404b8aaa0a2405c82d506d622c45dc403f8006161c0048ef700ce39f456e8e67006d0026033809b111a000c0158adb0512111456e89c300122b7c01f8b89009601bc00280b502ce048c017849f041901be6a6802b15b61f4c3e08ab31712002456f85091dce2b744e18e670512018404d81011cfa22342fe8d1300b23634646819303ca2e6c0d98e2b1ac60e3c05983910a4a152420b8423082204b429a80931d4a385c00b862103761b9c037802b15b602cc1238417084a0a2404d8101071e221441189a702422d4c0f986c900ed01be6808bd116e6034a025c02b15b601846b18c8d0326019c001800915be00fc6a687e10f822e242848ee71cce2b74144809b0202111473e888d0bfa344c02c8d8d03ca2e6c0d98e2b15aa33fc06881470c5a269c5e8822d04a22dcc0dd8121001a0014500806f1c2e3a942c280bd0dce012a090c28900562b6c04d8101071e02cc4428425082e2d4c39b860b097100fe0018067001204840028adf007e138456e89c3013622340158adb051201bc09589d109c6127c0178126825702d456f8289024504a6646802b15b601846898bd10f5634040d08c7682471384222812f0a92134417a853509e600bc0874121807e000c033800915be14247738add1386399c144802b15b6018404d81011cfa22342fe8d1300b23634646819303ca2e6c0d98e2b1ac622bc0598425082e266c6a68ea50c8a1f443df87e118ee1eac10f80f1045a09440dd86e70242039c0694121871e026c2aa829b0e2e249c03e81e70f3e0fdc34181f30f6e1cda069ce671ac61f84078825115ba39f47158e17033a04fc025c9f91d0a070c02581c4807f000c033800915be14247738e6715ba39f40158adb00c217f468980591b1a32340c981e5173606cc7158d63115e03440a3822d04a206ec01f800515aa33fc7338add1cfa38ac6468d8d00de3a940d086e718ee0d2c5b8823d02163a144fc8071036d00fe0158adb15aa0aec541888d016600fc21284170cbe160a037c4450aaa026421a848f0ae5002656e89c3051200ac56d809b02021554541888d172e143c00482231746215c54f871f053a0a8c2d585a90b9e0e3c059817b084a22c41ec87370e4a) (ReplayFast.packedGroup 6 0x3a943228c770402344c646893f0326196c2fe84451df2399c4e18d8d15be3b9454f80230f022b0c6b181e5029a00040aa819717361e743c480f11a9a35e4024806315f2078c5e681bb0dce00fc11e827902ba385a01fc0c91d0a27e457e86f103560d940c0820302a2082a011c02b15b601844578003001239f456e801b15c2111401186b5094a1d3c0b8402380562b6c03080030d3e34040ab8277141a2b7c06c8ee500122b844578e7d15ba006c1b1867b006e3a943228c77040232342228ef91386344c6c68e2b004627441b8836f0f6228941fb89e701c6047c70b831f0985008e0158adb00c2344c00183630c8a31dc00588af191a084434f8d0101ca36345cd81b31c56055c13b8a0d15ba2b7c54f88571dca00245708e7d003619ec01b8ea5127e064c44685fd088a3be473389c30aaa20944878753005235340118999007e353471582771dca2b7c01583630cf617f477c8ae11cce026c6c682d7076a22c402782fd1c2e012c042404f95c20b5c6a68e2b04ee3b9456f802b15b60d8c33d85fd1df201846c689a90e360b2418a81830b92236c0428e17009a13a419280a10b3500fe1d78043007e22c40cf8e17010a219c3b583c7009d00fe77285fd042203945cd8e2b045a002c0d98e7d04a206ec3738adf1df22b8474889690776207427282cf13f223e447f8afd0d5a1bc4402823d16e23a1404581a710ce0222011ca9f01b222344e1809b0aaa091c3d885fb144a0ec44b1891f07ee263c16d8023007d013e482806a8097219c3b583c7155e01aa01fc05105c2172434d4037888a155421a89a301320b6c2ee89a903520562012c009004e00ac56d8061115e000c73e8add0036138444689c30136155421a82d500ce026416d891b123a1784036853d01f1006e57084451386155456d8ad501a21ffc0ab81ed0f021e0c1ca801b17122acc55a818710f208244d389dd053a212c1e686a880373a946c68d1319fe0bb456a862d16ae07945cd8adb0ffe055c3c08d630f6a034444685fd1df22b84733836300ca0aec2c189710696033c4f389991096078c0248bcd0376006c56a82bb0ffe034444689c3165e2a7c06a86d90b6e2654077401b95be009c284801b011d00260158adb004a00fc56f843910a6002456e803f15be00ac56d80250e1e1bfc01b84e1087224644a586bd0ba602e40348067099600cc29283e50ef611cc092852301e604cc09a854f01ee1fb201bc02b15b62b8403886bc804b00ac56d80610006002401f8adf004a016c0de84e108722b7448c89c300b22e24559800f006e2264449889109a62b0c4a7815700661ff402786e3007a0a94302854b0b2202bc442403780562b6c0308003001200fc56f802500b62b7401b83df1232270c2718425009501660158adb00c2000c004803f15be009402d81bd15ba0d8c32c865b00b2224401e8ac3054e1b8c0ab8a0d100601bc00483df007e2b7c21c8add1232017a027cadd12322ce44d48759009e00ca02ccadd006e00ac56d806100060d8c01289c3123200fc56f800900b6138c00483df007e2b7c21c8add123200ac56d895301b615644258b3d00b1012e04d804a80df141c0b7828c80bf036c2ac8058806f00ac56d80610006002401f8adf004a016c21c80b9060e106c03389a913e6017c27a83f10a4a1fb4140803680b721b444689e1150623d447e88fb15b62b7435e894b0b9206f421c8067110a04f43708303065a07e40fb805b15b62a942af842d1006055a02dc67900b62acc0c6889e80b721b444689e1150623d447e8adb15ba1af44a585c9037a10e40388ab7021a22140ab8a0d027a200c21685070b4a2a942e04025807e2b7c0138024809f15640b780da804b2b842a98009007e2b7c270843915ba2464001802b15b6018444689e10d7a02e420e84ed0136091c04c836b123a04344428157018a1ffc0c186690ba60ac41c48091004a0a04098839b01760b3c2798265006500fe56e8919138600240158adb0446215c06d895712a6013c56e891910ae036c4a98957013615544be89c30f620fdc111802b15b6143c01f806f08fe00f4151842100b608343c6807d15fe0ef2027cae1009e1114387870b0eca00f400084e314ba026405c865509822172027c55515ba246442b80db12fa00245708445009e0f7c0d784fb0471013e2228add1232215c06d895312ae026c2aa897d13861ec41fb862f058e000c0158adb111a1af412384e5013202e41b588c1078e01f405f82d7059e0ac433681570736013a03bcd8d15f2358c10f407186c20bd4187877b088101be03a803e80cf0fa40f4405f8522195a02dc91907e900fe28787228013000c0158adb15aa034437f87ff02ae07b43c08783007a155456e89c3123202a456f8439176a138c4a980db109625c414e836315662b744e18ad50b5616c4060813d0ab21e7c54b83ab02c9000e45782890006002401f86b50aaa026c210805f06f61c5c059805b1286079c77b808701d20dc41c7859501020a9c2aa81e701d20dac4e88b3705120dec73e806f001e00ac56d855503ce03a41b589d105120dec2e98add13862e5c56a80d10ffe03ac03387d308c20e5c395810280df3a947338add0056363456d80611a2632340c981e517361dfc2738d6315be3b942e1858708922b546808c7717a2065c07880490d161b9c37681ab06ca))) (q (q (ReplayFast.packedGroup 6 0x2e6c71587ab001239f42aa8add0036008c01282010d8a009c6a68045045a399c12881bb02ae09dc541888d1dce064c33d8439158a14942a48535006e000400889710dc60f9c3ac85d30b9200e44d589991d4a1b9c0208213005636344578c8d15b6018468982111a0203945cd87ab1dce064c04d8509123e04b4211841101260df406940419dee00fc04286ed1c2e06ac15782fd06ca2c7c164818105b6080c2728afd11f227e43568040809322340158adb06c619ec030809b0aaa091c1d8896305b6246c2f0806d0ba600e2020c297019100fe78485d508ca058201cc09b0aaa00ac56d824712c61e5c158807e806f14d427084390136155438b874f00860bd426881cf013e00bc07b8797021e108c20882810fd9009e541888d15b60d8c32d843913862b5406887ff05761a7c52481ed0f022b0c5da814d10d2212c4e68397177620e44ca878f01de020a012c02b15b6000c1b1801b17462b72011cadd003600ac56d806115be143c0048003004a2e2401140258056000c56e801b15b62b7c5d1836280472b7c111803d153e215c4e1809b0aaa2a0c38f829d054616ac2e781d300461e7445889d102f5008e25b8725078e0a842108863012e1da428c896306720cbc1b885950335006e56e80090aaa39f400188af00562b6c0308ae1088a006c01b84e1004607b4086839503d6273443c885906e21d3c29a842506c20bd4268838f128e1bca011c02b15b601846898ae1004600245c480371a9a0cfc28488af000639f456e801b004e38ac55a8ab31df236340ab878b04ee20046808c7703de244c0d1856d173600e4773802506d6075c7528c8d1c2e047a012cadd00562b6c03088af0006002473e801b004600dc5c4878b02ae09dc6898ae11a9a0cfc0f78913004e36340d18b9b00723b9c71585fd088a399c2aa8ac5110a00a40968251045a385c0dd819d06f206d44fc8ea50172089c012403989c200242fe8ae11cce270c04d855500562b6c54f803913a20dc41b782470f6217ec3a783f700820d8417a81e110d600bc37980430122015a01ccae10a1213840138e2b088a3be42aa8e7d0a4a2b1402484770a6a00a444582d701ce094411684170846027470b81bb1d4a012a01bc00900562b6c03088af000639f456e801b004e38ac2fe8ae1088a3be473389c31a26363456f8ee5153e00e40f68395030e358c75284490f621e746468c770f12064c108893f032e35346bc81e506aa03c40d1806304a208b457c81bb047a00da01cc00900562b6c03088af000639f456e801b0046009c0ab802b15b60184689880118ee002c0e0800317121e2c68087fd1dca2b7c55a8ab30012223457084451df2270c4578d8d1c5600e44e8837106de0dac106874f1d4a038c64680e517360dfc08f8e170062130a01cce2b00562b6c0308d13100231dc0e081ef00062e243c58d0104ee2b7c54f88571dca00242fe8ae1088a3be473389c30136155473e88af1b1a149448788250ea63534014891303462e6c128822d037600e405c80b510d63a9448f82d70dce108c20883b5191a22c407d803f047a06944028e1701261e4c026840700e603f201cc00300562b6c5c4878b00122b8448780290ea62094222880104ee2b7c54f88571dca17f477c8e671386026c2aa8e7d009e2234222809b0aaa10d404c841713420cac16d82d7135219b40d484c10071013e75286e7009e0b5c1da88b1007e2d9c4378e17009a13a417e8b1f00d60284164832507360442027cadf153e215c7728e67075e067c1518e1710de2d9c01f860b0f3a0644065814c806f1b9c01f402795c212940618a62804700ac56d8061115e000c0048e7d15ba006c44685fd15c2399c04d85551a2636341b1867b0c8a196c6468c77032624fc10080371d4a008c0138e2b0d8a013c3c08ac31ac607942c1814d1096065c5cd842501b603c40208251045a06ec02880090bfa00ac6c68adb00c232340c98d13009e07945cd8023004e38ac457800306c6191463b893f1cfa2b7400d8d63032e03c411682010d8a399c12881bb01361554570867b006e22343c08583084a196c0a68ac31096036c02089e7000207b42848ea5088a3be44e180d902aa0fdc3c4811b1a9a35e43a7806306c22be414d823d0116218402982b102e60c5407040519dce1b9c0da89f9103a0324748823d13162bcc6a68076809f00242fe802b15b6018400183630c8a31dc1008023004e38ac3628ae10a1222bc73e8add0036138433d80371d4a344c646893f0422064c77c8e671b1a055c34f82771a0203945cd804f0056000c0ab827715b6018434f88af001239f456e801b004613841b1867b15c2270c04d8555153e01444e8837106de091c3d885fb0e9e01041fb836103c2010c1ce405195ba00ac6c688af15b601846468d130422000c1b1864518ee1a7c68080e51736055c13b80090bfa080401180271c561b145708e7d003619ec01b8ea5127e399c6a6804504a208b40dd80271c562b8428484e1088a3be473e812f08ee14d4024888b05ae039c211809d1c2e012a027cee7009e27441b8836f0e9e0d841c780431a9a021470b83a102a600cc315404f842203945cd80271c562b84284893f1df235340428e1701ce067a025c16b03b1012641283af0e9e010c0ad402380122b840158adb00c222bc0018e7d15ba006c1b1867b006e) (ReplayFast.packedGroup 6 0x2b4457182f900122b7c17a8ad906ce06a421c8b3910a6074456e80151712271c48c800b071e00360a48ae315be10e4568805515b6200456e860d110a164407a87d3022d002e56e801512322b444e3860d003e2b8c27483a5048219c40df8834801300541638ad080072b4456a880d00aa2b6c5c48add0c1a1b1a000cad915c62b4c0158adb0aaa000c386870b000207b43c187df0fba00f4004802b15b6000c38580010f0600f43868ac30fba1f7c0f68adf15ba270c0a6871f13622b84222839480132ed456e89c3029a26c2000c02b15b6000c37f8ad50e1e00041228001001200ac56d80030dfe2b541ef870b0e1a2b7c56e89c3029a088c3d8876507ee002c434894480171084570847902f20782000c02b15b6000c37f8ad50e161c34387800901361554000843909c22b740a6824705ea134404c80330ab202b401a831b01b60b041618313062202d4021802f0de6024451e8133026a0e6c02b829102c609d40798047014602942988204800f0fb456d400180562b6c0018adf15ba000438f8765044500060158adb00122b7403080030e161c340a6824715be2a7c42b89c301b23b9471586ff1a021c3c2aa88af1a2636345708ef9088a088c0fa87b101b620e43b28c7707ee00040e0800b00222ad43e38007001a3a9464680e517360dfc007401180562b6c03080030e161c3456f8add03ea31dc1008c8d04461d94000814d13861ec41fb8857153e20e406d8ae1088a3be4004824701b23b944468e2b0dfe34043878555115e344c6c680071d4a2d4c4d889e70f8a0034007c11f1c2e00c451d400d9e161dac1eb8b8d00420b6c2e58a050231001e4468555086a0b5404c8a5d04ce0b6c50f85e105c1000e0048555000600ac56d8add1386008c21c800d17122acc55a80130d6a001c21c83df001e0e32003cad501a21ffc3c581ad0f021e0c5da839706e600f41fa8011109621444a785ab0b620a843058705050e263402e800702e9004e0158adb00c2344c00680090046353419f8ab515662e2421c801b1cce2b744e185551cfa000c4578d8d1c5617f44468a83002607b405f8bb5072e14ac1b988791ac60dc41b78ea513ba32340c9891303461f845cd801909c21d3c17a84d1002e2a0c4d3894f0c5229244258839132a20a4289830102bd005e680801d00662f44306878908ea118c18d80f118ee35e47738f09002e087c03c81c906f2034a00ccadb1732270c56a80d1134e253c524884b079226541c2401380562b6c030801b150617f47158d13001a00240118d4d067e2ad45598b890872399c56e89c30136155473e80031b1a055c3c5827715aa07bc48981a31736004c4e88227132e248c54c82930a4a1524752802904a2072400c8025150622342d485cf13ee0f640bd88ad116100960a687ef0a1e1b8c2e48ee7065a0934373803f103a27e40e181ab06ca06041018afd03ba3bdc4f280e70331006610a821315aa21ac01b40138046000c0158adb001a2e243c58ad509c2055c400827708722b744e1800901361554123801300562b6c0048add048e008c001800d17121e2c56a84e102ae09dc21c809b0426085400c836f071e1d3c02182f509a2027c3798033006a0e6a00cc02b15b6002456e824715aa018400d8a83111a008c21c809b0aaa000c44283b112c6246c16d806d0bc2174c01c80ab10d5004e5da83970a562b141b8836f0e9e007417a84d107ee0c7c019803508e60b040e382c300860c4c188401195aa036c1e48287079500360158adb0036000c1b1865b00462b74004855500c2223400686b50026002400686b500562b6c030801b00060d8c011843915ba15541ef8717052610e452e87170cf6270c51280d702fa1b8c41b8971124e046c425801080272b543ff82bb0d3e06b43c08ac3176a05345a9884b1372279c47380db073e144c4c4805c80230fdc5dd400d804610e456e8555001a07b41cb800900220dc40128ee7004600ac56d801b00060d8c2aa800d03da2ed475285fd1b1a018464681931a2607945cd8e2b0c8a31dc3d58e7d15ba08043628027115e358c08380f1045a399c12881bb0dce196c3c0814d1586212c06d888d150621a42f08247000219ec4e1809b0d5220e43c4856300da35346bc85d3043e049457c80d3026208f4584861d05c220dc04584930661004656e802b15b6000c1b1865b001a1e040a681ed00362a0c004855504fe0122006c02b15b6018400180091cfa155456e801b0046344c1b1864518ee1eac01285fd040238ac3628027111a3b9c64682110872399c4578d8d02ae1a7c50688031a0203945cd800d0f3e2a5c3ca882d1a9a35e4752804504a208b40dd86e70022274451289b913ce072c3b78805047a032474289f9038606ac1b28181040607746b180188023008c21c8885001b008c21c8011001a004c10a8688802317f40158d8d115e2b6c0308c8d1a26084400183630c8a31dc34f8d0101ca2e6c71587ab001239f42aa8add0036008c01282010d8a009c6a68045045a399c12881bb02ae200c13b8a0d09c2223477381930cf610e44e1809b002227441b7836b048e1d3c7528a2513720bd426886e713ce00cc2c881cb006a0c6c16083f71c2e0b0c190819d010a0c4c4fc8ef7062200b4021803a802317f40158d8d115e2b6c0308c8d1a26084400183630c8a31dc34f8d0101ca)) (q (ReplayFast.packedGroup 3 0x2b44063801515ba271c001807512322784571801f0b76276c02a81db08722b64066800506ce1834400816914762a0c0078599001605141c7800c801f2b74568860d08122b52004c05515b5001e003805515b5001e00a8add15a2246454f813b0006031c03a8ac31359000e001805515b5000e004801f15ca2b44001805515c60be40078adf08722b6400381ed09d2074426581a90d11003e56882c70029002656a8ad10c8a200456e860d0d8d000e001805515b5000e56880030c0e007c00a8add12f6271c48c808d118619c2001cad115ba183402a8adb1002000c5688b89138e05a2001c003003e2b94589805515b6) (ReplayFast.packedGroup 0 0x15ca2b5c0008ad10006191402a8ada80072b94004800715be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000004080004000000004000000009000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000004080004000000004000000009000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000004080004000000004000000009000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 84, 87, 122, 158, 175, 182, 205, 207, 219, 234, 242] 0x404000800a000004080004000000004000000009000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
