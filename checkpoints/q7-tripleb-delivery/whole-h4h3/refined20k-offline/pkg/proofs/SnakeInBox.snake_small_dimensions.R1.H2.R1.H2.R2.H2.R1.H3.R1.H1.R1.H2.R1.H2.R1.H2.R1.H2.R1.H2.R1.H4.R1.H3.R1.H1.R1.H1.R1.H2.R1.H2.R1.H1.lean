import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea354698c5)) (.fork (leaf 0xd619431823) (leaf 0x133836))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1b43584d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba56d236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc70881)) (.fork (leaf 0x19a2444688b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12c828)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x115623444))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1288a0)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3bc73867)) (.fork (leaf 0xee1d439853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xae12423843) (leaf 0xca58d240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x19222424809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1005f93f0)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be3646b857)) (.fork (leaf 0xd219422825) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4e899) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ee1dc33837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdfdb836e)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639c718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc357f23c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x72064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfb5ef25c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a432829) (leaf 0x138840))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb255d2b8)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14624c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xeb5cf252)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39863) (leaf 0x140850))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd259d338)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722844c889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x105e04406)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe61ac31843) (leaf 0x10de14426))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1161ed)) (.fork (leaf 0xfe1dc39837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdcdb2362)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1101df)) (.fork (leaf 0xfa1b42682d) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbf57723a)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x4e01c)) (.fork (leaf 0x19a2744680d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12d8aa)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21a433865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc6a8d3)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe7dc8250)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61dc39863) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xce595242)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff260)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c48821) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144858))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x108a0f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc6d8623e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14224446889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12f8ae)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb6565234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1922a444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xeedd63aa)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d632c5586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd5da4346)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x620bc1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10960b264)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd619c31843) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xde19c27847)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfa1b43284d) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbd5732e4)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x5)) (.fork (leaf 0x15a2744888d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf4de2258)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee39c6b8c7)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe6dc6250)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x121812)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xda1341680d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1025fd260)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x14227c4e821) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021e43a859) (leaf 0x145e84286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe0dba372)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e639c718a3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc4d82302)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x610a212422843084)) (.fork (leaf 0x11318f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfc5f13e0)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21e434865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb4561234)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15224444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xed5d3254)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd45a1246)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x15a29416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10760740c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1b434865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x114a27)) (.fork (leaf 0xfe1dc33857) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdedb624c)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846f8d9)) (.fork (leaf 0xe21bc2782f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc157b2f4)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x5b036)) (.fork (leaf 0x11218d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf8dea25a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21a433849) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc738e3)) (leaf 0x1111a5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x20220438861) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e23a473869)) (.fork (leaf 0xee1cc31833) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x122894)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xee15c1b817)) (.fork (leaf 0x114197) (leaf 0x150870))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x131832)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 17 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce1dc37867) (leaf 0x114621440))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x17a2ec568ab)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe3dc037e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021c437869) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc8589310)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2744a893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xff5f725e)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xe21b43584d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb8569236)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19623c45883) (leaf 0x149862))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf0dda256)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd7da8248)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be2844f897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10a60d264)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe619431823) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xda19426845)) (.fork (leaf 0x1be2844f81f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21dc39857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdb5af24a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b43284d) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbc5712e0)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023e470881)) (.fork (leaf 0x19a2744688b) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf3de0258)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ee3cc5b8b3)) (leaf 0x10e1a1))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf61cc3585b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5250)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de39c63867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcb58f240)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14e86c))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1308b0)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be35c63897)) (.fork (leaf 0xea1b432825) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822844f89d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021e43b869) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe05b9370)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc3d802fe)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x10d18f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xfbdf025c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21a432849) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb355f2bc)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x112a23)) (.fork (leaf 0x18628c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12a8a4)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1e61ec39853) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb214424809) (leaf 0x123816)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x14227c1081f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x106e06262)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1a432863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4781f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xee1cc33837) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12681c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x116a2b)) (.fork (leaf 0xe21bc3384f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc05792f0)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x5702e)) (.fork (leaf 0x10e18d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf7de825a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xd219c32829) (leaf 0x1378be))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3cc6b8d3)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3783f) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x129822)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61dc39833) (leaf 0x13766727e))) (.fork (.fork (leaf 0x109147) (leaf 0xcf597242)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x103e00260)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x17a2d4568a5)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe35bf24e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3a473867)) (.fork (leaf 0x10c16f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc758730c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfedf625e)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11b806)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023fc778df)) (.fork (leaf 0x15623445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12b8a6)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd613425843) (leaf 0x124818)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4b88f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x109e0c264)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe619c31823) (leaf 0x10d613424))) (.fork (.fork (leaf 0x720dc19817) (leaf 0xa213c2684b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdc5b1360)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xda1942682d) (leaf 0x13b846))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11d80a)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf5de4258)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1101d9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac668cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021f42e83d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe75c7250)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61d439853) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xcd593242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x102dfe260)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13583a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c22844f899) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e434839) (leaf 0x146685286))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12789e)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11f88e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x640a813024043084)) (.fork (leaf 0x12223c46889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xfcdf23e2)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d21a432829) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb5563234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0x15226444809) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xee5d5254)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d638c6586b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd55a3246)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1328b4)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1a432845) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4768e9)) (.fork (leaf 0xee19c2b837) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdf5b736c)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11e88c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x6604c)) (.fork (leaf 0x13e2444788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12e8ac)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21a433849) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea5cd252)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf61cc31853) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd159b244)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x105603262)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23646a899)) (.fork (leaf 0xee19c23827) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1722dc5a8b3)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe45c1380)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce38c53867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x107145) (leaf 0x120890)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1322240c809)) (.fork (leaf 0x16a2744c895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xffdf825e)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac3284d) (leaf 0x13a844))) (.fork (.fork (leaf 0x10b13d) (leaf 0xb956b236)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023fc7e881)) (.fork (leaf 0x13a2444688b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf1ddc256)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21d439865) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2844f88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10ae0e264)) (leaf 0x1ea3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa34c62895)) (.fork (leaf 0xe619431843) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x20230440841)) (.fork (leaf 0x17e2844f81f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc39867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12589a)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbbd702de)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc60881)) (.fork (leaf 0x15a2744688b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12c8a8)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235464859)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13683c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x17e2ec5b8b3)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe5dc4250)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de39c638a7)) (.fork (leaf 0xee1d439833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xcad8e240)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x130830)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1b432845) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x14227c4e891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe05b924c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc357f2fc)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x73066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xfb5ef3dc)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d21c434865) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb2d5e2ba)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x18624c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12a824)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc29833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd2d9e33a)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1422741081d)) (.fork (leaf 0x1b22844c889) (leaf 0x151872))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x106605262)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe61ac31823) (leaf 0x10e615266))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdd5b324a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1141df)) (.fork (leaf 0xe21bc3584f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbfd782ee)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x4f01e)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf75e725a)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b634c6585b)) (.fork (leaf 0xd219c32849) (leaf 0x13783e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1be36c6b8d3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc838e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61dc39853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xced96242)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e27c4b817) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff3fc)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee35c5b897)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10a16f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc758723e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x11620c05803)) (.fork (leaf 0x1a224446889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xfe5f525e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746689d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb6d66234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x11e23445883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x12b826)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd65a5348)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10960b414)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235462895)) (.fork (leaf 0xe619c31843) (leaf 0x10d613266))) (.fork (.fork (leaf 0x720dc19827) (leaf 0xee19c2b847)) (.fork (leaf 0x13e25c4781f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21dc2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdc5b124a)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1b43282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbdd742e6)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x85)) (.fork (leaf 0x19a2744888d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf55e3258)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ba36c668cb)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3545a875)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc638a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xea1cc29833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x121892)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3345688d)) (.fork (leaf 0x1822844f899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1021e434859) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12781e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x11f80e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x11518f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xfcdf225c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d21a432849) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb4d62234)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10ea1b)) (.fork (leaf 0x19224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xeddd4254)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d638c658ab)) (.fork (leaf 0x1e61cc31833) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd4da2246)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x132834)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1a432845) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c4778ed)) (.fork (leaf 0xfe1dc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b724c)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846f8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0x13c848))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11e80c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x5d03a)) (.fork (leaf 0x11518d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf95eb25a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21a433829) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb0d5a2b2)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x12622c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x4207c0e81b)) (.fork (leaf 0x115197) (leaf 0x1508f0))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1318b2)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ce1bc33847) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1da3ac568ab)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23d4798d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c124e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021c437851) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x120810)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12222408809)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xff5f73ec)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1b435865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xb8d6a236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf15db256)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c4b81f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x10a60d418)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3646a895)) (.fork (leaf 0xe61ac33863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbe15c27847)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdbdb024a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21b43282d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbcd722e2)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c460881)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf45e1258)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23646a859)) (.fork (leaf 0x398370680ce18823026) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba354668c5)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xf61cc3583b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de39c53867)) (.fork (leaf 0xf61d439853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xcbd9031e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x10815d) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be35c63857)) (.fork (leaf 0xea19422825) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021e43a869) (leaf 0x145683504))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe0dba24c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc4581300)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2102202402803004)) (.fork (leaf 0x11018f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfbdf03de)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a432829) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11a804)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13224444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xecdd2254)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd216424809) (leaf 0x123896)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xda19416825)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10aa13) (leaf 0x107607262)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd219431825) (leaf 0x134838))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xd219c32863)) (.fork (leaf 0x1be27c4781f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3ac7386f)) (.fork (leaf 0xee1cc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12689c)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0xe21bc3382f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x5a034)) (.fork (leaf 0x10f18d) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xf85e925a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d21a433865) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de3ac738e3)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1298a2)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x122814)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x10d197) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e003fe)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce19c31827) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ee39c5b8a7)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148689510))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe35bf37c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021c43786d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc7d8830e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x14620c11803)) (.fork (leaf 0x16a2744a893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfedf63ea)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b435865) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb7d68236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023fc778bf)) (.fork (leaf 0x15623c45883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf05d9256)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x141852))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124898)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f897) (leaf 0x153876))) (.fork (.fork (leaf 0xce19431843) (leaf 0x109e0c416)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1c61cc33863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdcdb224a)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10d1df)) (.fork (leaf 0x1da1b43284d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11d88a)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x87)) (.fork (leaf 0x15a2744680d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12d82a)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21a433865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe75c738c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61d439833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcdd94242)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x102dfe3fa)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4c821) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e42c839) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc658523e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224447889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12f82e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d61b435863) (leaf 0x139842))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb5d64234)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f4768bd)) (.fork (leaf 0x19226444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xee5d53a8)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4246)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xee19c1b827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xea1a432825) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c440871)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x144681286))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdfdb824c)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc2d7e23c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6704e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfadee25c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21a433829) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x18622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xeadce252)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23a473869)) (.fork (leaf 0xf61cc31833) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c244)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722644a889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x105e04262)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23646a859)) (.fork (leaf 0x1ce19c23827) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x17a2ec5a8b3)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x128820)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc9d8c240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x15222414809)) (.fork (leaf 0x1aa2744c895) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb9d6c236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc78881)) (.fork (leaf 0x15a2444688b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf25dd256)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1d439865) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd95ab248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f88f) (leaf 0x154878))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ae0e41a)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x167e1d286b70ca219322cec1510881164e4d286b70b03250c497457f874a194433c864c8afb099c4fe82608af3073c4ca4577914e22a41a3457587ea13ea2b9c5ed132115c628a84ee8ad320cc2b4456f90d2218c4d8456d86c60d9418e456b855e20542b4c83706e5159e2f889908acb266428a80810431158e080810306d115864cc8517010a08622afc51709dd15763ed87df068d156e277855986be0d7418e42af90220abc40a43e587aa0f942aac7d910b5154e19e834306d115467108e3088cf119c63d454d88ce31e22a1c46718ed15062338c748a73119c63943e987d22e32297c3e9171514b61f48b888a570fa45c3452987d22e1221ac43516fd149e21a8b7c8a4b10d45bd4519886a2de2286c43516ed10ee21d8b608a1310ec5af450388762d7226cc43b16b5135621d8b5889a3002c5a8445988b22bfa265c45915f9130e22c8afa897f116457c4415882a2b7a21bc437159d12ee21b8acc887310e456043ef88722afa1f5cab107d60fbc55144b987d62a7a25bc98b0f0512d64c586548963263c2d144a3931e168224fc98f0b3d125e4c5859285a7263416942b98572268224ac993010e124e1ed80f286b30d6418e4487859e0cba23dc3830b761f942da447181ee264a237cc8d191e0b46168899e88cf31bc0008c7088c3072c4ca445f932603cc02780f888bb2654025899e88b722ac45683468117022c4cc443b96aa0e945ab443596e62dd40a9c99502a62662218cb6313d22d921f8cb8f17220fb60c4899487d32e041e38b8287bf2d0459f8b1513c62c5a005cb03001610f422c8b3b07be2bbc57f8b0f0016116420a8b3b07be2cf45918b25162a2c5c5858afd08b62bb21efcb2d16562b944eb8ae68017117422f8459160210f4579843b15c610dc56a843507d20fb41f8843107be002c7178e2d14c9002e0058a7287bf0f7c540443188622a2a1f8c3f115310fb61f68aa887d30fa455c4435886a2b1a22fcb031625117622c843d082a2c9c5948b15162e2c0c5878aff15e2116e56f8ad713a22b621f5c3eb151a0dfc54743eb87d62a4222ccaf5078a2bda21ec41508762b8220ac43d08b210541f783eb15662ad45568aa115462a74548823b151d116621c8ac2887b10dc568443b887610e421a8ac4887710dc56944399576000c55e443795920e0c565443587d2105455b43e987da0fa455343ed87e20fb454b43f188620fc45444431886210d47168e2b14c510d60058a7088630f7c53f441587d20fbc55243e987da0fa454a43ed87e20fb454343f187e210547158e2914c110560058a6e87e30f7c53e43ef87d20fac54943e987da0fa454243ed87da0fbc7148e2714bd0fbe0058a6c87db0f7c53d43eb87d22a0c1f583ed1c4a388c52d43ed801629a21f5c3df14ed0fa61f483eb1c4e389452e43eb801629aa1f4ca7907bf263453a400b9312299a004c009144a002a1ebc0091446002a1e9c0091442002a1e6c009143e002a1e4c009142a002a003c0091406002a002c0051382001a1e3c005137e001a1e2c005137a001a001c0051376001a000c0011372000a1d2c001136e000a1c1c001136a000a1bfc0011366000a1b9c98f131626b21b4c98d131226aa1a3c98b131e26a218ec989131a269a185c00b1302002217ac00b12fe0022173c00b12fa0022172c97900150b8e4bb800a85c325cc00542df92de002a16ec96700150b6e48e800a85b3246c00542d79136002a15ec89900150aee3d18006855f1e7c00342ad8eea000a155c77100050aa63b6800a854f1dac00542a58ce6001a150c671000d0a7e3378006853b19b400342938cd6001a143c669000d0a0e323800284fb1794003427b8bc2001a12ac5dd000d093e2d98006849716c400342498b5e001a123c5ad000d09162bc8002847f15dc001423b8ae6000a10bc0070ae2001210ac0070ade0012104c0070ada00120fbc0070ad600120f8c0070ad200120f1c0070ace00120e3c0030aca00020e2c0030ac600020e1c0030ac200020dbc0030abe00020d6c0030aba00020ccc0030ab600020cbc551001106562978008832714b400441918a5600220c6c527001105f6292800882d312ec0044167897200220b2c4b70011058e1f5800882c30b9c002415f85ca00120aec2e10009056e16f800482b30b74002415785b600120aac2d9000904ce16b800482630abc000412f855a0002096c2ab000104ae154800082530a9400041278542002208cc1690009045e0b38004822b0594002410f82c60012086c161000903be0af800481db057400240d982b6001206ac1590009034e0ab8004818f04cc000409f8262000204ec12f0001026e0968000813304a40004097824e000204ac09f0009024e04e80048123026c002408f81320012046c0970009022604a800480df024c002406d81220012035c08f000901a6046800480cf01bc000406580da0002030c0690001017e033800080bb0194000405b80c2001202cc05f0009015e02e800480ab0164002405380aa0012028c0530009013e02880048057013c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x86c4cc4007800e0a8a110c22113310cc6198899e86370c6c4ce43198632267218ac31513391ef63e2899c8f730f5c4b843398672267a197c32f133d1e8e49889a48f4324d44d2479f801225ea3cec92d13491cc6398899a8f371b544cb4799926e26923cbc93313491cb649789a481eb03d44c940f381e6264a278c4f1134915f6131899a84cb09944cd45578afa266a281c3830b69130e396899a896b1ca44cd42878012155a141c9a1027e0a1c14184b48873140c2618b4916962d0459f83df0f2e130c5a483df167e2d045a58629165a2cc458d8b0308711e5e4c8810916562cc458d8b030871130e26187970f32130c5818439163a2c1425f86ef0d0e12ec1f786f909722a6c4e38a9c8f33130c58b8b1b160610e23cbcb1516362c0c21c479585fe0c1418e4793934614744d1815108751e4605c80b506391e0e4c8873b0b8615ca3bac8551496216a3b9c995028a07640ea440188020c722e5c05b00a6172a07cc0f913250cce4cf832f06660b0c3b8c05906d11dbe47d8a4d11e51be637c8aae8a0314046fa476d8a0237ca261c4c3166d1a1e3438ada8ddf1bbc574476b922623ea3b0c99d006e016c18a475f9332021c14a82188ebb373c48b8dd0868b33841a28ce28eb334c441c8d3287c30a341f0861901e91d5e42b82ab10211d564ce831302b60c523a8c7b50602215a3a1c00506d11c9662a828d18a51c7e6138c0b18051c7641f89b0862f0c5c4ce471790da219c4ce82ef06251c360a884488e172674384c31b138a0c5a383c9990a3a01fc10c47059332088410c844900da1a92381c0bb0a9209a20e9c1d313291c064a0893d13611bfe2b7885a8dfb20d441889b08ae315c44d246fb8a3a086233fc4a102e611d22cac6790d020d1a14dc96b0b290a36146867f0536265233fc75d13250a364cd828d133115ee4cd826f0c811346103820506390cd619a899e888b1a0c3428346887b11144d1443b894e19fa21ac37f0af510c6063812f063910563f287e1068d03f64c9847113aa03f21a9cce106a6338a1f4c859149e2152005c4310df60fa421a843716e210ec0058b03082a2c2c26883df163d002e26883df087a2c8c59c800b16a51bee1f88b9a88632eb45d586fb08622e7237dc43716da149c297850987e22e6221bc5090df6130c59c8437087a2c9237dcb4f09862cd45958b2d169a2d044f28b3e898710dc5908b0308730fac583443787d6105458643eb89861bec37e843708721be41f546fd8d0e2b7237dc6ef15d51be64cf8995155a013455546f798c2001c63146f59936001464e46f399521ed465546f19ac20f746b14669934237142478dc68a0319a46f885011bdd19a633489a4899738441eb8e1288b338640048e1a887b105458884590dde10f4577441589961bc434384148de31bbc576468795ae265c2e28ad887e32e3c1f8899b0d0e2e4210cc21913311bbe572808b15cd073e2c185e8839726540e580d5039d1bb616482ff05611bae43a887113611b9e00082f30dcd1ba648388f48dcf0ad415846e58db6265a231cda908c636aa371c5830af51b863f585b90b691b7e2fb85728da7265c4a186d68da3265c14982870dad1b3e36989968d9b2664110821900fe0da41168227135d1b2603f83688d87305c60c8717132d1b0669888471a651afe4d2892d14a224d21acc35506b1088e11189988a0314044d044f589ea269235ec9a512aa227c496415786ee055c1be46bb93261174249899e8cff0b3c22043ed87da19fc4cd46ad8c460dca355c563006a039a240c479090226ba2f7c5ef13211aa60a782188d4f029c4c946a588a611541b446a1815202b418e44138826104418e469d933e0f7419c469b8fa21f5c1b94193800a06540c982e88d2f154c18a425f84be09a450087328d23210c424837287f7268434883fb11e51a4647988a51345123e247890b13391a364d08455027a10ba25bc99d055e204415c84b68d17266c147868982de15f233ac9a3058e114c339c44b13da1112338c7f910a908d660b8235183118464ca899f0c2212842f2832f0396055406a83688b8f1fe42e3466f8f4e0d1a335c7f70cd519b66fb85231bf119ae3d388568cd337bc4a28df08cc31d04395465f8f5222ac47a465d93d6074232bc8d511b626c232ac8a311420d1a325c333133d19265e48bde8c8f189431385fa81f703ec4c9464184be266a234c469135d18fe4ca81d513da15e231ac7cd0c6918f66ec83cd1bb518ee4fc825e8c73266c14485d28c6f36a46d588e111c60dca31ac627113918ce14a80fc8c5b03f44c940f79326274c07b462b9a0a346230fcd6d079235ba301cdfb0c0518764c9828f01ed186e397899a8c23267c250833287a70f4c702460387a6380a1eec3dd133d17ee4a9894d136117c646789a28bdb254c3ad897a8bcb265425085788bc736a422b8daa87a737fc1e98e008bbf21bc44485de8bc31b1c36283468bbf1eac42c45d18fea17422eec5e91321174e4cd81fd04b917463f9834683ab07544ca45cf84f60a7c1b9422b982e08ac60c45cb82a212740eb45c993221d042d6426184c2266a12ec25d1335111e2238a0b0891171e3fb83468b67267c19b8a09066516c63d588f6866f0cdc4cf453187a614c2133c267133516be27989a48b5b264443785e88b470bc4175831c8b4326540a8849d08c1) (ReplayFast.packedGroup 6 0x266246bc9a50a2e13bc46ac20304020c72469c28d051212d2468c7530e6a1cba467c16f02ea12d2466c26f04f21cba465c2b511930c7409d8405040223160a587c6881b1034205831c9187067c4f881a0918307640ee8368917f02ec1e883b4917b0a24137816f04d119ce33989a2917700bc0c5864c912b0c1c184831c91231ecc42a478190da219c435899d1322120c01c831485730ae43c0899c911b34fc439cd251a123442422cd891b3d20d66c48d9a8a8735f46ac8542906734d46a348319a1a349a417cd0d1a4120b66738cfc88df11bc6684827997a3342379ccbd19ad12fe25f86f28def1bdc3794821983a30ca40ecc1d1871206e5f88c06901b2fc460645298a522f7a3facba117750fc61f88bb48f132e845da47258dea20d469b46f58a7220cc69145398a7220c468745398a4a20bc67f45258a4a1c94674452588de1bd4669446f88de12fc2928539190911be2378cbe897f1e2425f882d18951e263c3882718691e1e3c38821183d1e1e3c3881d18111e1e3c3881b17e51e1e294880d17c114a62868529179514361f8850d176d0fc626a83f117451aae00e801b1322029c3554029801e00341bf80470b4600a231ac873079218d23b2c3dd111916d63fa85b707061ae42e685b48bb722542ed459b912a166a38dc8950f1116ae44a85aa8ccf246433345a9923216a2334c9650f0d19664b286588ccb25b4448464592da1d9231ec96d0e35169e4b686648aa325b42d343e792d6191216ac3e705a90fae1f5884489730fac59884b90cd22d1a26ac3eb09aa154459945018c7a140241ec63d107920de41b883c9173369c6db48b79b4a36da45acda71b6922ce6d28db49163360c6ca48a99b06364a453cd510d0d22766978d42913734b46a148999a5e350244bcd2d1a81224e6828d1a911f341c68c488999ba33ca43eccdf19e521d666f8cf490e315046644467987e119a42ecc4108cd214660a8c2a909b2f9c5fe484b97d22ffa005c00b17ad211e0058bd4908b2cc426a43eb908a0fac5844845960a2c7222cce0908b114be70384588a4f382470645099c0e383221bc437177d12ee21b8bbc801710dc0058bc0887312ec5d24437908a14242978527087210dc5b7484589762ea2420c4bb174d1166705845887a737f41e945019bda140241ecdeb0a011db66f4876c9073379c3b6463d9b8618f241bcdc10c791be66df86f88de336f437c46ef9b761bba343cd5f0d0d15366ae854c8c3f356c30f86f11acd187e30f8d72906b347c419cd0b106333ec417cce50e4b333c37ac46f1975150664585408a5b3224296452b990e14aa379cc830a4911be29c86f30dea32042378c908deb1bd464f46f38de632b2233cc5108cd1466627851889b3313426c46f7989212fa29cc82d0a721bdc623872518ad1bde37b8c64905b30c4413cc1b1043301440ecbef10372f74406cbc70a532ecc286c3f1173d13565a284b887e319a41f885290a1a2d9c5a184d487e30fc45c94669965e15465828b1887df2a741f744cb95360fba22cc55108b2132c70b445988b2387a2a8c5510cd2132c70a466988b2387231ec63d1bae19a46e6463d8c7a378237cc6f91baa19a46e546f98c7a377a377c6ef1ba619a46e446ef8c7a3772343c6870de235aa343c61f1aed15362a686f11ad1153630f8d748a87150c3788d648a87187c6b845418a82150c2378c988a871bd465345418de632d2296c52d0a8211bc64b45418dea3292296c6f3196514ae295852d08de3252296c6f5194514ae3798cb08a4b1494295846f192514ae37a8ca08a4b1bcc657446788ce14943928c5e8a4b1bdc63645198a9a14643928c5c8a331bdc63544d98a8613643928c5a89b31bdc63444bf8a8212fc3928c58897f1bdc63344bb897614b421c8b6b0a4912ee1f88b96897312e4295851909b22da225cc3f117290fbe25f86ef0d0e12ec1f784b90df1163e2c7803b1321202e6ab886d1aa9156e4d285130ab51c764d285170ab504d61d28183029604d2360cd311a661b0438e43d787ae25c2376c0010dd920261d283f9027604d2394c72913351b861c186e0900f0e0c37046e386fe1b8a038c383010a01c2158c001056a0fdc1584805874a06040a6813490070e0c2da45ed92aa268c4ad859d1331002600485ec8ec7240c48988f88e270b244cf46dd851a1d8a1b0c9a506c2157a36dc6b108f517ae4c885eb145e159a131c99b0c8227d413145e7932e1b7451886da89ef17041e28713108a179a279c9a509ee284c27944f9934a13e44fe84f281ef03dc07d480189ee2692277c4ef13491ffe27c89a4888311044d146d98db2265a36bc6d7132d1dde00087768ffb234c4d147f7919a268a3d2c0050f491fce46489a28faf23444d1454f87ae153a074c0e9132117a62f489908fa317ac4c8472f8e5e266a395c72b1335198e0a9898f0cc51f3600082b08bab022c4c785d48f970f2444e47c98f962672215c42b13411f1e1d281348f8b0e0c03840e381c62642072c0e51321039e073899081d703ac4c8431386262672326c37f005107460e8899486230c444ce42e9800a0ba2219c433134110a621489a0885f10bc4d0442d885a2682221c4431345112e22589a2889311244d1416b878e05aa25ec3cd097907360e6899480c7000c03142a3874a193210ec21d1331087e10f89988437))) (q (q (ReplayFast.packedGroup 6 0x2a0e39c873f03451f26238806b01e504fe09f89a0857729fc22f815706d1093e3e4824f05760dca540c1ff133129fe4c9810100fa03e2044c0e50112039a53ec9a503fa157a53dc3db010e0dda356c6210d5903be0d080ef034529e6437885894ef041408389ae94eb05841b4404d809a267a539c03102f606824bac3df09aa18745954971878e0dca405c94313e9132e265880b12e233c46818ceb12e910e63ae8bb1132a2e740f0843917722f324b7c4cb12dd229e40588a68a8725c440585428ddf132c377461f9016187a420c75d10811bde22886f68a57114429547878eba0fbc3c38c388a5b1144296487188a221c225dc75d097529c63ae8438886f1d7421b453987de11443ae85391a4112fe1f784510eba12fa237c3ef0eba114423746f587de11443ae86f48a4b0fbc3ae84510a4a33f21f8c3ef0eba0fc2537c3ef0eba1e1c61945298eba0fbc294450d8eba0fbc28644d58eba0fbc26a43df8eba0fbc1ef484d80162132425c00b109520de26588368a03132c280483d899620f237cc4cb0df11bc626586f0916325c445848a992e222a22a6c80b0a991a1e4058d530d0d29b64b88d7e94d725c46c0487b90f61ee2534c14f0f8d299e0c08185063929964d181510441298e05e80bf07fd099e4cd826513c2099a530c34714ba1df44084a5f8d66266c4cc8289146627841324a478e3e2fac5fa47158e2a1c441b940eb87ba22144cf82cf06ed03a607589c301d1204e4098a47102929763f487eb068d27ce43589f2871f26740178920870f0e1c1c789ae8b8b17144cb4a5b85e60be418e4a55968218a459f4a5181162664291821e949f266c0c38a4d85120992525c3ef0eba2ec42944a4590d6215a521c315147b0cfc1a089ae9473154c1628338946f1eb451ac86710ad28ce359899903fe0a241334a31999a267c6778cf1145f0d1466a8cb7198128b64b8880b1b0e2684666899f198633546788d031a2a34a469e8d4d0a9a36046c78a251b1635fc30f8d491a7234946888d01145733ac6768345196e209a512c4cb1b46271c45c883d0de2288e1e98a219072180c50d4a1f8a9212d24e0c5490d7d211e1ee832e80171d74423800b03c22eba005c4bb001525c66bc840f1af51d764d08b63027e2d92265c75d134625c44ca43ef943e0fbc4e089910b22132a50fc99d099600f41f74a1b9c1e116224dc49b08e9285624d8440941f05ec4ff443b8876268a254c4a9093a23da46ec1d911b925b64cd80a512d9282e1ee888507011de63bc878b0eed18765a08109167d03464c983dd13362824147864d0c3a03441304a098092267a501c0b110ad280602389ff805a19324b2c9910c46162c4b28a2d0fa125964b2899093eb0ae44f9c5c3102127be24e847493db123c4d043d7920a0f5a4f4c59102f619324f2c995009226542538151030a11824f1c99b0e9a05bc130429f8f360a7c36c4967932e1d1c4b349d985961f324ebc0310c9901e603c807293ab14144e9c4fd09f525d66808d171a5225d21a4c34906d1274628a84fa80ef01dc039497b93360a244bd49c79b6236cc2f18d971b391dee3bd877683d72f0c0f58bc4938b268c0a38455088d12e60da81a887d734446928d3887bf0fac1ef84b89383132c01d83ee937f33ac6608cd48d3f2f0c34f8bc4937b05bc4dc41e1978607845e249bb9a620e4c69949b986d223044dbc033035126d629085150f2d10f64d1843d141211224d9cd8b1b3926b64c9808701e526ae284852e8a3f147c2898796935303ec0ab8562915722ac4c646919a621a4469949a7921223d24c7c2cd088126363be877693170c0c17e831c83f707e40fd831c931319441a34987933609bc0b782608a43255429089a288a331f415c8c7e889f11442274985982e1c4460c4975913a22344538d4d115215344ba49819302268a4c1c56301fd046e5a08b3f023604841b44981859a19ca252c98113250a4614884a5050d260614780f292ff34a469e407380e61f124becd3d1a9925ee0c3825c92f3012447c45d38516174a0b3c167135d25de4818907136125d64598d8112de25ce6c78da11b6125c66e784a91ba125be41b86f107a620e428486030a5d25b64b6899a889f113c4d7496d84de1a2a4b5c30305fa13424b4c5bb0a05259e329879a8f7b16dc281457d933609744f9857c849f1ef412787c892cb162c31185ee902f15a41b9877f102d258e23f867e92c31734281495f932221dc2c6895892b7188c2e749599322170c3a385e88daf16ec36b4957933609b4140855692a3266428e81510ebd253e4c980bb051603ca4a2c9910c4216f42b9493d89de145c4cc40af815602bc18e408d812202340754937933a120c01c8312926b08744f5821e926707f448e4931920223f20d4c1a313ce06a2497c7551182068a091c125024626ba36fc9910b721b7c401492d896a28e4397492b8b0a10d2493c1790639248e1e880a7076922be33d8677068d161e2c38434914b0fe41fb831c881f22bc4d2840f114a268a490c315140a0c622e0c7390cfa1cca13ec5c10db209f440a491d816222f248dc05500ae03aa48cc5170a461e7248bc3f31341197614682890e5d088e4cc822113b2088a200c9950cba15e21ffc3ff08012436110821900da0da2485c285052e26ba47cc02d015e05c432648dd827a069a46dc72b03fa) (ReplayFast.packedGroup 6 0x2d9e69e888d0eb234725b2c993009603f2527c86d077a1f8c42b49dd9336293c4ee897a8d472f0c3518bc496c726144cb4b6198462fac40d4835967a365c4068c21186e13646608cd519d634046888d251a722b8430f8da11172206c41086f7104e20b441788331b1a36746d986f10a020f4c4d586030eda1bbc22bcdaf1b0e20d21a9cda91b56238c22b434999c2338c1a98348926f21b4433893696bf00141b940d993320a2c10f80d904312d76087843296b709e43cd4a15942a268a5acc07b0c592d5e00b80110ab12d565a4893896a712344d04b518f662c7a5a7c7ab10ce215a5a6c1530afd2d2e0a982a296931adc35c83468d37338434d8ce2968f267c253804b065d2d163d58a34891f123c24689ff11e916764d184a70b392d0e04383d106ed27ce5678997129627ca59ecc4504f2310a21bc43717622ee259dccf90fce33da22bcda908ae36aa59cc7470f3512b6256899e966f265c35989430b8604fc39d879a966b267c161838102be0cda317c62f0c620dca1dcc3b5077e0ee44d7459d934614542ce4b3382fe280235ac6b5132d28ee0ef81db135d285e2dc8502888723f451d88f28877268c21d84a7059e285c2214afd932e250c3a386b715f92cc6027805703992cbe2688ae90f8d18ee5ce87f5179a2f3c0f08baf0f1109864cd80b104de266c31d82608d5310543544b298fce1aa22e9c5d313352c9e3be8b25882a1dda591cd391a761d6468e882e93bf11742304621836e277a2dfc9910b7e18842f74b219b5a1be258fc7ef110a21524efc5950dc519064cd864113be0992428c851181e300a56dc8670fc62182535c011002e0d6416483cf06ed290e058872a91632cac58183de890326742408a4291531eac56d47058e0a268a12fc25f0e551a1e34388b08a571a1c45444d989b214aa25dc4bb17a110de21b8bd2916329ac458461f94d636422a0c61f1a6a352a296c52d08a215046654af18a5a331a536c52d1989187e30f8a6c8a9b353c2a6474d817a2bc2256c4ad132909e64cb874d04f22642308c6b50cfa1ce446d405b80b61842563c1c3158d09f613e8996963b0f3c1ee8b1096371f642dd896094cb1f8c54f473f8e761cfa290c99912aa14845324a01814628024f1c73b13c522ae3d488aa92671524499493d8d66269435a893c91a323444cd48bb8d6216ec28142fb85f622ea386c9a30a2a1c321a8c04506a11c26384899c8fe31fc44b0445788da115a55dcabb1335283e0568a0e96330fdc1aa82cd0dcd24b6496899a96271abc328867705452486490899c8feb21043fa4b1190d6216a07cc99300f603e2587c7b3161b1ec41a34b0b8fb2103c57488a5134a268c4a18b0992aa1e62568c99301f6277c07a448993260a3c5684485891212144d74b0792861e5a582c169135d2c06359872c95ff26942a384f095fb19443cd497d92fa363a57dcd4d0a992be64d288ad0b252bde0c28af580921932248c4910a9d2bce4d287b308b61e72578c0bf06392bbe2c6858f06252bb62dc880295d725243dc4ae98806101418e455590d61552573c0b3016e0c724e5c99301f2272c07d48a7914e22a24ffc7ab13390d46051817113fd0d361a68351135d2b9628685290c9207845d7404d809a26524e6c86b10b518b64c980f9139a18b2571cd3915c329b46a4861e95bf0bbc55f875095bb042c3148992926b24d44cc4a27932215cc51385ee95b726743da831b147a267a00fc021003e2d0459f811b0216264452a899295b31f9c435885692fb29ac694897d0a990d46670835119c50d366718ce1069a267a1a8c351133d20ce4198542944336346d18a251172361441b884507a636cc5104ad7935e12640ef857894431bc45104ad58f621112569c4c3051a087a3d6ca910cdf1eb43374ad1809603d2567c9a509e228444004acd8d06228c4794acb90d621824a5c94b132d05264d18455029210f24bac97516060f7c5968b2b14aa029458a84d492eb264458b8b0312e92b260bb817b063903a60748990958f15744b44ac582be0da2561cc0b18412b064c88b1712e925ce5358972957f219c4ce4235928627ca115c235045626ba0acc44102b211223f6c7ed0fe20d1a55ec7b10fda215a55dc26513ba09720ffc1fd03fe1e7255cc7ef110a1dd219ac99f066a281c3254ab7816e193251ac7e314692ad618e86a10c991f464c8886f0b1a1f42559c7e30d5321ac42b44699332147435444639b5236ac23184688e2b305c38a8c1883eb09bc0d141f383e607d44d74a958142028c18e445788ae11ac4d1836911c22a523b0c7550ec20da2558ca6b1b1d2abe0438aaa8cd719ac42b87ad0bc12ab64d1849d0891276e07989db01e92aae1be8a0706f52a361618368950f052c10c417989c2139c0bc8a8715192a860db81991542266a546c7c7151a2652554c86d10ad2a3e4ca8a8f00b7267c4ca80430942192c02d85e4954f010407b4aa58e76170c2f44a9989062a62551c04106d12a8639c88af0e552a7e359894312712a76001838d06d12a6e3598996953300e40d04697933a0bbc34b4a97829a110254ac00306e51c260ae815f0e112a4e3c78776952321bc42b4a8f80961842448c85511221ec42f04a8d812e04d44cc4a8b852a11822e4c9910b1a1722544c72f051a0752543c13b13411cfe4c8873f0066039a542c13f0349)) (q (ReplayFast.packedGroup 6 0x29be5818bc914dd14a65818bc90a511436581850c87bf2c0c1ef464997921922426cbc91099002e5e4800b17ce2ffa1e9c66d07a5180e336860297cb2cec6804be397922f925dacbc917c52e2659d8d0290f329a44ce8879063529a643b85910bd1293e2e1873b0ab6092c2f4455b933a1cec3c1855b0bd51ffe4d287ff13f613c2511c6ad0be515ae14f856a923b0abc5e9487990f22ed22e7c2af0b9d20f64358856900b00c4014469d80f603d22adc03d0a4b21e4189446982761f1a212c0bb0e5d0a460188b72831b050c3e34167885e059c215818d085d05f64d089a509fa1ffc0be843282c32f2459d8b03199a14920a6c66d107a288a061c1fb1239013e4cf80a9015a2684452825304b60b3c4ca84a7029a2654253804f04b6093412980b1015202b44d0886d018626741e083c3059e293c3f187b510b61a741ee833d06860d040b08513052226640a886cc82c3096c12980b1015202b44d0804f0186267452787b10f66178445289971822227c2c0414d934a156c5678513029a2fc440240e397922c0c1f881e10c91031604a8c04818722943d58bf2809f013c06280a9015a268445280b104a6096c07181611342030c05480ad114a094c09d88051329030e07180b1015210944d0899f0b46030a212cb45133905864d2855b0a261094108831306222674506899e81c702c405480ad13422294129825b04ae038c0b08253015a268405488a5027620144ca41618d420ad45f440e38ab62b3c2138a691331013e05480ad13422294129825b02c22e2405882b9015202b4452804f04a609341208257168a1f8c4ce82b5056e1a844cb823501c62664234803518112e262ad8acf084e20144ca481d807610d2383c81d09b1030e5a280c3180d109645289a5159e10945c4899482c3096c05880a9015a2684452816104a6267c3838bf3133a304c50680390621304e12d80b1015202b44d088a502c2094c3838bf3180d30464cc87931329303601c8c00981329a403f813906d12fce5a289a50a262fca603c99d00720c4a383c9a102c21ed43d58313007226720b0c0a9015a2294129825b02c2109438380b101851c1e4d2855b171226520b0c0a9015a2294058825304b62b3c061c48d168a2672027c161134a013c4a18996809f05844d280b1168a26744ca8c070fce267c2538257049a013c06180c1015a02a412989a1114a30244d2814d0e0d302635085a3025612341894c07816205844d28257049a013c4ca80ad0152094c5a2899d133e0b3c60389a51812250c4cb4c09829a26943f1899f094e26844528706980f1a842d182b113411c1e4cb86b30e5a147c44f870482c3095c1268161014a264c05880ad0152094c12d8c0718121034289804f132a05344cf82cf094e11343834c098d42144c2ac82cd14162d141f4899d0f6a0ac44d047078e0e1a944d04c07881a144c4ca88010ab605345c48513133e0b3c253844d083e2682602c3dd110a0de2600c13b17df12340d04bed821a088a108c7ab17e5058605680a902c222944d0416197de2fb40498253049a095c4cc816106da08444ca804f02321134253899e82c3266410c8151132904660b0811906d1013e02780570c7d2b16049805915892fbe129824d132a2fba5fec3d9050d2fce4338a3510ae1f9c2774bf1883e11325f7c99902a2088a5f6c51d13312fa65a2899c97c32674246831097bf26943f18b068cdb19b44cc484b97922f94425471f98221c7a5eec5bd17b72f4c5144bd9934a227c3d04a298ae628a42b346cb846626622e7c6cb0f0617a412585ce97af15243954bd582ea26524c4c58313112f4e3cd85cf0db12f4609d88c497971dfc4074bc997b21ad45ed4a479806303c5234bc7934a0d5c28b8b8f934a2e3c2774bc1822203d25dfc05706d12df669c8b7c977b15243cc4ba995623682493cbeb175105fe0bf89269777208437b4bb793360a2c573857c976b00f42f44bb381da04641114bad982e08bc60c4bab8d66266c058816f04de28ca5d4cbf515852e9e4cd828b017615f25d2c01f02362e8e460813d03492e8628b875e89ab2c0c26a8ac095032fdc6058b608d6b2a0435a899a973f219c5cdc41510ad2e665368cd8901f21dc2e1880e972f29dc07b4b958f521ebc1a34b93863a2e460428376971f286427a4b8d8d5e1ac41a344d589aa0f7c52a8b2c97171d042614a97934610341678a96971310344024a498d060a8a2f8c5f114921f5a5c3c183031615b25c2c5ef0ae6289c01e827903410b061c6884305812e0e28e8998970313646108c3696ff027410c4b7d95c2362a5bbcb770f392dee09d842a96f3170c5bc4809829e202226ccb3d09b11bde59e86f68a332cf428c485d967a2172233cb3d08cd11be59e846e8a4b2cf42924b79928620425bbca410f3125c6437886086f7147403f837a858325c41b440d585821f32069c0d501a6069a57ec9970b862bf25bac99b051209725b9c0b9008a19324eec86f10ad01964cd854713b90186030806504312dc60a8844c96df01342304b6d870201bc1bb4973809227a23d1c9a512861f743d1488f9982336c5b588751a06223c68a88971a52229c69e88b315f625cc4b74b6b99b628c22c0c9a50fc61602252c993009612925b4c73b0e65286e6888d2b113a229c459883707a6286c30188390de236c46d08ab115f6) (ReplayFast.packedGroup 6 0x36e442d8857133e33341ee87b5068a336443e8cef1712224c2df8993141231ac62689948b7f267c4ce848d18c62c5426a863b176a26442e18c2f1bca365c4d18d1d173a295455b803d0bde16fc3028623165618dc2a18a81103630dc26c89bf17ca345c694889d111a2bec34388b3106e0f4c29384590c0620e43788db11b42187c5708c51198e32ba55bc99114aa267c58a84d50c762ed45fa8c0b133a1234617899b1bca269468e8b9d062e0c84192845f184230dc26c89bf17ca345c694889d111a2bec3438cc5091a145c3028a7b156e2e1409d8558998b2cac2a1881b1989331e37b88210467305c60c8715046608bc3a14cc590421bdc6578c5115c2187c316ca251b0e362a22fcc17183208cc1178552871b264c0438b1d0c5a125422f8091065a0da41bc838d102932fe6c38c6108c6313e0ed8c4e997b0f3c17683b491bf36a46d588df05b626c265dc99d075e0e6464a8313007a17a2258c04d09611d763ae8d11111a36a46d58d2515f611b44718ab10d222df45124cb5933605bc32082790bd132ce103820509a22ba46564cb190d6215a635c28b0a2e31ac24a8047065a156453d4429885e28642144caf997226744cf8ccd068a30c255ac99d00721ed4385899f064a324c55a8cad8ab23162604cc090bd1059e09e8166995714dc0cb8bd5133a1ed4385899f06420c8c19f833d192626542ac8504941310144c9840315ce26742468bd5133e2c743268ae9010612944ca47459322170c3128745141132a645884d512da2c52142cb9d132a2ec40f08284994f09bc5f7457b933602c42bd4ca599aa3232092cb41024a2cfa651c8c10351328643387ab10ad0e466988d3307120e444d74bef80722fba64fcc3b0a31327642b899f193721b418f4c9987260b0264bc323163a1c2c4c84c95933a00e46154bcd979a2ed218fc31f0625324e056864c992312344d04b9386b22e4a647cb0f14892e461af8b90991b33ac5f24c8b934a250c35c872c991300e40fa4c87852a125218fc31f0621196e4c989b90ac6196a554cc2b15520c4a142c7890c91001e1b486c9070e024c1428006990b01b404a8aaa990723e43d5886710ad14164608505147519364ce82f10c9928b61ee832310b621b418d41f39a6234cc5908391071207ca174c33d05d10d4e6c38a311712345468e8d29113a229c6cb89a3111628b45f28d311a6626ec630884906a532060a5875e88d711ac6d54c7f8c922fda63ec07f12690b4e0ab837705a20b4a63dcc6d06d131e6324881a98ef1db43014c7599863352160c849058131ce6758be51a2131c64458be498df17ec49c4ac5866e2b141bc4c6d933e0b0c19e833698d7145c573808706ba3164096837698bf2ac46f28c5e98c3347468b8c6098d334446c58d2515c51b261c0837d05861b22633cc3709b129d61c08b6d14e93196164837698c7267401b8343062d3186694889d111a229c57d88b31562317e6d08db10de2053262ec9a51692160218dc31b1339316e18e8c5985921f3250dc9910e76286a62bcb6d0aa531561cd8312939326fc5f2431b8636272418c45058a0a2db2629c0b5010603ca235c46b08da0da2628cd131a4a34245914c4f84ea068a32dc07d13950bee02280a305f50f5e39e83d68c9f193c32d8a48989b08045e845518aa2165a59dcb3b063900a60178028876b0d5c1de80b10769312e04389da9893252c56084f1027615b2623c739132d311643387ab10c1310e4a48c41928e26c261fc3471873173445d446f88de05844168c35868a32da619c89f12aa2a7a618c82710592a4e3be8a92985726741de83129853276c4c94b01934a250c5804c27982e1b2c60c425d913e266c4cc85d30516160435a825c92cf265c3a3896704fb09f41b943ef87de1bd468e8759106517ae5878ab28b13162431185ea8ef71e2c3bd4c1f86ae0ef44914c1d8d96154a2afc3570abd1c3e38789b09837266c33e872a96530d5c5944c15932a12844cf4c138d6a07f43954c09849615ca4dfcccd133e267465c8345137d301e43585e8953b22cc5588a9c980b1be40a64bff8b7217342814bf38d960da2590c9bb06d228ae698838d1a65222e666899f19863354515479f91161e7a54ecda11b1636c46ce8b2102991a466988d3313762a743484a09941228a44ce4bf1961e2fa6442886097cf1ab42b94a6191da1cb2504c5eb007a149651485250ae527a635b86b914c10a06140899a93a72d242c285dd132a09e452f478f8fba1e3c455426b84d6266a13fc50713a509ae135827f04c903464cd80d1141227a42f44bd988de20b25e4c8d911be26c259ec5850bd10a06135828104c919364ce80310c9a0c9418b4b3b8ab21bb222bcd971b3a115a582c8390c05058e189831702c62c12581c9a509fa141c4004ae589fa13fc4d74ac1929610aa510c7d9110a2c4250dc5c312be29a40d0488f8a3a2f644d1483596062b02336cb3b0cda223a3aec66d14351c963368b3b1069150e5e48b0315c911463368a2087df2cec5818bc9167a150c22883ef0eba1c946a34a258cda2892265cb3b0cda132a516c66d167628b2525cbc91606292a4b7c66d12dd20b659d882c8f0f2c0c5e4878691272cec449462b967618aa29ccb3b16062f2459e8538897f2f2458184be88df2c0c5e4846e8deb2cec5e48b03167a1bd21f8cb0307e1)))) (q (q (ReplayFast.packedGroup 6 0x170c6cb8d1d1b721d14430887f073a0a9c173899d134212341768c95132221ac4cb85c3133605a44f08cbb04f228cc4ca42a7974e0a9c40d8b6118ce21ca16ac993010e02ec16a421393320b9c4ce89a1091a267c1768c95133615240fe8ba71322264c28b89970b8605a44a182130afa0a244ca4213933a12341768c95132221ac1ab8c63079e0e6c18f831b007a0c8440a85ef07022db410942e782d226844d1889f132e26644cf82e713220fac4cf81691332268c44f89a105ce264458e838d133a12344cd851703fa10bc6c3899919722e74538843710962f8c5f58bf910a230bc2338871199a26744cf8345111205a44d1889f13420b9c58a84d50c762ed45238c3b0a3229b466c8cef1712224c6018bf51816264443589970b860e3424689431b2e36e45888857110e21fc3da87b30f621d145a48939129a0e7414283ba885f264c043828b043e15f405980b715662ba43da8c6318d604ec215842f099a2ada1f5cc8b0b2617aa1ddcd451a3a206c5b08c3709b226fc5f28d171a52227444688a715f62ac46d088b91b621bc428083d31356180c3b686ef1b5a36746c58ae118a232bc37b8821182e30644c2822f0d2234241f5439d932236a46d588e111b2238c35689b10e9615ca173c99d091a265c01c82e7063e322c2c9886d161e215a1c6c1691346227c4cb8991071a05a44c88b1d10d6265c2e1899d134212344a189990a2e138427284c90582318c2158433027a29d436482c305a60da21c6cc8b0b2617aa16ac28b01b20e3410f42d387262052160c7b510ad0a9e58a8991173a264c5958a550a85084e31182c082d326644ce84ad134a145c1538357042600e41de89a1091a2f8464a831f02d20be417983bb032e0e7425784b305aa0b4c0428a5b15d22654332c16d18990af60da821884270af41538213132e26442e1873b134a0d5c4cc85171342267424689a510d6304c65d8b8e8a0b0a540794213854e0af41098998877726941ab8bc7076f235c101843086a70aa436e4213934a0d5c4ca899f139e0f3c28b899d05da2cd42558bd5132e26442e1873b10d617a401e89a1091a0c7c18b8cbb076e0eec1908bc70a0a0ddc35a81fd04262a2216bc9a503fa15245c742a7934a0af44ce89990a2e0b5c01c899f1342123418f886d10ae26744d18999134a145c15e82d70072267c256899717d6300c6f282df0cca2684246831f1a1221b46dc87b50f661ec418b8c97171a0cf4192845f096a216c3b28d87133a267c1a28ccd197230b45ce8a71086e2f8c5fc8c0f184a30ec28c8a6d19b233bc5c4884b10a2119c43888890c5635146cb89a3096a1cac42d82a705ca1cec39e8b17106a18ec5da8bf51816308461b84d9137e0d4c5f286f718c220846d48dab11be206c236887f02361c6a3b2c28d11f6195436d808b0c1a30a238dcb2d0a8519964d282bd133a266428b82d70072199465c8b9d14e210dc4258be317d62fe442889a5057a0b7c616846710e233344ce899f068a222421c8bb5148e30ec28c8a6d19b233bc5c48893132a12ac6018bf518162f544cc851705ae00e46a28de51b2e36e43da89a1091a0c7c18b83c30782117c6108c3709b226fc5f28cbe8ccb26842468c9c8b7f021c14a89da85bf267c4ce89990a2e0b5c01c89a1091a0b7c18f886d10ad122647e885705eb27b464d42d7933226744cb89910e76170c41e886b0ae617a44cf87b50f661ec442d803d04962c7424b8b8d0b2e19944d0848d062e0c8419282d70e661cbc3d987b1171a1ed44cf8bd515aa265436d865d011617e43b98ac509110b5e16b82e50c021d9215ec999057a26944cd81fd0a922f1c4d042bd857a26844d28999133e0b9e4cd899d0072123418f886d10ae0b7e137899d0072123428b87b50e16325c19083251722283c5748b8518022ad215eccb9185e2e74538843717c62fac5fc8b1509aa18ec5da8a4718761464536899110d6265c4ce89a11a8a25bc425885108ce21c44d289991336300c4d184ad1b7232c43da87b3133e33341a28b1d19b222246778b891126324c4cb8999133626844c88cb10f6a267c58e8d8719722e74538843710962f8c5f58bf910a230bc2338871199a26741a28889162a135431d8bb5148e30ec28c8a6d19b233bc5c488930f6221ac2e1848d134a37946018db905be0af465c8b9d14e210dc4258be317f22144617846710e233344ce899f068a2224449899110d635144cd8b110b7e05bc4ca42bd98d604ec2028ac1102a12dc42d87850e360af433289110eca0b9c17a890e85bf2c5426a863b176a264443585c31a8a365c4d18b9d13262cac5888a550e8a221c43f8543150230dc26c89bf17ca31846d48dab11be238c47082df17cd324e47d840f0caa0e0c42d8b850b7e264c6358c4d13292e160bb817b195a2b2255bcaaf190a0462504c031062d25be4d28999133607f428b8a0906ae15245c789a090e726fc5f28d171a522274446852b116625bc6d88da1156215346288caf0dee208460b8c19130a08bc34888731a7128265ea8999133626744d0848d141200e413781f51802267c4cd899d007212345ea89a503fa145c649831f0ab221b45c78cab10ad282665c8c2f173a29c421b8be317d62fe458a84d50c762ed45238c3b0a3229b44c8886b132e26744d08d4517aa212c428846710e226944cc899b1806) (q (ReplayFast.packedGroup 6 0x2c5c1964389933e0c2c4e78191079e14d41ab819717ae234c13c8006865b12fc445430b879e145c193830305fa2e445c9816d04c5001e4cf89cf0932145c62c8b351906001c0de830a800f23744dc8019190a001c12a86c8861705b418e82030ac106461ab8bd5088a31341c1898b18b2320c18e41679342041408381670ac505960b28a7715ca064421642e18e762f5a132c21301a202d40b48997095a2c043b7899505c21ac44cc8517133e26844e7826485c3084c4cb80d102d202d44cc8919132a12b43b789a1133e0b065ea8b01139e09941c188bb04c6022c6418a6b119109961e78bd5088a12cc00082d11722098c64188c884c70c0c160898a84ab076c1c341c98a6a0d5c3da8b95133e0e0c2dd88bb0932273c0458c83155629ac18e8201029624d410c819512160e24409894b128613cc20289a081a3268c12a889f1336084c4d28549016a09bc058899504c6261c0e480d1133d095605a899b04de084c058899704aa1ad4132899b0a9226945d5899484cb098c4ca4255816a266c109899704ca26540b78261133103464b588f91966268205ac21302d2268c4cb899110ee170c068873b065a02d4207889f114226941ab87830bd2162c2c28655171a140c39784af0116095414682a90bee264c1e889990a2e1ffc0ab8bd70baa2f542eb85db132a0f9c3b486dd0616190c0888add06d21dcc4e7899e816b0cb44cb80d102d2084c4d082e1132e268c0b4899101a221dc3c1873b0b8617a42c589a10b0a084c5808357173a29c421b884b17c62fac5fc8851162a135431d8bb517ea1c7c42e832d185a30ec28c852d1a3a12b46dc876f0d0626545d8828503c220344cc8517016a1acc3588b8d180637945ca877d0ef2206c5b088fd0eee267c6668715186e361c48289010f761f0c168882109b2338c65b8a7b0dee2bc443e8cc1104e264c595888b16d620b452a86250a722f945c48c511a26345c4498d251a5234fc44e854d0a5631145588887144a1b041f540b5932e2c044d18995095a1dbc4c8873b13421cbc32e839d13260f4404384b906ae264c4ca876f17aa0eb405c80b515d231343c88c59133d12e607989cf133d0b8617086b50d662f1c4cc42e1932e264443b87830e76170c2f48b0106ae12b44cc85170e5e0b844d1839d0edd0b864c98b4305a21eac47e87bf0eee0aa44d1876f159a111428182550baa17642ed86670ed21b74170829d0ff912ce3418445172a2632257c94b12390a763f9829d0cc50fae2a08d8a873b265c4c888770f060aa4341873b0b8617a42c586270dbe1d6c2228b950ef223f45ed890512023102196c21313460cb4207889f134a0d5c2a48a7d13310cb64cb81691322034443b873b0b8617a44d08213095a2c042a487ab11fa1efc4cc81fd16f22f1a152c6550edd0a8650b834684cb15243968943134909764cb89430da21f5c15082a50da508de0b782370971034610989a301a2103c4cd889f134a15241ab8a7d133103460b487ab095a23f44d189a1133626540b789971322170c43b8213188a0f74068899b132e097435a858103fa266212ec997133627b44828901188a21fc1f5888702de26442e1887713320a245ba8265076209e43a2839d0bd103464c980bb051e0cb412e857d13c626944cf896b01a232ca196c993133615241d489a512862ef44cc85231686021c4cf832d129d117e4d28357171d0fae2a483eb134910be13c86d887d7250c5de83af0e8a17ea1ddcc8713250e7648087bf1362251c40842df933607f45db814b05bd0016002862e85cf06a44d042df816602dc573813b165d0b564d084dd098e2dec2ac4213994205a616a81690426267a160cae91899084e4ce83bd0072324418f4169933a0b5401c81691346227c25682130f6a23f44f68c9c8427267c4d1899702d2084c44f8b0105be267416a80390d66266416082e719222672173c31f062e325c43683250e56267401c89950cba1cbc554885b071a0b9c56a42f58b7e264a173c60d0db50b0665c8b9d14e210dc4258be317d62fe442889a3132e05a4109889f16020b7c616846710e233344ce899f068a22241608d4505aa00e43598c031332347413c873b106a18ec5da8a4717ea30ec605851914da33646778b8911260b9c18b845f1a12308468a8c371a52136444e89bf17ca223457d86871342268c44f899d0072267c684831708be0c84631863b176a2fd41a28ccd185a351448c8cb91a3a36e451682f509d21334142842b0e4a04f459042f5867a2db42a9813d05ea26521c6cc4b13250bd6460819e85cf267424689a0858305a44d1889f133a0b5401c84ad133e0b044cf8213132e05a44d1889f1602132427284e1133a0b5401c89990d66246451689a1091a0c5c1908b6d0aa604f421542c18f6a0b0417a88fc85ab05a4109899712861acc4c885c30e761b643cd89910b861cec43585ce854f305c60c822f845e2fca109c99902d2265c4a189a3113e084c3cc85230e5a1ad4173899d134212344cf82ed192a26442e1899b10d60b5425689a302d2227c4cb82130b26322c58788f317aa267c17389430f32254c39686b5129a361c4ce89a1091a0bb464a899110d626646f18cb9173a29c421b884b17c62fac5fc8851185e119c4388ccd068a222458a84d50c762ed45238c3b0a3229b466c8cef1712224c6018bf51816) (ReplayFast.packedGroup 6 0x2c3c65d8a4f171a247416a801118910c9645088a31322265c39d840f0baa0c94358872a85b718ec148c2f905210b561c18bff063a0a444c9429d82e205b418e423794de1bda109c99d042600e44cf8237077a0c7c24689a0846f267c109899d007226544e7829d0f6a28b44cb82371326266414a838c853b12b4244423782c6001c61c888515aa216c43682d48427265c0b184ad042623cc5ea89a3159a26844cf899d053a0bb447e89ed132226544e780070b861cec2ad82930646266416d81c50ef6267417689910e76170c149886b09ba17a41a98993007a0f1c14a8603046d0d4e4ce89910e76170c149833d0bd2293c01e8373078a2e8c2a9429182e20a4216dc73b11e62f543428445171a30e432e87730496154a149c62f1321084e4cb899f04260a72141c46b1b5109ee46c8daa8497264c56e869c842726440b1873b0b8626741768995139e268c00384ad109e1ec43d985730bd22e3401e824b092e165c2cc859b0c7a1964334891104f626741768bd5088a30e436d8993011626641ea82950ee603cc07a839b15ba084a13dc8fb097e1cac399831702de0a34154833d096e251c4a4890f05b617c40a9828303aa179c460827b05261b2c38c429d9322058c003883d144215544cb88830f661ec44c8886b133a12b439d825d0f062e3401e824b092e165c2d3864506a612bc34184450db62094414829c895f1ccc15486dc86a71ecc3d88b8d0e76220c25786db15aa0d4c39944af904a12ba31dc3650c75190610c806d044118ee2b68ae90cc918e604589da8c5f21e418b45a998421c1a2bdcc03150112be41487fc864b26444cb873b0b8626744d0848d107a288443587b3161e1ed44cf8a2d0f0609745278b8d0db600f4257808b062e10ac192813d15a22b742a944d98f0e1362140c1fd05161c0a12ecaa5132108de3e4855282c7268c003899b132a05bc0b1825d04de26641448237133624cc4b68280846f26944aa889f046e2d12140c99310ce221442d425d82c6266c4ca816f1346001c1408007132a058c4cc84ad04ba12e4650425d933607f4144899110ee05bc4d18993144215241338639132e09e405e80bf12ca25144d08ae9189a1d342b6857b04ba227c5e3425d800226444cb85c3144207f443b816f134616a44aa89d304b916a628b82d68af7170c43b8816850326944aa889f0f1e2d144d2899110ee265c3d185c30d6a274a130c5a90ecd058e4d18163134a227c0038955132e250c3cc423784c2099c35a89c082c7058c4ce899b132a05bc2a4828104de02c401c857b0aae08dc4d0460387623152140c163133615244ca816f13320a240fe863904ce265c13c828085ab267425688f3097e1ed418942819322170c4ce886b07620e6c2ee803d062612344d041639346001c140899d02c600e44ca800712da264c442899f10b621b425f831e850326944aa889f0f32250c4cb41639346001c14080071322268c0b18997113e25544a189390d721adc2f5416382c6265a140c9a512aa227c3cc8943132d058e4c885c31332266c0fe80071442264c4358995133a05bc4cf84ab016a058c0038991133e26544e78a2113320b541dd41638c7219041408cb5016609c401e88570f6a26844ce848d16162c0c0b142d59336001c4c88a21132626744ca816f133e02d44cc81fd10d602cc42b87b513422c2c5e8831d05aa31622f7c8851889176e60b8c190d861c3a2eccb9515260d1a2c9c877120a164a2ebc649101917564518c8e8b9f2fac53745938e962baa2a7c8670f56217a2a1c7ab110a218225cc99b0a9212e229cc88510b513a608480fc89bb21ac5f844c79562362c6d08d9d1b6236b40cbc6f1032d0c662a98318897f12344d044b983fa2e9a16ac35d06be2b244ce89a1091a0b5405b864d133d122e1758c588873106420f8433834e270c0d2442d88722ed21f5c63b17690f9e6768be487930b445c943bf8ac6272a1cec8c103490e262a48cbc869b269422d8b00865b103c1fa8b00845709bc0bb8c0c824b1bdc5378821024a08aa13ec997055e27a414f827c861726545d881e102c10b06482874b10f50aee1678c568427154c18d4007800e267a0cbc5010dde0f4c3b685270c061162003c007094e2652068c0d1134105a60e186a881a310cc4f3842c816b02dc4024007932e268c0688007134a227c58040079332268c0b480d1000e02d41098997133e0d5c4ca85171342273c1858c830576103c44f8196857712b4160876e84cb1d4c39741c9929620420cbcc5911ad059624584ff077e09dc2a74007816a084c4d1819704ca103c44f89a513420d5c29a89990a2e2654003899307a2029c043829513960df40ab82bb020a041c0b3813d02c906460b68bd0800f268c13288a1114603444cb8169042602d444f89a5081e26644ca8517039207845ce8a71086e212c5f18beb17f221442a48c2d08ce14d41ab8d87134237940cb8d971a3a12b46dc899f199a0f3c24c89cf032223dc5d8843913da24144808bb517ea1c7c61d85190a5a0c2c1c486b5147e2e342d78c030986342427e8c0b051a1d6c3a980070d8209d4572834d0792049444488df136218ac3618897184230dc26c8af119b228c45c48d151a5234f429588b3106e0f4c29384590c0620e43788db11b422ac42a68d3910ce218469286190c263444595892b17ca))) (q (q (ReplayFast.packedGroup 6 0x6ec0df85608257128411c89971342097c35a86b3127a2b3c095835f08461e9c23a425f8cfa1ce44258a05084626746508b45183616243f38afe847308e41fe89a0847319f425089970e720d5c49e884b079e26845028477133a20d43958589148605cc12f826d0472275428783b8909711d40c38c1a9073221439583e90d5e2c3a41ac9910b861722416c55d187d1e9e0c587a6905307845e6438d9326012c14a838c825304a40c1805a8fab1f544d84147828e2ab2413cb0f10c1209608f80628a1f143c5fe4821933214540a8821890271ce45c6872a901b2fd45618c668ffb120c33f462180461ff219dc9a30a2618820adc13302b60cea404c99302022d62402c9a3028e115421e412982520cba1c6c99307b60e32263cd1d18a22234570854d098d1ff60ae86c884f709ec6d447f380860d0c19a47d79326012c28b83bb010e29ac3c847a783060c72094c129063a062c02d47a38d661ce4395472d8f2e2964396478f84b61caa3c3c73b0e550a9622282a487830f04073466d8aa212c2265ccd910ea18ac660866d19aa26ec1a484ca8f0b04441b44745932221dc3a2477b80361de600c801d13711db667785d48ecf3054082476583522a145ad47078a8e1f8c4d244bf84f209bc38384be8e970bf462c4745897e1052392c2f7183d1c6e4ce82f1141118be4cf8ccd068a329222cc2fd0c5d0f4e1e984588e331cec39940fb80fa03ea387c5170ab213ea383c5c313211bf635a86b309dd0a7e14f89968def080440446f39296250c3ff46d3964207cc4db44d998061362368c5190a591b2e69c854c8d4f1cdc2b9469d95e2336214fc5c30e760a7a297c9990a2e080464045098a1214ba334c5171721199e4c888770b0a0972332c3df0f11198e67785ce8cb3266c0b78a4c8c9f0f7c26a8b2d14422c5a091cb4102462cfa326ccb707cd114630f883308a116e62dc87ac8c9334ac69e4645807e1a921f3c6f307ce3334413456584061592321c88510b518f65a983128acb266414a85648c732b9c350899314422642317c36313b11886009800f152d17c600b8013165d071e3d381c7164d05a60cc81688bcf228c357864e8a5b2174296446788ce14b22ecc85d10e1149e233887087a70f4c293450987a614222eacb891125174e5c48d168b9f2e2468a44bb89762f8a21bc43717c5146661e85188b4f2f3c5da459b8a46266216fc2df0ba5166615789668b2f29044f445898d6a236a2adcc53132514e62c48990897f2cf44c844b797422662257ca691321128e0cc8620893f0664563446b8d6a297a223c3f302e611fc4f74429880a19920b2c53502c900a60518028878b28a44c843ad888e268a131c7e91155084e02684a282f7013424f4119812a046205ac17b016905f6019810303ba00fc03141678b9e1bda0b1c6550bb1041e21489a0820b265c4cc899f132a126425589cf13460f1444f89a513422284451840f02c6084c6508263000e12b40b38655020e0dfc4f681050c7605940be83ad042617bc00343ad9326029c1ea8b96820b12b40b1821313460f1445188a1000e098c650899f132a273c0b3810713da266424c84ab113e26944d0840f0a6a04144d183c5113e26940b182131942284c4ca8263133224cc20784ad11462284003899f139e059c0838901120a19541bf84451342199425786b5147e130c3ad87530dfa0eb423544af93460f1444f89a5132a058c1098ca104c62664499840f095a228c4508007133e273c0b38107088a284c48089050caa0dfc4d08665143e23441d6875b0dfa2694207899f095e080c23544af881e262c62c831c820b264c05383d5020a03da235c9a50a2e13cc4a588130b8a01c44c58c5a875b32841d68c59015d059e3588c390d4e11aa083c445172a23da082c105020e29dc0b38ae508ca0342235c19908d512264c98103154d00165a08b3f000a046a1e2c4ad000e268c0b182130ede0f1424486b1132d122625680071346058c109876f0d0a0f144ca899f139e328413184891942029c2f789928913265c235cac71872022c4c9899907aa14121e2c6830d0a17621a9cbc91b550c964c8887704ba16145c64323808204442384263933e084c0b189a3000e12b44ca89cf0646267c3d58263132d0c8e4d286bd113e1e3c36384450edd098e4d08ca1132221dc39d85c304ba1e0c534858504c6103c4508655171a0e0c3de8c391332022c4c9865d0cca0f544c5894f01ea03cc395811101721e44192863b063d098e39d89a1159a32843b78a930bb22f545c683830f7a30e44cc808b1326098c32e83d516e61dcc07a824b0c762ba4088866506d20c7418fc2bf0f990b5613c826f0e55084e4cf899d1342123416a821300720c7c43683bd10ad084e16a8995133e126425589cf0426268c44f89971342103c0b18007132220f41918998864b2f54222877317fe092c1b4432393221cec2e1899d091a0bb41498323067e156c4d2886b04ba32ec430803d110a0c7c3018993072a03dc3ff811382262b9216ac995133e273c109899d1346265c4d0848d1142228c0b180070f6a23ac4cc82d500723254385831f064621b43d98b0f0a722e34563899311a618e216ac2131346227c4d2800702c6265420789a11332199447589971142228c4c8873b18260c943da899713222674246855b0b861cec4d2884f0f66) (ReplayFast.packedGroup 6 0x139c37e8411133e2ccc46c46fd96662a5418e83830f8a1bf42e2861912861d5c22287288dfb01cc1ee899b0d661f142e28943102a23b449c881f02ae1bf208cc993110a04643d5899d0e16154c03f89988233267c27284d709ce2aac4ca847f0f56318c08c893480eb266c35988f10f0d01ce03a80728dfb2a8c37e48db96f6268246cc08311b11bf64d4899281f7264c08080fa858f268c0ec81dd11820b1c37e46cd828a1b3246cc1790639235e4cc88c9932a05cc25081ac8823232420882b5134123262a28b45133910462728411133d065e6cb8d8d1b3a115c6d981969157145c53d48a3941a0cc22d8c5b10ddb295c47a441188221bb22f4c27904de17a2049c09300d60df2449cb0f17351a264cd826f0d11222e18e85a31107299c57a487b908226545d88bb9105121e63d58a78907326442e1886b0ae520d613c86b5047a1caa3eac587068d1f4e23f88dc82bf057c19c47a7879e1d7e1678b6c8dfb29d433946fb89aa21045dc8bcd0af51a466d8814d8de2053233dc6b10a05162e4c983d501761292282c69116f907de0fb858b14450d4e1a98da8897b264c0408504869f0d3c25e41eb9556267a0adcbc3178a26540f5815a8c1f022c30780f28a8726640a2875e891306a40778bbe85ff26943f786bc837f21bc3f78542835b077402184008307265c0c1840f0d860ff44d04183932e12240df818305de0c044ce87b510ce06b442b41bf934a1f8c2d741ad83060c04177899d132e20d439c82ff060a1f9c3f187e10fca22bc4cc838d11ae151c2618813035a06fa244c793133103b64d18993009612840a880f709120a54386851502b2040461480ed06d1060e0c189970cf6103c361467b830626944cb867b0fc616ba33dc7931331112e35282c5089519de1e7804300920d6453a40ed81021e9c07645b98bc22462269c66f12e111e64cc81510df509b63e987d4830721e40c18991132e1abc1368879132e266435986b5134215145e3426d90d625642c18b8d0f621aa20c5c67b0cee10542dc418383060e344cc4183830621e435a89a107fa0444250818b0fce0d5c4cb87390d5e1ac44cc826d133a11e423e867d0e1611d4587833f06860cf429d85470a66134c55484c3005e0a342ac814b0d9909b6433866f10ad062e43c86b513420ff408889970e721abc35886fd133224f42a285470a66062c3378b9f0cf6220a0c5c99d08f211f433e870b1072130c19f8343067a0a3428b86cd028a154c03f8c85043d058e2ae81628307060c0c58559111621ec4ce8111134211f4385833d06860fb40c18187031621e435a83fd132e1ce4261828d04da061c43c83ed132e1ac444989a110f2265c1fe85451279224e39c883884db09b459d488b871a266237ec9990a76144437e487b8306062c2ac83ed030e21e44d0887b11060e344cc488387fa130c4cb86af0d6206fc2a2893c90fb1f645f4487b8e72265a08bcb5d085503b608b80ed03ad05563258155065d21e633e88788b7326442dc85c890f3265c39c88790a8e1caa43cc9a107fa258a425c991109630a23c7c06d0f1d21ce024831c90e30d543a5485f810a208237cc33d0df121763f1836088f311e41a0870a90970f741ea83e8908f05141b4478f82e61e1646081d68eef0a5c28746f985860ce22f8c7b505de2afc42f4111822217c420789970d87269435985808a37146c5fe45f1822226944cc87930fc6265c2d7c9a50d66250c396458f9326092c3c244778a3a0b3c5b843b98e821caa12fc7410e6507964d181511559056e0f283688283010c3254135934a1acc583412b8d7a268a088c67d02221ed4177830113420ff44cb899d106a219c39c8999071a04ac35a86b30d5e1ac442b81bf06c2151c261412b86020ff4177899d10ce1ed442b872b146a1f9c3838a7c825304e40a085f0822319f425081351326012c1ed815b0256151c4cb873902521ad425b899913d6051428b838d010e03d44c88ad3012221ac1b481110f0504a609a899307b6012c0958547132e1ce425087870e621e3c4c8828d14fe30a40418128826b19f44d0812b0a8e30b42a28d450a66287429d8beb109a265c39c84a10e56162426186b30d5e1ac45d8828d0ea61d6c6f289991806145c3c98ccd1a12361c0df899d19720d1450282b5056e1fcc587883907d2347430c86010c262cac5a083df108210dc5dc8bf9105221445238527193e2224536862b19b233bc2e78d29113a229c1dc865506fe10d409a858f0fce097c2ac8857079a052c43685af0d990ee609585451a8a12844cb8a1d13421ce42a3872b0b1226643c98d870d66342426186af0d6206fc4ce8345199a32e46168beb051a2c3c1f4861916560f7c420843717f22ec45dc8829148e327c5368cd919de173c42688510a4e222431588391a3a34a444e88a70c022d043f982b7056a300c6f2875b0ea60ae423b86af06fe01245c684150772211a23bc13504be244c23b45af867e0c5223bc90311fd04d64cc85170b5e09b4213813506390ee6168877684db266428b80850ac22b4c0a28c8506d1097e65c899d1a8a2fac3f38b2910ae2c5c434856f01c61b04361857b103634f46338bbb15f633046578ab10c5e31444178ae11066362c4228da3138e22e40a686f908ae08e62f18dac837f19bc1f48b9f0c26161a095c12b07fa26820ddc9990406)) (q (ReplayFast.packedGroup 6 0x1d3443882b5134104de4cf87ab133a02ec4c980bd0756213c42983b307361ed40a1808b0b9a26640fe851709f629ac4a5874d159204dc18d82b91021050e4cf87ab133a26441d583b3073626840a187ab133a12344298503029e1ad43d887b3109e05dc4cc827f132e2d2433d8b8f09e209ac28889f509fe22a20a1c74d056a21c209bcaab133204dc0a182d30aa504de3e3821d026e32142a9414f8d6a252c49284f0818f031c5bf402b90a6213c3dc87b30f621d3c3d5899d07560ecc1cd87b5133226840e489a10f661ec43a7881913261eac3da814f11d6063c4ce83ab133e227c4d182b108b626641d1839b01621d344c889970b6a1474015418f8822265a0a7c8530f661ec40ff843d0f621ecc2d987b507561eac4ce899f0e9e26841b589990a4607fc42787b90f661ec440c89930b320e8c1cd83b9016202fc51386270c4a1d340fd83a5161e053c2da8996829f00ac4a9894d12ee053c1f6818e829f053c0a589948b672644058899b0cfa204c4cb443d92722d244cb41c98ffe07244cb82b9057602c44c88959091a2bba15dc99b0cfa204a0a7c7c7027e265c5a48b388057267c4ce89a302920aec0a782cf124216cc21e802b14e9063e0c788fa86d70ad43a541ff9332214c3dc87b30f621d3c40c8993133e1eac4ce83ab074607fc291891f06d61ecc3d880b1133619f4409899686d726441dc80bf0fa61d340fd83a5161e200c3f8808b06ee2aac1b5899483ff1ecc3d8881f1332214c3d987b10e9e0ee40ff894b07560ecc4cb8a410f3a145c27d481f932202c44cd867d1026265a1dcc99b0cfa17841dc48198176266c33e8813132d16663d887b311d220642cc88e90e9e1ec43d983ab076626644cb8a7d0c4520664c980bb1336204c4cb46239026266a2ccc7b10f6616645a489968b3326642cc88e90e9e267c3d5899d0f720eac42788530c461ce44cb46238e56290c3998a270bee140c58783a50fa61d322ccc99b0f721d3c40c81fd016226444278a270c46239c1d588530766246427d894b0b31206605f88e7133e1eac4ce83ab10a60e8c3ce85230fa61d340fd83a5161e200c3f8808b06ee2aac1b589948e9f1ec43d98845017e02f43a788a513411d3e3a7884f0f7202f405f88190f62214c42389a3016202ec4c98991144e189431380bd017e103c4cf895312aa25344cc89770a46207c1ff89a0903f23ec2ca881f0d72265a423c7b10f66103c4d08ae90f3a2d244cb4845933619f4409899690770d0c490481f933202fc2ca8803132a022c1448a6b0e9a07ec5bf474f8162264442787b9144e02ec4c986250c4e02f405f8819081e214c47289a1114a2ba44d189151226207c323874f0e02265a40fc7b10f661e745a489969033269440c899b017e02f457489a090331ec43d9867d1032204c4cb4819934a02fc05e8ae913411f4e16486e713411ee63dc899b0f661ec433e8813132d0db62a9833686d70dac1b6899905122a1a19bc99f066e273c19c47b9816226442e189968f5f1cb44d2474f8e9e1ee23c7c99f0f6a1ff44ff4779933622bc40946359076220431a445787fa258a130c445068e2e542c3421b9b2e363422b8d9d1b6630120bdc6dd04c205ea037c09500de086a3abc0430af11d464c983d500961f2237ec7af088a24aa376c7d90bdd18864cd873b171a1caa2f6c40103a6010c4234225812a01bc112405183a601442304521898628fc25a44c98dda23da263c9f10399112e4cf84a70096228c5a3441193361acc550881285630b2c15842d7934a0d5c16b42c593461034162859c872719f44d34017802e00442ac851706ed0a4e1ee83d110b108e64d1844b06d108d637d8c6682f331dc0cb884504721bba0aec8b3098d051e4d183690d4a051a099cd3b15c104460a281d3022a088a03ac075132d043e385829281db1ecc09f815305462c3203ac99f132a1f8c03a80ed0a8e266c35985451286057203ac0ed0a8a24a403a87b510a901d6494807501da08d427284d70a8e1514299853b02e6266c35988550eea216c4ce886d090600e418a88f106821e8c16a8999189e24bc03f8387155501d607684a102e608d403a854713361acc26b84e70a8a14cc29d8a1d0fde043c4d18943022217c40ae85ed133204cc386815102f22664250804b052a08643c7852082f3264c55c885b133a1e042418039067e313c22789a082bb24e44768854821f1fbc619899a81db151c4cd810f01da255444f8a6481db043c1ee8885132608d42088a1d01da05e454a40ed81da2662087c393046a01d427284d709ce14cc29d854709921284177803909060f740b9899b02ba043c3f982790e722a0c0778c4f1182077c1c386c9133113261c689988727267411a80750a8e139426b84e710ce0f744cd810f04f21ce4264899b0e7209e40b983930ef22682264c9a102e61f4a1c9c3dd13320ae431086c906d20e4c3f18943103105760ae81331415043e250817313361acc39788d7051a2664310810f08570da46428c7c821f0764087423580ea264415c81198fc608d203ac99f00ea21ac4c887e315be24da03ac7e300e9043e0a281d281a311143c340758a8a216c4cf875110ae151c2648a1d1342034423f842b021e01d44c88119143a151c2a2899f10ae1d444d0807513221324068847f0856043c46d885b13361acc20884e509ae) (ReplayFast.packedGroup 6 0x108c0278c5913461a841d28b0f08fe1322108c7530e6506364cc81510e0904e604b80b1194212344ce4097812e265c4d287e30b5e013c4d1409784b6094c0c683210162096c12b8253015a08441268559142208a44cf8139012e266410c899506e20dbc03f836c864313c427d859b132e1f8c12d8253153e227c2ba89a2845326644628994831b02c44cb80a51326096c4cf8253015a02a4108818d110a07fc1f48b0f074a1f6a0c6c25b04ae02c44cc84c50fce328426084ff09fa267c12980ad042209342ac818d04521c2c21388c5132908a64cc855300fe087c1148095147a146c1ec832106f113164cb894b0162096c12b899f04a602b40548211049a206439c8999103a2d1426286b3132a1f6c0c688c5029604fc21382210dca3074385481d94fa266240cc99f1032329a108c99d168a269410885171331206609d842718b5063609c818c8e530a341448728902b2ec44ca8991162a2954071449b880e126a409c4ad066919864cd867d0cc1200e1b488c1006607d23ffc85f1331167e4c789a284e709cc13444b79332052c25b457782a6052c18e8383115e0d1c2bb859e8ffb266c33e839e8fef302c6014003984e000a348cda1116a1a4217dc3df09aa2cac17d8b148fe719bc42c47db95d20c742ac87d5856a31622bac5130ae9194609f865117dd1f4e2a4899b0e762e345eb443f9b2e10fc6cc40038e2a26640018bad06d11f1e547899e85bb228416e47b98f561e8a3d3c437097621046548bae846b02b4017823483a726540e989cf03a9188e4cd867d0f461ec43d986228f4719f426445958f4e16543d187b309911e9e45087b111f91e8e2ca865511f51e1e4cd86b5188e1caa3b8cca1199a32e45cc474f8fde18e23a5c7b10f663172396c0890ee224822b8c6b50d6615c2380c9971286170c36c454f8fb2153a24dc48305de126a2e5c1dd007e040c01985cb00c51bf63ca867e88d30c741ff84688df7076409e81aa8df3267c1ed82cf168d1aee26a887b173a292c2bd46a7932a05c414a80450ee505264d1851507ea0522346ca3906d101ae03589348c7325540bb8a410f39183e4c98517010e0a540ab80f501260da22f8c6b30e7619720a1c99110d61cec2e181430f0517be3f586de8acf159c1e285ed807a26722e6c5171232171c4d245b98a2e1b222d9c13d03b210ca2ccc9a514ba2c022c7c9a50ba21af2294c20104061e52292c03101dd148e1fe89a0897712ec5e1843714e22e744fb8bc4892f267401e84968a4317b44ca44dd8cde1f5225fc6290b1d11de3ec84dc88b314944c8443d8a521bea11ac011110507de294823483e307c40fb443190ce12fa208c7d90bdd0ed62a483b4813f027c4c843b983321bf20d6c1ad13290ede253847687471be44cf439f8f46266a094c3010be1003e007812887371e1c4cd439785de1ff21b5c7f3133d0c163a6863885bb1f6c54942d98fba30ca169c521133501ce050807280f30d7c10380a900f10b06146860e85630c0c4bc427f860a2cca135c94105810876205845883ff1f7c61c41c7836e071a0c7c99b03fa09aa0bbcb091349007600e801902b5009e013899d05da267a02fc039118500ee1468218804f26541cf83b1004e264c043829501e6012c4cf402780760ebc0bb803b132a0ebc1d8818f133e017c17e8303004e0c744ca889f134210a43618996831f266c0b78b7482ef2f1c4d040eb88522682072c87f02ed002644389150011027e31286a68133244c4984027804e07fc3da805f007626541d783a7076202143e285c50132017c1cf86830d0a171c1c1889f0dda12cc16886690d86265a04cc4c901320a2413488bd04f226444cb85ad0f7e046204cc89f099223cc16c8905122a2b6c3f1887f132e1acc04c409b91820c9c2f6409991a205da013c7e3004e166c28b8135132d009e0ff87b5132a017c44f816f17aa05b4479899f13162b6c43f87e30dda0e9c1cf802705fa0264042851d01d62b6a04cc915095a132448282d913e22e4c168832901321acc4cb4099932a234c25a81cd0ea6054c2fd89b1031e1fda02fc9951346054428e899f0876268201dc03b0606267a01dc03b05fa267a01dc99507620b4c1d383af043a07fc0fd899b132e1ad44ca87b50076017c18e8431074a027c04d80990402039410083a500be10c44ca86850b8e09fa072c83511a61e1c3d189910562039444f8793133d0ac64ca85c704fd00ee3da81fb13360e9c1d7821d05620e0c1d88397132e080c01d845b0d850b4e4c98295010e1aea072c8f311ea12b44f68b6f103a068201dc99b0d6a1a1441a85210f0e03944c8803b007210d44ce861315b50ac60fd899b074e0ebc10e89970d6a0e5c1d887b5063a10c41588685106a14843c380e5132200ec01c8435133a184c56d42b184020e944cd89950b8e09fe2d78793133d08761db89a483ff0c044cf41c98b8e16e20c7c2dd127105de3808c6e829f0ce4029832e805700ac4cb4137933a00dc41d402b826e26944c8802b0756213c429839b0f6a202c5bc85c312860aac40a87ab0f662be44ce831b133e2d2458783430f7a2f7c3968a611046268c4d0800719222e0c3d3868d047104de4cc87b10f6604dc4cd89910756213c42983b3132e170c5c6873b0f061bcc0a1cc09123904de4c881370b86265a09bc99f0f56267409b8b0f074a))))) (q (q (q (ReplayFast.packedGroup 6 0x82c60b8ac2804715ec633899903fa30b2010c99f0042008c20944d98fce0d5c42b40e781ce1d5439644cb83fa1962244c53d0eed11f64aa87dd1271105e60389908113039c0448488876b265c35983b501c90cee4d184a706750df66078c24812b1eac098406d80da02541be4413879e031a202c4130f1d0ffe01289a087f321ac1d8c5c30be50db63da86f8821b21b43f1885a81a70434069822284831ab412043118fc62732182c3e910d61ecc20a885a850f1f9c58840b18fc621ac42d402b816200aa108c7350421097e2cd85170f41096e0a281d903a5075e2af89a4834f00944d04115808607740eb4037806e07740d1410d821a04540d342579332054441082190b361e72126c6391349013e6668af119b221d4518862b0b9e34a444e88a7116634f457d8ab11b4236c437885010a1231dc3778dad1b3a362c5708d39009e3492120c73b09fd07264ca84a708c105064cf8553094e050434641a189560a1a027ccc1009d04c642c8a5310ad04be43787f2825b2fac26c412b8432088403688c0813b25743ad89150f3d019e25689de809f18bc6884025809e019c01289a5080610143a686a115ce26445108992804b019c01280a9017a02cc4c88a21132500960278025017e22944d18ae900ce103c3a78996804b019c02787ef004a019c3f7804f110a2d44448809d074a0fe4202858f1345027602780670fde02741824025932602dc4528ae91346009435e409d88060fdc0954067813a096c129812d00ce04bc3598996825f26945c78517133104b6027809d025a100c202874d0d4226440978ae906fe096c12981310f622e344cb413194322ca427a8517133104be36286c70bd504b604e89a50d66265a012c6c70d8a1c9c02780b707fe2c3c4cf83db0049031e4cf82ed06d9027604e80bf009e02f457480b101ca269204ec12f1326013c207824d1332021c04e86830d0a17340638ae7026204b453d899e813b04bc4c98999010e02dc02780b315d226941ff840f049a267c1ed80250f6602744cc8087081e04c409683770b361afa04ec7b115ce0e940e480c6804b02cc12b824d07f612b422e8461013a2b9c012812d065d04be097899d009e06844d284051432096c1298311091a04bc4ce804f0342269420184050d4226444358cb912ea210421b800b15ce2cac43d8bfb10a2096c12b8253048226545d8881517ee1c7c2ec83b10cfa097c4cc8517171e1f9c58886010f06265a1d8cccd133e264452a8b15134a0fd46cb83fd1b7237946a28d1d173a149453986bb03c22fac20b851909b2361c6d48a6d1a12132a188c9a50ab213d428b8998825f013c0d089a50806101435089911432096c12987ab165213d428b8998804b04bc012831c8343013c207899701ca02b40548ae90d8500165d6800481cb265c3f18943028502ee2bb8560812f2eb43a18714809f0904129825704b6025c3da84ef133a013c4c980a50176265c4c8873b10d62acc0b485c310ae09743f387e1007a13c44a5893d0341013e27780970622267c02783b1132e267417782ed113e1ed433e86e90ec6002435985c10ea60fa43f180e487630c44277899d012e267c3da82ed076208ac5598990876313bc4ce8311012e267c3da82ed05d61a845598990809f025c3da831109de26744cf82ed1346013c55989908623267c12b824109de2674129825b012e0ec428d89910152168c60682ef0cfa1ed42b3847d134613244cc89ed159e1f9c42b886d141a00e41888427118a26522b3ca7d1331146e3da8ad914fa26621d8c3b1012d13be04b83b109dd13fe2de83c489f7264c01f8bc089df096c1298b4519420d844cc44c592121ee2260c5c7152111f64d2825b04a6013c289899115b213ba22cc8ad08b617444b04379828a2fb21b8c47d094211d21b7c56708b10c864ca81dd0ead08a62db87f0812f025c4cc41a18f3604fc4c4848d034104e658786a8812f094c12b8139049a090404b89930e0602cc05b825b10ba32844cf899d0fb610a44ca40978272025c12d825704a6090411480bf13320c844cb899503221d344c88995032218ec59b870f06e2108c1b743719436267438986e686df21c44cf431f91820ace159831e8643096c4cc822904a62f1a114c999012e264412d886b04a6217458888570f661ec4114899104a6096c42e8b1110d618043c189968453265c39d8839171a1ccc2fc86db15a9035615980d482ef269444f81768273269409c86b3132d04e64d28097132221ac3f183210056218411489930272095c120836f1322269459b848d034200f412e899686df26744cb89910cce0d343c185f9142d0c8604b89a5132204e459b886b04ae09045a2899d091a068401e825d132d08a604b8991134a04e459b886b04ae090405d8b45133a12340d0803d04ba265a09cc9a50fc604e44c989950df2268c2d789968273025c12d89a5133e04e401589910e8219f41148a9b0e6508a64c889a5133221ac3f1886110fe1d043a987230bde184c4ca86e303061e4c22d86e90ec617ec3ce413993221d044d287e310d62acc42d888710fe04e44ce867d0f661ec44cc85e1132a1ccc1cb87930ea617bc44f87af15e624fc49d85fb12ee1daa0c5c9130bf504e64c887e310d6216c3a087d10cd6062c3008732812f025c12d825313da267c09c87e70fc61f843f284f1088a) (q (ReplayFast.packedGroup 6 0x136c5fd8467193e291a281c86f0b8e218430283f8890f30bc5d884bb165a07cc1ef846710f6327c5fd8a46805f007465c87ab090e007465c890911ee1afc32f88f50992268445689dd1346161c617899b176212ec4ca85b70a062664276808b03ae14740a884671632086464f81fb05f200bc3624587868e161c4cf82ed0bdd16fe1e885be8d8b22c443d4487803a32e448484c91346007465c8b45121223dc47a88ad0d8a12b402684868d8b161c52e4487933e0bb424346bf803a32e44cf84c50f560e4c2078c108d7b114c15389268d77119c17c8c9e8d4f327c233469392121a463d588f485f32fec523418582de09bc0528a330e6500be017818505f22dca327c933134913ae1ef884086ab0d5449141ef97f62fdc38f401d803a30b429384ed176212ea00ec1ef14e210dc005899717d62fe442885d9148e10b45d88bb9179a266400e84ea8877054421d44eb89d6309200ecc27003a1a8c04b4525856e1c2a276c00b10a22fac5fc44eb9806303a26dc00b17f62142267c48d0df507be0f78841086e002c5f58bf910a2176443d8a468503267c1ef8b2b132a012c1ed852500b507be26d84eb09b62e7433e84d5162e1d042c4899f099e07bc13783df1656266414089950c9e13b2275c7a709d513b602084b70ab113ae61781f30a4d136e5f5884d132e26944cf84cf07be2cac052826f132a2ec451984bb17f221442938c2f133203dc31c89a283e7002c0f98850899f05bc4ca41ef83de210421b800b099e0bc40068c2d046a2652267c52710a207ce5f58bf883df0bc41ef8b2b06a226520f6c1f303da07bc1c844c78b36223a049c99300fa024c07a4045808a0da225ec27904de1caa248c153132a2664144856087c721bc09841cd93260f54248406788ba12b44ca81cd13e2019a187c4291315045e2a9830f022d0a665588d8b1b4622d40bc41a185320f8c0d044919326012c25e446992061daa1a7c499069d05e64d08d871b16271c378850102f20f4a22dc83116450eee6d188b9032d05fe0bf846886c3264c02583ba852f13fc1b4423781ce04f4461405f84f204fc349805e807f266404382950a8613fc2b1803f06d1075e14682891259070e207889f03ad04963f18360820723b43a540f7932a129c0a8851b052a012c2634005977608dc5b1800480a7269422d8580808b014c02c80f6805706c40314023933213ac01187931329008e4d081c3162e13544208437001626645f58bf910a200ac0fe899b132e30b41008203180626446a284e709da136c26786b50f6a008c27384eb0f1e2652011cdb90f561ecc3d882bb133a32e46668b9d00460fac1a28039078612342938d091392291c44487e312860b643158d11193e347469281030fb6173c694889d111a2bec34380451656265414281710092206c62785b3024a2b542dd89690eca022c0ef8aab0e1223040518386824b26540f08bb1133a00e4616899b0e56234c541850f03e6077c69c812515c232bc30f882f106636346d188b90392065a051c2970a1d011655783db01461c2402243c3878609dc24841c3932a1a4427684eb0f6a1a9c4cb873b0d761ad401589970f6a1eac4ce86910d7a1fe43de838303861eac4ce873b0f6a08d439783511326183418246bd93320e0c10087db13411aee56a8c1313311a9e4cd8207040a1eac4cb899d046a1a9c18e451b932a012c253851a8d4f316415c81188d231ad44cc81fd01ca266a346c4a7090d19ae3ee880a805713ac3d5899d0cd6081c102802b0d1a004401889948d1b19ac10282070f5626743da87db134119ae3d5899d0d6a1ed433589950562266410082030fb62682345c9a305961672335c0e5133500c618e803111151916177818706e118e64d286c314b22f7a2f7c4ad009a121a2f0c8ed10ad040e6668102826b26943ee813488c3131c23040d981b21cec4cb428b999a267c0e98889186a29b2081caf119b228c2078cab10d2103664d2899b04f2036408189a5133207f428b808701e202dc0598995096e082c4cf41038d16265206cc9a5133212e45104041814a266414581fd1156021c28b83db0586036427f804106d100fe01f80fe8083040c02080fe890f267c1e784868ba31054430452589aa2c541ef85251655096e4ca816f04b517362cd84d70f3911564c9845308aa158c1e880fd14fe19122dec7b5004e2aca2c7c025134115d634286a886f30de44cc40c5933201fc062821e8a1f12ac28744ff933201fc036821e89df096c4ca4111932a04444cc42bf802e2352114c9970d621b5a0e9c875199a3362011c1d316560f7c1f582850045074e0e98b2d07be0fac142802283a7074c58b84d507d60a14011420b863a156463241d38b7a10b427f8c27133207f46168c6717d610b41428bf50416267c35a81fd13f6265c4ca84d5162a163c14a899b0e7615d40e98a01118213bc15f8001073611145ab822914f516f62168022802f0f6c04382c9002d163e0ba839a8aef13543c441c982a207222bac3df165a135458b81fd0402080c35a898b0b462674397861910f1036e06d80fc8acf1ad44fe872e8abf14d429e89ae8837106c21084328a4b040403e80fe8a3726540a88a8a89ff266460181fd17d630b440644f583fa1cba278c7d9159501164ca80450d4e0a54043898289df23544cc441397722f32105c9991806) (ReplayFast.packedGroup 6 0x302460d86d88d2f21ac4c98293133a120c39d85c3007a01341f486e303b20f8434b899e8dc70a3402685e5133d1b6611d85f287c3264c146807d18520f8436bcadd10711b4643589930526112c4ce46c790d6264c14989930896267201ec039007a105a225c99f059e112a362c2470be5036e06580da8aa3084c2a884968cdb05d433646bf97aa19b60b7839a8be719b424b45ad933e0b3c1ed844a821321bc146804d0b5a17cc2fe899302121af605280fc8bcb05cc2f241cb933e262c0e546bb85da267a355cc2f0b1e30b2353c4450e42285a34dc02518351a4e3a085830be519c63f18938808b1f24022466186a6057232fc10907f110de3318a2f086d18ce605837081e3229c57d80f08c631534078445b9a2220c422d8d3f0a9a14ac078462d998633346388cd51a220fac695889d0a5634f469f87591a3a349230ecc2d132a07842168c7f0fee0dc2048c47f0b6501ae048806a8bdf077402180628bdb0a744ca45d5933e0c043e343b18e760ec215dc3fd0575174e4c9828f16c9173e4cc85530a1628f2139c53704e50efe4c983d1077d09061208990878b264436c879b12b60f122dbc5130ebd169e34d899d068a267a1a4c349133d0f7e2b183de84cb1cdc1324591933a0da42a984bb877a12ea2c6c4370ac7333466a40a1932602040258563014218ca2c3c1b7063915ee276857b0a8e1c1c2d789968af715ec27689970d6a07f431c457b932a15ec207812515be258a2bdc9970d860ff4092899515be258a292c99d067a1492285c07f0a1608c410f4519933a0cf415b83168a0f269428b82d689db268c28e843b132911d62a383fd08e90ce64cf833f07960ce226ec6b503fa16044cb433390da0ef442b41cb895a072c19944db8b2217b217cc2f90b4e2ec42bb44d5918220941b444d384f20b9a230c46113290dc65f58371180631e2265c48d0ec903360668062898f141c2888a3c897700d449044ab93262cac52a83f0895307845e644938c3e18b44d0440983c231e21c5c409059628521c2c8c1070a0e2c51d44918cde0f8a247c86b1095073e3a081ce89130bec52344878a8a0fa2233c04b092510ee21d89a285d70bac2d38bb10cc910f600582fb10a2291c353418d831a268a21bccf10b9d0fae67885d287bf33c42ea41d395e2074a1dccaf119b50eb653681d28727308c28c43719846319a1aac4bb17f50c3621b8bf885f710dc5fd400b886e002a17cc4d50fe90bc626a884085d70f7c3fa42dd82de200a096c43d0259045e186811685770bbc1b841438286265a156c5a30fb50a1e28b84c6850b081c248428188fe123a130c4cb133508d6255848883e70bac3ea410d877a04320f7c357050d07160fe8786836f0bc411a419996ee26920c2c7a905b9038e0db83b8801f0604007401d81c6007458b84d5108210dc1f584db050a07bc2bd86d0803b26540c2801f134a007465c899903fa242433e87ab133e163c45e85470b620e4c2078792830b038c58b84d510f630b40718b1709aa210421b818481c7007c4d280e30332163c2a3899903fa22f44ca419981c6007c4ca8199133224cc4d24199803a007c0718cb910de1eac42b87e7026206644d2899f0081066600e899519722cac1ef87ab133e26640cc8393098a103c3c94199908210dc1f584db050a07bc2bd86d081c7007c4d2801d1972038c6168185176212ea0c2c4db0d75038e0c2842d0e7621ec1ef8b2b0332038c33081c50d5e1c8430a8619025e214c26e82ad02420e4a0e2c67d0985066643d83df16561984358873b03321abc30c84d2833319f42614185965a0f7c43d41218a8a1c92071c199038a0aea04bc8c10801007e4cc801f113e103c4ca8793133d007e4cc8097003e30bc5d884bb01c62cac1ef887b09b62fec2338c9f148d038e4cd89950512061c6178bb1097607cc052846717d6327c5fc8a4710f6267c1778280812f007c04b89950306267a04bc01f176212ec4ca801d197210b428184db090e025c5d884bb085a2fec26d80e31332121c281801d19721a14341842d0242265449986c28243130458b84d5050a15ea071c6d1148d025e4cc802f0da2025c1ef84d505f62cb45958b170e76061430c8879077a0bdc2a583550185025e142857a805f10b45d884bb05f1007e5d884bb005e2c5c26a887b09b616345d884bb005e2c5c26a887b09b616dc276801d1972242433e865f0e721acc5d884bb005e2c5c26a887b09b6265400f861d01c62cb404b88ad0e660be430a86190a5a098428c84bd0b0e0ef435589951332227c4d18151180619f448487ab0952227c4d189a1081e1af41d640978cfa1a4a00fc02f162e2ec44ca89931656038c5a08b3f003e18c4090802f176212ec58b84d510f6136c4cc8c0305f2025c29685191842302c5f58bf48b6f07bc296857b0a31163614281ef0a5a15ec28c45878f5619c2276cbb1097600bc58b84d510f62fec26d8c2f08ce327c523402f976212ec4ca802f0d6613b44cd8c2f08ce327c17c887b07be2cac0b78586805f00bc2818995005e09bc0b7848713422cdc5f745878d66266c052826f1465140e5d884bb085a136c6168467193e0be2260c7ab0981121e5d884bb085a2fec26d8c2f08ce327c523402f976212ec017867d185e161c00e8cb9005e19f424387ab0d0219e43a3858d0a05161e59583df10f6))) (q (q (ReplayFast.packedGroup 6 0x8ec44940318b1e014c02d830510d6170c02685c113321ac41448495112617fc349401188520ab40088030821329c4005835510a2347424485d9111218ac44b88a7116605346d88da115622bec69e8d290cc62e6404b86650aee2cac0208b14812f31fc1c940138b4600340098559132a1ed44cc8203010a009c49a8855190a0f741bb8157064e0ca404b405b8d5e1a0c38c405380a6042401286b3134a266435886af0d6a0a34026899f094205cc3b9832100b604244cf8053004a1acc4d286b10d5e12440ea89a080b7145c097835706020f3c27f805a825f013409787ad07ba184c3f3860e83ab0c042a2845680a72674084899f05de009435989a50d5e0a3439d804d13420ff41cb81730a8a0c143098052821300940ea81090d66269435886af0d6a1cec4cf81cd0bfa184c58783f910d608ec2e841d583aa267a124c99d091a266409b831506d2091619f83410d99075601286af0d622c3c4cc83050d5221ac309823b071a09720e6c999132612dc3eb410993320424026828d0242267a095c999063a0a740a5812b03a905ee4c98791039a0c72084c02513461ac435781090caa11dc11d824502f60b942784109804a1c8435886af0212091411d88f305c611dc0bd4109804a1ac43578477004a2e3400083e30d662694146804d021105ee39d824902f60aa41fc424990d609221ffc40508e10f8e01286b10d5e2c3c435813087c31f0c12e43b9860219fa187c1cd061d069e3b9836905661e420aac1630aba285a033c1a70e5501164c984ad00ce0554325814500890eae3d583e28473201411c43a79a4a34e4318439d9b6233046d080f312f90e4e6018c0b01960e4a1cac69d086d0bde66080f2858f31fc319429b965a1854595421382ea05bc39540f1999a330c63883df19aa0fac694889d16ce03c20f7c9a30a3a10ea0e5c5e706e504860a884a708c104264c983d1133214bc3c889ac80fb264c03e8add01e903f611d86c481e70ee42c640e190ee0ec206dc9a514ba16ba068c7eb0b5d032e5f58c78801f003c156402581961eac0124053933e264c1ed82f70f8d0096065886b0b86013408480250fce036c594885707ba184c1d58993058211ec0294025819621ac01285fd0c26181c3c1899915b611ec06889a4804b19b4065886b051a1cec0268993052604844d0886b13260a4c026828d01e6009412485c30196042425885ab0ed21cec07e82e501c104864d2863917be1b0c56d89a30b3620ac20783e1058e18fa07ec86b13260a4c2ad866d10c21f643f087e5082a11141d2839b07fe03f43e4812103962b32090c9a30c7e144c1fa82c681e7032c43582490b86042425885ab0ed2264c149873b009a216417280e0804b2684012886b13260a4c026828d0196170c084866d0e7603cc1f085d481e711fc1fe854510d6264c149855b10c210541d286fd133d0096065886b0b8604244c98293051a013465086a9074a1a0c1cd870713420ff423f802501e6020c37e899e82131cec11f858502120e6a070c9990dba0bd41548838819721ac06587e701c217f4309860715da0ec411d81ef00a503862f280cb0fce1cec2e1899d007a21ac41e8b29072a0e9c4d2880b0c79036e3f3886081972674435873b009a048406d85fd0c26181c1d88783133211ec11d80cb077a038410987b50d7e014c4498ad513ae267c1d2858900e20ab44d04213877a21ac42c40db8bca1cec2e1804d051a048406d8417047621ac12484b10b4a0a6c24b85a1132626741ce873b0b860134146812101b6105c11d886b049212c42d2829b0426125a1cec7a313460a4c22542138306267a090c73b0b86267401e886b04920a3402686bf024217f4309860707621e0c4cc847b0476014c06887b50f622b545878621133e084c1d2858f15ee07242d289a30536195424b8b130d2e2682090c6bf10d60a3439d804d13261794149865f133a0e7409082ed133d04864c9812110d60924146804d02d21b1c41e89a30fc211141cd84c90b42097420286bc873b21ac4c982930d7e1cec2e1899d007a0a3402684e90522156c2bc8bd7076619f43e4839d134115e64c9886b0492170c39d88bf12460e6c60d8417047e17ca274c86b1326048414986bf0e76170c4ce803d051a01340b486c707d220f44d183e10fc211141cd84c913da1d544608579095a2b3435489a10476009412e84e907f1197e4d286390b022f7c3f189a3081e166c4d088610c7e19d432f4697850a0ab2068c86b10b2218449987e101a1197e1f088c08bcb21ac124804d048a12c42d2829b0bca26844c9899f07b60a3439d84970d3626b44cc45e59326267c1ed886b04ba0bd44cc45a184761a642f9440590d61cec32f825c873b2674246875506260ad418e813b073904864ce848302e61cec2e1803d10d60a3402681210bfa184c30383b10f06266423d823b0b42268c31c85e50f6a1a5c49988f90736101434780850156080c3e2807701be24ba34bc9990476268c31c85e5162226844d1863907fa1e3c3838ad507351796435885910c224cc20a86830735092612482470761048609087b513262674241873b0b8600f4146804d0bca264c1ed899e8bcb17940ec82f70ec11796146804d0bca267a202c54508090bde03e8c290dae03d2090c993133a21ac2e1873b0da2268c31c869705ee151409088bf082e) (ReplayFast.packedGroup 6 0x37c06d835702ea26644c88039091a1dec26781a902ca313c0ef899f079e06e611a85b9070e0e120bcc8bb0c0e2332096c991133a0ef401c8027046d037e4d18005009a26640138154811326441de8039091a30340578088800b001400480df0d66170433e804f0c261d6c44f846901f71f8c248885a81bf26644d089a30a3a10ec4cf40058fc60012027c6b304210016027899101f600144d0889f0502267c3598009097a16bc5a2899909ca1384273899d11a600e40f988c3027e037c2f683b50ac22d2c1d840df8d6612f444f8281168a267401c88c3027a04fc2d789990852234c27385cd133e1dec06f82a30026054c292890c81bf267c00480de81f7268434186850b8e00140278009133e05d44c880de81e7077417340df9332227c35985cd0b5e2d141d884e509ce10a44ce88cd0072133c246877b00261494215404f933e26644d1851d08762682004c7e31326013400483d1009e264417a8998809f264c1e8804d0d66009439d842507262662004c00901a226441fc89988013013c4c980090d6603cc44f858109ce2542004c6b300121ce433e80df004a1cca06fc405009a264406f8998801301343598009004a268c02789930d661cec21283d107262662027c6b3004a1cec0e6899306e216b44ce40099342264407d804d009e002207dc9a313260db407d83dd10a903ee4d1899306da112c51a899c8033006400d834881e700144c8804d01be2662027c9a31326029c3598943065a147c33a804f053a260422a81c10372167a027c99307a2029c041855b077e07044e240099326013405383d101f6268c35989430a3e0cb433a88c10c7e0a34466865b100a267a002c6b313420014027899f133207bc004889f01e60fb423485c10ea6184c248885a81e726844cf899903de00246018ccd1a8a34743598db91b0e2c5c178804d173a07840b7817504260f8c1da82f9185a2344394873d16820a6c3098489193e10f45d88121025a216c3ba828b02ce365c34e89c9198632bc68483df01e6218c3168d290cc1013e4c8899f071a2662002c6b313420ffc4cf80050cfa17044cc87530eb6184c0f7885b113e11a4248400587fe347435989a11322115c44f804f162e0bc45ce82f905f607845d8857718fe1c7c341845707fe267c6a28d1d0d6636e46c389a1132218e45a783b1133a26646018097119a007424683451a1209a414587710ef616cc5f58663185a18743158b2118f234a444c89c91a7a229c6888afb1a4a2ac469c8ae11b16368c45c8179106620bc65780051656182c23d82bc809f0b54140877b0b662c8444f8009162e2e7417c899f1a8a1acc6dc8d8705e2264402689430c722d3c338899d19722664244894d003a34243948269185a234425a8c9f1762072430985771b2e1bfc30e827b009d12464a18671129a15ba22bc99f134207bc4cc44059326268c5a285ad13390ffe4c8899907f30e344cf43e38bfa0ed20acc9a30f2e245c2cd815882b72d7c0ad43b18c26181c1f486db161d00a60b88028857b185415e8ad505a50af630b83e905da307a0d8c1b105790b962dd86d485c701dc46042a9962e15dc4c88c79000908fe1fe81d5024a32820e6c23f0e65058e320878482ab1a344cf412f8e22194c36740fd8c762e3a068c0d11331037e2df899281a303f44d180530e76055406880df05c61c1c2a385ae81a3268c029873b01a207344cf812f00a6055439d89a301fa13141da82471266284c172872f055208fc3588b8d02c6000406e89a0839b03f44d180530e76199c1d8873b00a6268c07e815510ee1e0c333899f025e091c2a4872f05521ac40b181cd0bfe0c921d8c9a501b61acc1fc40d1934a03442d786b30fd20f8a171c73b09861cbc11f86af0d6219bc35440df8a8a0ec417140dd8a2e0f3c1588429015e2e4c18e82c300e201dc06f80dd194503ae28b8001038e0b440758b92864b1054622412f81fa014c192812f071a199a134c28904de163c0fe8268878b28d4291878e82ab268c029873b080a014c4cf8155071a04bc39d824712661cbc3598bc71341055602989a301fa21dc39d86670f0605542fa89a103862694359889f078a1cca0aac05301fa199c19289a3133e1cec1ff81550d6a1acc0e689a4880b2694359889f0e662c0411f868314b904be02d812e878b1a0c2cc41c38cce0c942e1873b0a2e091c22f81c30d66250c37087e30e6612cc222878b07890c963d5823a82ab1cec0c283250e5e199c1d5858b0116016c0aa43ff933e0d842c7872e86e3016c260430f8bae0dc2022c99f13260f5414a830f00890fe634187328483085412043e3888a1cca1dac16f02ea0b4a1d8c6b313490e4e4c9829513590b1e60182c686ef078463f4355933a0bb41a184ba86530ac431d432782e60aea190c4eb0912078404b42e38a961cba154c6af0d061cc2123c6b509e903f617189990552269407e886b0b8608fc029873b009a016c33e8415048e0fe420b89330e5e1ac441383dd0bfe264c14a80a707fd091e123855085cb152426142e3933203f415489a100a6141c16942a993460aa435986388553014c07e86b30e76186c4cf899d05da0f3c1da423b80b61aa209cc67d05a503f6029805b0e76267c07e872f05a61ac411f813881fb014c02d812f1326163c01885d301fa1012097c30510d617fc30483b10db6)) (q (ReplayFast.packedGroup 6 0x843598999133e084c39c8015132205b40ba84bd13422644158848d055a02ac09640ed809e2672066c039091a0ad461540218256267c4cc8155004203b401080cd0d66264425e80d281db2674027c89f0ede244c35989430ce21f8c0278c450d2221fc48285fa81a700e400a899f056204ac06883cf1332227c3598943050e1b0c49987fd09de03cc05d84ff151a031a066c6b30e522662011c3cf058603545c9402182561a0c34280db0d6626644cf81551322005449988d114ba034444f8943050e009c066812b0d061a1406d86b31332267c0aa8991002a24cc468867d0562250c44f8671050e0a3432e88cd0e7a008c4ce8021134103362778097133a268415883cf0852076c15883cf077a00e406382ad0aa60b441c184b3124102ee1e788d504020b240ed80c6812f1acc4a1889f0ce2219c1eb8023913e0c9443f87ab013217ea010c211003f0b0c01040159332267c0958155113e1acc4a182870d861f8c650801f0622046443585bd0cda20f458e85f105561ecc01180150256227c361899f0fc6007c41e802302320ae44cc85f1163a1acc33685bd0e7632844ce89430ce219f456a800708f606b41d180cd14a100565b486010f06268425e8014803f26644cf812b0fc632844ce889f0d861acc4c88039003e0f741f48023012e05d40b6821302e21ca425e87390176268204bc12b113e1b0c4cf899902aa007c1ee83e900461f8c650899d132204341ec83cb02d600e435989430ce2254c14380d30256227c361899f1332007c1ee83e900461f8c650899d132204340b586b312860a1c33e8ad50db6022c49a89a10b7626742468525026e08bc217809681a71ca425e804f01f60f342348c911342034c6278315125e2b942e7807f078624d42728c84812f2674246852517de08bc09f8228803f26444cf8999025605543f18ca1133a00e444f86c30d6606e400f817502da084c0b884bd009e1ce40bc80230176268200fc1b9132205ac4cf8999025605543f18ca1113e1b0c3598943050e03b44d08d1d1a1233344cf899902561f8c650899d068a264400f88890c56078458b82f117622ee45e682fb148e19f45ce8577012e1dc43318d291136300c63f8c0b037213bc0b580391972227c3618d450d66250c1438db9091a10a42928ba5189e2fac63c8d87114e065c0118ad507061b6c2dd82ad004a022c2658049036e2cac12b81dd0362230419a8c2d0c3a365c15384ff067e0c2c4e484e5099a057428783c308c5065e68e8ccd133a0d1400f88890c56226c4538525085200e43f18db906662aa409b82b506d22c8415380df1a7a16a46cb8afb13922ac46888da11a4a22e469c8ae1032e20cc4178caf177630b403c858681db12f402781790f621ecc0118015134102ee24682ad11860e0c0768560802b267401c86b3091a14940d787390d361ff40088af5002a02ea0d7c48d09de00e44dc81a9189e01fc27f86410a1606c40d784e5099a0cd428783c3067e2b5a0bcc7e31286227c338895302f2215a0dccb1705e207845d88bb9179a0bec523899102d63424666899f13321f8c650899d068a007c444862b0072351460186b31b723474146828903ae23344678c2d173a03cc64f85770ee20b1c33189c91a52344444d888d1a4a2bec34389a1173a0a246168295165626741a28cb9199a12342d9852503522e945908beb054e06d40d98d3907de0cbc5708d8d059e187c1dd416b9332267c09581550fc632844ce889f0d861acc4a1867112a60a1c3da885702d6004c0ba804f02f323cc489849082d7227c361842913410556359838d01c904ae4cc899f03de268206fc2cf094e0cbc334887281a30d5c1ad85ae819b08bc380404d88521562014c62901fd009601482ac801309bc01c84ce800b1acc0268005004a1cec5b480d10e5e06244cf89990be20722002c0091322001406f867d073e267c0668389098a2672066c6b30c71002606680df113e267400289910012013435989430ce2266412f8953129a267c1e782b1025605d40b6821307c61dbc1ac87350e7a12b448985fb0dd6009c409832f04da0b2414e808503d620fc3e58613119d04ae06f889f019a26740028991133e0ac41e789990d66250c12f8009009a07340dc86830d0a055406d8a5d04f20d5c0bc865d166a1114259800105a22354334812a82ab0134002899101be03344ce889f133e07340aa82b1079e2664359894304be1a0c34280db14ba0d5c59a89a1133210a40ed89b9118205142d98773027a10044f684ad0ece23f420d8b9502d60e0c0f941b9933e227c4cc86b30ede12b420081ad134207640dc8638841f022c10541f3841e082a0edc99900fe321410582031269073601389988373076c0ef83cf06ae05940dc40cd8d6600244c881cd097a1a143418279042609dc13a826f000a037c4cc8039113e01344a18a5d0b32097c0bc83570cba11143b98001133e0f3c15882ed046a31b446a84ff0256173c46081f30156033403841cd800a037c0e686bb001208dc0b7816d1342267c4c8804d11f200e4359848d118604f431c8991077a1f8c15682d30156184c62280e6846f00144c8804d01be227c35d88f913321acc4a1825f133e0f3c63689a104230f3c4c880391802133c4dc808906b20b245b641cd839a26820f9c6b306d223040a284d31511073600286830d0a) (ReplayFast.packedGroup 6 0x10fc1b4855302fa2cac33282c70d3a1db402c805f1941016665c89c91982032a019c99d00b23282009c005134a26644d084291b0e03cc2818c2d173a29c42168489193e00641458ccd1a8a037c5d88c030a2e07844cf8de51b72004c3f287e1088a0b4c1468059068a12345f58bf51816017c65c8b991a121db433180330135004e2818c2d173a29c42168489193e0a2c6a28c0319421dc44ce8345002634243b68beb0cc62fd460580330035032e06d804e813710a428b801b0b46021433481570135017e60180f3085a2fd460587e50fc2111416987530eb6140c6168b9d14e2122464f828b199a35145d8899903c200146f28db91a3a1eac1f484c910fe18043098619120a24043e183530bb62cac070843517020aa420a8655171a0a9434e80f10e56365c02f88c7149101663a9875b0fca1f842228d87199a35145388489193e300c6dc8d1d133a32dc3d58b9907d2132443f860d0c02184c30c8905120226c42ed8b2b0d8213dc33282c719820f7c44b88a7007e338c2d387bb0bce10d420a403f99aa361c4d08de51a3a323406d8d291a7a2bec5588a251b162b846288c3101962eea019cc270b6e2e046cb80239392013a00dc99d091a14942d98039012e154c4dc80d71241006606f899f056226640138005134a08d41e78517134210a40ed80dd0f56008c07580e305a6132414689ed024e006465b82ad040606ec2b08145037a154c19a401981e6266400289a50a2e267c1e780df0562268421480dd01d6038c169875b0ea61eac264890512021b0401380231a1230b45ce8a71085a122464f850303c22ec406a8b170aee0b1c0e9862b03b6361c6018de51b72347417b8cc101ca34a469e852b029a006c00c811b00661ad422f83b3007e2cac0b383e71a22349469c854d092615044178ccd186100ce06f8c2d1342361c4cf8005134a26646848517079e0ac421481db01e603745ce8bb101aa2c5c2bb8027004603ac07182d3051a1d6c3a987ab0992241448086c1085a07841638cc11a3a29c42448c9f05ee34a469e850303a618ac072852b029a00cc11a89ed024e300c109805905aa1a0c34280e3064a1b6c30688cc80b31eac26489ed000a26944cf8999004e0ac421480231182342411a83cf1762145c0f08b9d1bca36e40cf813d17d60da408d80430242365c02c85170406235415f820b15d20b243e68b2b041a10840b38c171b520f9c0b0845a80b3117c1cc83b30e7e047402c811f10260fec279841f069e2b920a6cc03133207844cf80051bca26946dc8d1d05060a9c5f58c7917760f9c6888d251a72153455888b5029a36c46d08d9707ea04ae35283b6824f23044d284ef0a4210cc4dc8369095a273c24c819b04ea20d41fd84f315ca0d2c26a40eb8706083c36d4023879e145c161802308062e4a071c685088a195400083c9038d03764d28517079e0ac421481db02ca009c11a899d019a00e41de848d11aa049c29283b5051a092206ac005134a266428b899f079e037c158842903b6009c06e86b50d62117c06a8175076a014c07180eb0fa50376068873b01be267c15883cf01e6266400289a507361cbc3428415064a183436d80eb0d4d03564d2851701ba0b2420180d50f9a13cc4608423084e10ca075c65501d5037e0798999133e00144d280ef079e009c06f899101a204ac4d040df93461e4c19d840b01bd03be4c8873b107221ac06883050c0217e416986db0d0a224a036c07f00da24d201bc0ef006e068c2dc836903be0952095c999004e267c00289a5046a0f3c4c885c301e61cec20b84db107221ac28b8429025605d40b8866d076a304c0ed86b1051a180422f88270a6a0e643a28921133a0cf4124412b9332009c4c885c301e61cec20b84db107221ac4cf8005134a04ac4cc8027133e0f3c4c885c301e61cec20b84db107200144d28667064a1d1430085f91176070c32a834707662bd4075412b824e0dfc57a841507662f1c35a82470c021b7c4134127804e26742468519134a10a411a83cf0a2e0ab40ed808504062304555893508be068c09381950a6a0e6451e8920821b00e40fe828904e6145c00880090ef606a403c83850d9103ee1ee83cf07d103ce4cf8999071a264439d83610b1e00144d28993002e021c14a83db009620e412584fb00c20d7c594829d0f6a1eac4ce877318f501864c98087052a145c0ab860f118205142a180610d6a0a7454440ed911a036c69440e59a3a226c6948d0905ed036e2b183ea81a72b84657882f08a102264c8899d0072123404482ed077a1d52068c6af0d060e6a05dc67d120e1322027cd1d1a52226c4538d090eb9008617980cc802b26442e1886b039e1aa2002c99f13321acc4a182870256227c3388155002a0f3c06880210e76170c2f8821309de013c4ce826b10ee07c405d8999133e0554010804f133a21dc2e1873b03e2001407189430d06297413e40bb8ede12b448981ad0c8e1b240708c99101e1efc3db84c8809f1acc02780e4815713fc31484db012f154c2f78368809f1acc4cc80210e76084c2f880ab007200541de899f05620bb4359899902560554010873b042617c427780d1079e250c14386830d0a036c49980bb04ca046427f8097009d02ae25e80d2809f0ae418c40218256267c4cc8155004205d4076812b0d6618e40108175025626644cf8155009e)))) (q (q (ReplayFast.packedGroup 6 0x199458b8b2b00462ca41a88025057e01ca017c99f133a26644d2800507fa00fc6168cb7173a29c40058005134a07544cc8031094226740b987ab10ce215c5f5830d10a2149c3f087e5199a121c44380fb09b2013c6a28517180600440488d97134607846f28d1d08e611145d8842d119200bc1698b210b72327c30c8d09075a2cac3158665112e0b1c66083951a5234f457d868700821ad403683690586057a020c2d30ea62ec46a28c2d07361cac154873d0c9a0d4c6888d251a722b846c38a9c807f258c294823e806300444cc838d133d00b65f5830e80232684008899f09da2662008c011133d005627d8368802300444d286b30c7100464d089991322001421480110ab22ca41bf87b10029004600281d5133223244c8873b01de0042011c7b10f6600564788013971a0e6a008c9990a2e264c1b0804b07b60a5400b809300c100164cf8005134207bc4cc4005800a2694016899f002613144ce858f1342266400a835f002100560168005134a267c0098015133207f414489a1098a267439c80230f621ecc5c680310706195402940318f621ecc5c689a51332145c0fe8b8f04b206dc57482ad09f20e94462894b161e04fc1724023933e00144d28015005a004c0208b2b176213ac5dc84a91332145c0fe89a1171e14dc29f84c5133a00741a2838d199a22246018d870712351465c867d1bca36e405d87a31206342407d83e90c56221c43f85db00622c5c01f84ad094e12641fd8d9709f22fac27e8bf50246302c1f8832108122e642d48663004500fe4cc89a50a2e07f40368b8f04b2090c29b853f051226742c78111007e021410f8aab02ae0654290836900aa07a40f38057078226ba01fc999134a26742c7801080630e24018886b107a05a425187e1112619545c683a50afe0a140db82ac802b2684016899f002626642c78361132219f402c8903002a1ec43d98b8d0e321d6c3a9803e802b00b400289a51332145c16b899f0b1e0d8400989910e72005441c83e90c02016a02cc02d000a26944cf80131332145c16b858f06c213144ce89910cfa1ce43d187b50f621ecc5c68719107221ac12e85f70c02136c36d830515ee19541d286970afd014e1c18561169a2c3a01fc9910e7220e42e1886b04ba189c34a8c430f3500b64cf802d133207bc4d0402d800a267c009899900b20e346018c2d176219f439c8de51b72347426286230e56267465c8907120626846c381390d5e1ac41a2801d0eb61d4c587803f133e266402c838d002604e43a9875b051a13144ce801d1b0e26843118903120e27b465c8005134a19f40e28c030a2e30b45d88de51b7234741e78357046a009c01683bd178e0d540368525162e14d41418369054e0bc45f5814517662ee41868561044612a41be822d044e2fd464f8a3d1a12302c1d6838f0d822e043158ae9112e330417b83b71a52365c69e862f0a5634441d3403f9a8a00fc02984a30d5100fe58b82f1177220a42448c9f075a00fc3f383e91a121dc443f86010c321b0431586630bb62d0459588971a520fc44538d3d06ee2bec6058ab11702023c512403f802613144ce801d19720bc45dc88290912327c1d68d45133e0e343a9875b068a361c4818907000a269433e81c51806145c6dc8d1d1a1203ec36083e90c5601b4666887f0c02183430c8897173225dc2ed8b411656229c27b83f106ee302c5c08cc100be00fa047c9c918d1017e34f86a302b501664cc8991002619f41cd80d10d622c3c00a802d800a269406880130cfa0e6c3588b0f16521ce46098517099226845c789ed1716014c14684c5133a267c1e78235004e14d403684a30c42007c016865505a2110c256836b06d20de45d9810705722c92027c87f10ca2162019c209048100b617683cf003e0cdc06383430489006668e80ec802726644cf8005134a004c14481fd005a00644d0402d93461e4c3ff89e508190066009816f133200144d281fd133e163c28b801901e6004c00289a51332145c16b8ccd1a8a05bc0fe899f0b1e07845ce8de51b721eac4338ca101f60fa426c8d870fca1f840368b8f088a14fc29b8243099227b446e83490066010416e810d0ef61b4c59582c3196e0a0c53a86c905d619a4684838503ea00b457483b71b2e2ec408440339322199c3c18601047500664ce8011091a02141af807115562e3c2e2808f0a7e14dc1218385191206a44c8873b0079004e0798999173a29c44cf80051bca26946dc8d1d185a2ec4281842d0912327c009835706ba0d7c3f38d4501de342414e828b19421dc4315899d068a198c694889b1342267460181e1173a347421480250b462fac595801b0cca26ec1638c791a7a272457d8d110d0e349401940139332267c02c8c2d173a29c42168489193e140c5d88005134a26640f0899f1bca36e468e80191a8a3334145801307b6281c07d8b2b0f6a1eac332899d19720b1c1a28b99139233043b680db01ca34a44468afb0d0e3474694888d15f6267428b89a11b0e013c5588d091b2e289468884a702a20fd46c58d2506d611345708d3913761a9202cc1ef134100ce4dd8c271a722eec069401381e6140c6168b9d14e210b42448c9f00320a2c6668d4501be2ec400289a51332145c0f0899f1bca36e44d08d870852004c0b883b503b60a340198345091a0ab45f58085040619a42b08157028a) (q (ReplayFast.packedGroup 6 0x267400d886d126e1e0435784b5097a23b401c8341067e0a3454c865113320a8c627848115ca10840a984c7046201bc2984027934a1b0c359889f133204d44d1859b0dda040c477815101362c7c27884bd0111008e6c380df134100864c9801d1342001401080eb13320a54011899f02e6060c025809108fe09fc01388670f5604c2013c99d05de00e400d8525020201ec05080f511961c5c1f24023803a001401089a101d607544cf40219326007400287d91342268c1968999052a017c010899f04fe012c02d808d0d86040c03d80d30bc100860138993134600744cc805f02a20a5424e89a1000a1f6419680a7004200c42a28022806326944a189b501a203340a34027803a060c4cf402193461ad435989a51332151428a8571011e200200ec0050eb21f646c389a11b7203cc376888503fe267465c801d00423514510864307d2267c6668b1710da1ed43d887b3161e2b541a2888905e22e341d2899900620014079888500420fa43d887b3171a07fc56a8b0f004e26644698655074a1f641a6899f0dda26744d08611009e003402982ac80632e740f0848d007204dc25e82f917d614941898d09054e230c17d8a47056a18ac09e84210236039c6d48c0317621aac54a8577193e0b1c595877113920bdc5ec86f505520fbc6888831026618b432486cb0531009e00280f3110a00841f487b10f662e343ec81ff069a2b543da864310da267c376899d1342268c19684a7006203cc010899f1346129c4d080050fb20cb40ff888507d22c3c1d287b10f662e341a687b50c8621b451086ed133a1ce4308804f0d362664144800d029201840a885150b3a009c308815100d5009e410831d028206342a9805d06562cc401a80268063123401c84bd0626230c210870d1331009e48d80628043001407986ed133a26841de8999091a00e4010803b01d60b6401384291266059403a87551242267c018834105620ca419f831d11aa01dc2c8814500d2266400280f30dda26844ce848d077a00e401d80eb004e1d54499899f0652008415888d500ea10a418e80770b22051409c828d0ac101a6096801b04ea0ed4263828d007e0884116855e8077001407986ed133a26840108039091a26641de81ff0fb2268c19681510076020c35a86b30d5e06444d28477015e1454013806909e632543aa88c1084e10740d28673089205c40e08072810700ec4d080050fb2268c19680f30dda2674010899903fe267c1aa82b1094e020c4d0800501e61bb44ce848d05da325415c899900620464327408381062f543428089069a09e428a88d50cba0632041c03b1332268400280f30dda26740108039091a12f4461813b015e04b201dc999134605444d080050fb20cb407986ed133a00e424681ff01061ad435986af134a2c3c0138515155213cc01d841d06ea19ca041c67d0e72001407986ed133a26840108039091a26641de81ff0fb2020c52184bd1266002457c834d08ee0dfc07383af018502364d180930a2a0232035c51500d603f4320403b843200ec07ec289027103ce4cc838d133d03c61ce86f081d7269435982fe81bf037c4e386f101aa03ac1e940ef83c2104a076c0db1a4a229c06e88b315f6317a075c50101c322dc07085e31b2d03a66c580de81c707ec0c640e1956222d206fcab11b4503766958d3e81b734a444d400b8016214206bcde5106d03566f28b0481a7123c4c940d18f5e0562066c809133d01b6036899881971ac424f40838106266a004c16f0011031e0978996817704844ca401f803e267a04dc38b1345003600681b68127269400287dd1346001409a832d0b360232011c9a30a2a0fd40f2844706120c1c2298022811f0d944d1851507ea07945c38419083e27bc4628894811b268c253823881071ce433e872a80eb267421480cd015d01ae146864080d301ac04680e900d224d2039c375059a235423c40619346102c34540238c76008a02fc173052a172a02dc04b13320a544d1805b133205442b2405b858a26644d1805902a21454253816d0402058a02cc9a3081a1a2c18e4057910a07fc587848680ab221434188f10d0a1fb442a404f95422c6c3bc404185fa0c0c0bd403f81fa269201bc049024100c60ff80d108ed00be4c8886b04b9004629e8511034100164d08011000a26642bd899e804b020c233402387e605cc0a888d513a205fc1718438802300444cc89a103de267a008c9a1000a004401180251339008e002847f00460042012c6b30c7201d4193899e80471acc31c80750a460f141dc899e802300440028183133d00464d2800502e6008c01280110936267a008c00500462694203802502e6004401c8483189e266429d853313421274239899f059e0edc19c844e804b26844cc899d133e00140b98023134a1bdc0088091080e144c24e82cf076e1eac43380fb09b219a453a8795029d008e4d0899f173a29c4008802f17d60c3401c801d134a26642148c03000a05cc0488d9703c237946168d1d0942075417783451a8a0dac5d8842d199a2c845fa8a471112302c64f802309420754177836b064e14cc29d89990a2e11fc0b988670f56328426c80fb0fca1f841d18445006e0da441a806c804732e400d8b991a12309c3b686631702225c69489c91a7a344457d8d250d0e34e4570861f1b4222e410d8833105e32bc5dd8c790aee) (ReplayFast.packedGroup 6 0x17e4cb8045000a2652022c99b132e006435a8995133207f44d2894300be1f743cb859b12aa268c02284a702a20b2c22083f71341017e4cc899b003207f44d289970d6a017c4d1889f0b01017e4fc825b03fa26940fc8995133a011405d851d059e2d1433b83b707ee268202ec96b040a1d344b984d080a7014c4cd404593f227940fd4019933a264400c8045132e0174002899480bb269407581bf133e268c4c980f71331011e02382c0808b265c022899e809f269402787e30b022914218846a80b72b9c07f404f80b62692022c019008a013c4c8899d10de26942e187e3128628dc2cb87ae808b26640278991133a26844cd8019134a2654144816f113e099c3d5826b04f2011404c805f010e01742c5405f933a1eac00c89a5113e02644c8826b132601764d289910fc620e43238198808b266c2a58044809f266402789a080b704643be8c5c809f07bc4ca40458602266c4bd8a6312c501064c881e3042a2f7201dc9910b8621dc39d8c090ad21e0c3568635013e2f2c3c6877f0cae310c3e787a4803300644cf40218ad221dc2e1881706e60d9c3798bca803300644cb803b0fc626644ce89a119422644020873b05b2268c1fa80451322010416c89a307ea145443b866b043a26540b78020808b0b644d186b3132a03dc2ce899305a2098c02a4041800a265201dc99d132e00644c8805b132226744cb89990032199c02289a1009e1cec43b85c300ba06145c6805513260f545e38a130a8a00e41c180cb05c21e0c257872f01162f544ca828d085213ec020804b16e613bc1258ae9007605ea02ec997133a26444cc80190cce2684027873b10ee170c4d1851507ea13cc4a587d910221df45c6856b03e203dc4c9405b932a0eac0024039830a1114033803880ab07fc222872a809f00144ca4045933a265c00c8991008a26844cc8549178d01161d58005132900e64c98185054a265422e80448047061433389910e7621dc2e181f10066072c4164019803226745a28019132e26744cc899b0a92264443b87e31342202c01180bd017e2ba4438874d08522652011c99b0afa0a244ca4019933a006401187d91941008e00c8999133a12e4208899280332c541788c2f133a265c4c889991336008c2a385490f562684027895f173a0be421e8cb70912327c1d68d090c5603ec5948d871a8a36e428b8ccd132a2ec401c8b9903c205bc144806d0aee365c16384ef0692330417b80e519aa229c6468018809f07bc4ca4023933226444ce87ab0046268201cc99502de0a2427785170a3605444f282cf094e0fd44c9804f009a00e42ef8a748047145c5948b8e803334746c389a10032344457d8d2501da008c6d48dab11c611b42824053800a2652028c29d16e5013e4ca81dd0086074201dc2b306d100e61678513089900d60b782ed009202fc4eb40318a8e00c2012c993051e02cc012403187fa191200ec01d06460da200ec993021603e2006cb1509562642004c9a1133200344d2899f0012227c0f74009806200344d287e31286267c00e899b13320a24137816f0e96160426e87991466166c05280a9168a280c1f48993133a21b401c800900761904062814b006900ee4ce848d0aa62f8449082b70b46230409d81aa806b0b243504031801a26945d58031113e1602018c99903de267a016c993051e1d42010c9a302a20a2425389e500a2038a00dc9a50fde227c126400d801a00744cd826f02de26641448557015a02a457489a0801b00744cd8021005a1ed43d5899f13422674006816f003601e4018402d934200744cd80350a9235142a38db90a6e14fc4fe805b00422e744b68b2b05d60bec005826f02de078401d8c2f0ef6267c027899d196e015443385271a3a136442b87e300a602b405480fb005a145c4cc402d9a122fac6c38a4717ea327c1d6862b00ba225c453899903221a8410582c900fe0e04141812b070a365c0d488b30192030406b8b17167e0f4c28680d5005a03c202ecd311a661b4c42487fb078e16cc4f6824e80a700744cd868905122662027c99f003a266c010816f04de00d429b853f00121234644800d006202a403c8689137a154c1c281b503660b0c15b82e908ca28ec1e58330806b00744cd826f04c22662018c22b0559008601080350062268201ac7ab133900c600e899b004226643d587b500ba00c429f84291336267c006851703fa0a242ac82ad015201e403880850ac2013c0a289ed0aa614941b48043006a0dac49081b100bd00c600e899b004226644cf800d0f661ec40fe828900ba00c403082ad113e2d24029405f819e018a027c99f133607f4032851705120e0c0548079010a15842ca8935028a12b42a9836b066a0da40dd82c3056e064c292895706721212010c01d133626640fe806505120174010805f134100864ce8909009e2aec2a4802080bf00744cc84291336267c0068289055a02a4344402180be19e401040618a2e266c0fe8289006215645c7405f80421a045cf405d9332267c0f789a080b713ac4b68b2a80af36e437840558a9222142a7404f830e0624264403b803a25b44c94031933606041028aba804f21a43a48aea804324243d585b0803b00144d0801d004222144cf81730306009c4d0801d133e060c23f8005004222143ec8129094205cc1fe847503aa258c376885b00ae015442a85330a76))) (q (q (ReplayFast.packedGroup 6 0xa34574804b0852232c27780f502f60dbc15984be802f0f5405c8046801f006414882db15d2003637981428017000c0028994800f26943a58ab28007266400589951336001c4c8886b0042021c00b8007010e002c0018995133626844c8886b0b86289c00f800d001e141c098401f851e268404389910b8621ac513800d0a2e07f4594829309f6150c22e860e802f269444f87e30e96267c2c58856801b1ed4006400f810e26442de800d933e0f6c012800e8017000c4ca899b000e26844c8886b0b8600840068023144e18a431386250c0a007c0058999051e141c043885b082a0e944cf804b07b6005c02d401f804e269444f89430fc61d2c221818b0f3100364c8805d1442141c4cc400b9322170c4358003144e18a43a385dd09b6008c4ca801912861f8c0308999133e2c742de8afd0016266428b899b03fa0a241e3899f06ae007c03680c706d2154c111804300560daa005c0b1112617e402b40078006264c4cd89a1000e003400589a4801b264451085071331002e4cc8019004226444c9800300aa1d1c43589450b86177434c89a1091a136c4cd868f133e257c26487b50a3234746848b1505e22ec402882fb001630bc65c8527001a26540f08039193e0eb46668b99068a198c01d800702de289c3148637051207f401a84ef0066351404b8d97137625fc57d8687116601041e980d5008a361c5d44007932221ac3a385c30bba1a643478a270046009c010889f12861f8c23488f50c8e1ec45aa40039342266c00389a5006e15244c889950032000c4cf80b5009228844ca80030032266c00389a5006e267c05a828f13fa05bc02740498032009415684291331000e00c89a11336001c4d280370a9235145d88b15173a15dc02882f105f626540f08039001630bc64f852d132234244c98b2b14aa28840fb8d1d133e333414583450d3a10dc01d80028067145c4ca828902de27941fa82cf02a200cc095804d044a0dea001cc2f173a15dc02882f105f6078401c8c9f03ee1a7421b8d1d1806059c63a8c731a4a03740018afb0d0e361c024404f87b626944c8886b132a170c00c89990a5e036428b808709de15642ee883902ae02aa01bc0371322170c003840f134226944ca899b02de26444358999051207f4130818f024a09c42f4899f09de26944cc8429003212344c880a30e3a27cc2e782b90f821c6a01bc999134226544cd80371326001c4d2816f09ba2dd421482df016e100c38e4037803226844c8886b009e267c1a28bb1162a2e742bb805105e20bec4ca81e10072002c6178c9f0a5a0a2c6668a211a3a29546a28007134a266c0b785c31a12266460182c709ba0a24130818f09de028c214869d086e09e413885e900c600ec5f585731812173c03284db165618a42f7897f02ce08cc57d8c75006e1a1c63988310006017a027c99b000e26842838998800f26544cd816f132221ac2e18021113e250c3f1811910160abc4cc84dd051200fc027899f09de01a43f18021113e2644435801914422c4442b800700b20dac1ee874b0746139426b829680d3264c02580f7020a11840a580690e962aca034c9990fc613942708993009600644c88b1d0726122c573404f932a00844cc8289113e13744c8886b0fc6202c4a1816f003215241cc83a1075e0ea45de801b0e96166c00384ff009e044418d8553133d00fe4cd80211332227c26e894302de264443585c300322dd432c85e904f2136c3e0883918122f4c35b86b90bd601a43014035933626940fe82890a920bb40b78035091a15f4130818f007e02f4138819d098e232c18b4069891a2682001c1e1173a30bc5f5800280cb26544dd8a2b03da0e4424c85208007347457181331a6234cc515882f1086000c01b400f933e264c00c8991051e012c25284fb18da01f405b800f06d1018e00b8bb6809303a4070804100920f4a02fc9a11b0e017a030c991055e2f9a02fc0e901c20104284804981aa011402485e31b2e26ca02ec9430042227c4c885b508fa1adc23b4059803226443da82ed1565015e35c880680ab26443a3853880a30bc40778994809336cc02b40459b62015a020cdb901ad00ee31580da807331fc38f403788de267a00ec01d1325009e4838026806705442538114805f21bc04a402380462642016c019132221dc1f040238b062562010c9951332267c0f789a08033267c022805f003201844cc89a1040608044c8899d0756262c010854509be138c4fe89970cce1cec2e188770d6a265432e8023030a01544c9803907aa012c3ef867b05c21e0c2b3808b05822f5412584fb034d008e4ca89a3006e0162010c05f133a011403080191332080c4c883ab0402262c4d08995004226444ce804500be265c01689a30b26008c04e8217007500864c98019040626444cb873b0b862674257802100a22352010c9971322170c4ce88770e76302400c86b508060d8c379829f00820082016c9a100c20fd400c89990402080c0168991133a011402f83ab132e1cec2e188770d6a265407b84a702a2264c01981f10e5e0a3423080210092085c0118058805b26844ca8991133a011402f83ab003201844b58205040e094411e8253132e1cec2e185c9005e1bb4257897300ba00b40d4856d15d20c7a030c05f134a1f744cb899d008a199c4c885c300321ad416c8b011332268c22c80f71325) (ReplayFast.packedGroup 4 0x44c8868311e215d2001c001132a265c002899b00322684018899e8003265c4cc89a10016000c00786830d0a2f54006800113310036006899e801f002c00189910022003c35786b1161e21ac098400f933200444cf800b1322000c39d89a10736019c399828d04b6008a006c991005e1fb44ca8019091a1cec2e1886b1072155451086a9007a2af41ee89930f6a14645c682a1052a012c04584ef04960052000c9a1132a267c34286830042006c4c8800d0d622e3423b8001003e264a006c99110d626844ca899f0d061a143f68021003600345ea8995133e264439d865d09de008400c82ed0d061a143f6801b0f561ec456a882d0706264c00783b30039003643e8993003e00040068549002d008e4c8802f10d6288409889930f6a0072008c0191332008c4cf82ed0042000c35786b1161e13244d0848d0016006c4c8873b0b8620e401e847709e200b44c983dd132a0a54008804b003e092c20182b5021e0c4c301833f0682045c08984708047002c0108991000626841cd82d90a0d007600c848d13221cec2e1886b107200f41f28519003900361b184030019007e025829507aa00644c8842905221e4418e817b10d602040148782802f284c2ae83d500320bb44c885c30e762e34416834705420b8439783830116005c4ca848d17aa)) (q (ReplayFast.packedGroup 2 0x4a006c0190002268400483fd072e2652004c00300360082003c009132900164cb8005000226540c380190a8e267c15d89a0800b000c4d287dd128605dc0104003932e265400189a50002008444f8053000a152c0034005800626943f189910b86250c43582af02320ae4002803e800f264400180068017) (ReplayFast.packedGroup 1 0x4cb8007133e0004002899a800300344c8886b0012000c00085470a8a04c40058abd0f66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081008204000004040000400000000000000009000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081008204000004040000400000000000000009000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081008204000004040000400000000000000009000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 84, 87, 154, 174, 182, 206, 213, 219, 228, 235, 250] 0x400081008204000004040000400000000000000009000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
