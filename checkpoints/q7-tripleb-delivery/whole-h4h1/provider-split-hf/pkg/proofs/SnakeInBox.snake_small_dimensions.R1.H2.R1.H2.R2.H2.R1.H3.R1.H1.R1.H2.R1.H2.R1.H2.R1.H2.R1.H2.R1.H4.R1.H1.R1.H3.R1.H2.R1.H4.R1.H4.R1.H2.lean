import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6394718c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd5da4346)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1622b41882d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x10960b264)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xee5d5254)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb6d66234)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12163b272)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x114a27)) (.fork (leaf 0xea19431825) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe25bd24e)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x17e2dc4f897)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0xb615429843) (leaf 0x113e2026a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1322240c809)) (.fork (leaf 0xde1ac3382f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12f82e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc758723e)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x130e5a27a)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 25 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 14 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 6 5 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 36 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d638c5586b)) (.fork (leaf 0xe619c32863) (leaf 0x145683286))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xdcdb224a)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xf61ac2d84b)) (leaf 0xf21d432835)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10de14426)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x6604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf5de4258)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbfd782ee)) (leaf 0x11018f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x128e4a276)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe75c7250)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc6a8d3)) (leaf 0x1021f43685d)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13783e)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x13e25c0f817)) (.fork (leaf 0xf61d439833) (leaf 0x153876))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x102dfe3fa)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xced96242)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1376674cc)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 58 [60, 50, 26] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 62 [64, 54, 46] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021842f851) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xd9dac248)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba15426845)) (.fork (leaf 0xf21d439835) (leaf 0x2b7))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x133836)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x5)) (.fork (leaf 0xd219c32829) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf1ddc256)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbbd702de)) (leaf 0x10f18d)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x125643274)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xd219422825) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xe45c1380)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x17e2ec5b8b3)) (leaf 0x1021e42c839)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13683c)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xffdf83ee)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xcad8e240)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13466127c)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 60 [64, 44, 28] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 37 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xe61ac33863) (leaf 0x148689288))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xdfdb824c)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xee1cc33863)) (leaf 0xf21dc33857)) (.fork (.fork (leaf 0xc214426811) (leaf 0x110e1a268)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x640a813024043084)) (.fork (leaf 0xfa1b43282d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xfadee25c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xc357f2fc)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12ce52278)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xde1a433847) (leaf 0x149862))) (.fork (.fork (leaf 0x10ca17) (leaf 0xea5cd252)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb2d5e2ba)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1388c0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x14227c1081f)) (.fork (leaf 0xf61cc31833) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x105e04262)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd259d338)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13ae6e280)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 13 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 59 [60, 51, 43] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 35 5 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 9 6 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e63ac71863)) (.fork (leaf 0xbe15c2781f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd7da8248)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xee1cc1b833)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x10a60d264)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x110a1f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12b8a6)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb8d6a236)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12363f272)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xda1a432845) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe35bf37c)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x17a2ec568ab)) (leaf 0x1021e43b869)) (.fork (.fork (leaf 0xe615429843) (leaf 0x114e2226a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xba1340e80d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfedf63ea)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120810)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13365f27c)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 25 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 2 4 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 14 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 60 [59, 64, 52] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e23b4758cd)) (.fork (leaf 0xd619431843) (leaf 0x146685286))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12689c)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf61cc2d853)) (leaf 0x1ea1d432855)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1348b8)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x79072)) (.fork (leaf 0xda1ac2682d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf85e925a)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x11e80c)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13c848)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x129822)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb0d5a2b2)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b62f26e)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x13a26c0e81b)) (.fork (leaf 0xf61dc39833) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x103e003fe)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xd0d9a244)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1386694d0)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 58 [50, 42, 122] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 20 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 0 2 (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 9 3 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021842c821) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xdbdb024a)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xee19c2b847)) (.fork (leaf 0xea1cc32855) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10ce12422)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x4f01e)) (.fork (leaf 0xf21a433849) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf3de0258)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbdd742e6)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x126e46274)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca1b432845) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe65c5250)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c678c7)) (leaf 0xfe1ec3985b)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11762744c)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x13a2540e815)) (.fork (leaf 0x1021c437851) (leaf 0x152874))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x101dfc260)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x121892)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13f84e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 12 4 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 26 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 61 [63, 57, 45] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xe619c31823) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe0dba24c)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023fc4087f)) (leaf 0xee1cc33837)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x111e1c268)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12620c09803)) (.fork (leaf 0xe21bc3384f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xfbdf03de)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11f80e)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13d8ca)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xee19c31827) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12a8a4)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb4d62234)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11f637270)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xea1941a825)) (.fork (leaf 0x1e61cc31853) (leaf 0x185703604))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x107607262)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xd45a1246)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13be70280)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 13 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 59 [57, 51, 27] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 21 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1be17c2d84f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x124818)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x720dc1a833)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x109e0c264)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xeedd63aa)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb7d68236)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12263d272)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ca19431845) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe2dbe37a)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c5b897)) (leaf 0x1ee1dc33857)) (.fork (.fork (leaf 0xb615429813) (leaf 0x11462126a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19222424809)) (.fork (leaf 0xde1ac2782f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfe5f525e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc7d8830e)) (leaf 0x16a25449815)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13e84c)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 25 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 14 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 59 [51, 43, 123] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 74 [73, 90, 10] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xce19431823) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdd5b324a)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb215c2a853)) (leaf 0xfa1d432835)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10e615428)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x6a054)) (.fork (leaf 0xfa1b435865) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf75e725a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc0d7a2f2)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x129e4c276)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x148860))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe7dc8250)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3ac728e3)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11a62d26e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e61d439853) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1035ff3fc)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x122814)) (leaf 0x114197)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x137e684ce)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 58 [62, 50, 26] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 20 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 4 6 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021842e851) (leaf 0x14267d284))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12589a)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xea1942a845)) (.fork (leaf 0xfa1d439855) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10c611266)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x7)) (.fork (leaf 0xe21a433849) (leaf 0x14c868))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12c828)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbcd722e2)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x125e44274)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca1a432825) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1288a0)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba354668c5)) (leaf 0xfa1ec3985b)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x116e2626c)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x7a0d40e815)) (.fork (leaf 0x1021c43786d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x130830)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcbd9031e)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x134e6227c)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 61 [62, 57, 45] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3ac6686d)) (.fork (leaf 0xd619c31823) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe05b924c)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023e440879)) (leaf 0xfe1dc39857)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11161b268)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da1b43284d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xfb5ef3dc)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc4581300)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12de54278)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23dc798b7)) (.fork (leaf 0xee1a433847) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xeb5cf252)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11a804)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11e635270)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xda19416825)) (.fork (leaf 0x1e61ec39853) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x106605262)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x123816)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13b66f280)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 13 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 59 [57, 63, 43] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 5 6 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 35 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd8daa248)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0xf21d439865) (leaf 0x2b3))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10ae0e264)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023fc778df)) (.fork (leaf 0xf21a433865) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf0dda256)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xb9d6c236)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13a8c4)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e638c69873)) (.fork (leaf 0xea1a432825) (leaf 0x14685c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe3dc037e)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de3ac578ab)) (leaf 0x1021e43a869)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11562326a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xda1341680d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x151872))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xff5f73ec)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc9d8c240)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x133e6027c)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 11 5 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 2 6 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 60 [58, 64, 52] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3ac728cd)) (.fork (leaf 0xe619431843) (leaf 0x144858))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdf5b724c)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xd219c32863)) (leaf 0xf21dc39867)) (.fork (.fork (leaf 0xc214426849) (leaf 0x110619268)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x610a212422843084)) (.fork (leaf 0xe21b43282d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf95eb25a)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc2d7e23c)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12be50278)) (leaf 0x1ea3746a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xde1a433863) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe95cb252)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb1d5c2b6)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11c63126e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e61dc39853) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1318b2)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xd1d9c244)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1408d0)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 59 [60, 57, 51] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 20 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 3 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 9 5 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1438d6))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdc5b124a)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xba16c2684b)) (leaf 0x1ea1d439865)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10d613424)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x5b036)) (.fork (leaf 0x1d21a432849) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf4de2258)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11d88a)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13b8c6)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca1d432825) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe6dc6250)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac668cb)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11862926c)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1021c434851) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1025fd3f8)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xcdd94242)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x136e6627e)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,(up h 58 [57, 50, 122] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 29 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 38 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3ac678af)) (.fork (leaf 0xea1b432863) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12781e)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3345688d)) (leaf 0xee1cc2b837)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13583a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x18620c21803)) (.fork (leaf 0xe21bc2782f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xfcdf225c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc658523e)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12fe5827a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xed5d3254)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb5d64234)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x139842)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xde19c17827)) (.fork (leaf 0x1e61cc29833) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1328b4)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xd55a3246)) (leaf 0x10f19b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x141852)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 59 [57, 43, 27] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 36 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 12 1 1 (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6394718a3)) (.fork (leaf 0xbe16c2781f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd65a5348)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1622bc1882f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15787e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x10960b414)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x398370680ce18823026) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee5d53a8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11b806)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x121e3c272)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca1d432863) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xe2dbe24e)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be35c4f897)) (leaf 0xee19c2b837)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x113e2043e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15222414809)) (.fork (leaf 0xfe1bc3582f) (leaf 0x150870))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12f8ae)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc758730c)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13165b27a)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 25 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 14 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 59 [51, 43, 27] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 6 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d632c5586b)) (.fork (leaf 0xce19431843) (leaf 0x145683504))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdcdb2362)) (leaf 0x13e25c4781f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c2884f)) (leaf 0xfa1d432855)) (.fork (.fork (leaf 0xc214427811) (leaf 0x10e615266)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x6704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14d86a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12d82a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xc05792f0)) (leaf 0x11318f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12964b276)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xe75c738c)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3cc6b8d3)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1378be)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xee15c1b817)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1538f6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1035ff260)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xcf597242)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x137e6827e)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 58 [62, 50, 42] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 8 7 (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021842e859) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12581a)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xda19426845)) (.fork (leaf 0xfa1d439865) (leaf 0x2b9))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1338b6)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x85)) (.fork (leaf 0x1d21a433865) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf25dd256)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbc5712e0)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x125643484)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca1a432845) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x128820)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc5b8b3)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1368bc)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xde13c1780f)) (.fork (leaf 0x10c16f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1005f93f0)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcb58f240)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1346614c0)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 33 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xd619c31843) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xdfdb836e)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c440871)) (leaf 0xfe1dc39867)) (.fork (.fork (leaf 0xe214426811) (leaf 0x110e1a432)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xda1942682d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfb5ef25c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc3d802fe)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12d653278)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23dc798d7)) (.fork (leaf 0xde1a433827) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xeadce252)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb355f2bc)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11de34270)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7a0d416825)) (.fork (leaf 0x1e61ec39863) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x105e04406)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xd2d9e33a)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 13 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 59 [57, 63, 51] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 21 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 35 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 16 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 0 7 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 31 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea39471865)) (.fork (leaf 0x1be17c2b84f) (leaf 0x142854))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd85a9248)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1722d41c835)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10a60d418)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xe21a433865) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf05d9256)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb956b236)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a844)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca1b434865) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe3dc024e)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x17e2ec578ab)) (leaf 0x1021e43b839)) (.fork (.fork (leaf 0xe615429813) (leaf 0x114e22442)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13a2340e80d)) (.fork (leaf 0xde19c2782f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xff5f725e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x120890)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13365f4bc)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 2 5 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 14 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 60 [59, 64, 28] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xd619431823) (leaf 0x146685508))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdedb624c)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x20238440861)) (leaf 0x1ea1d432835)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10fe18268)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2102202402803004)) (.fork (leaf 0xe21b43284d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xf8dea25a)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x11e88c)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13c8c8)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1298a2)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb155b2b4)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11be3026e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x131832)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xd159b244)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x140850)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 58 [50, 26, 122] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 20 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 0 3 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 9 4 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3ac658ab)) (.fork (leaf 0x10218428821) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdbdb035e)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xa213c2684b)) (.fork (leaf 0xea1cc32835) (leaf 0x63e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10d613266)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x5702e)) (.fork (leaf 0xf21a433829) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf45e1258)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11d80a)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13b846)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca1d432845) (leaf 0x1478de))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe65c5388)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c668cb)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x117e2826c)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xea1541a815)) (.fork (leaf 0x1021c437831) (leaf 0x1528f4))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1025fd260)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xcd593242)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13f8ce)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 26 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c61cc33863) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe0dba372)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3344e88d)) (leaf 0x1ee1dc39867)) (.fork (.fork (leaf 0xae15429843) (leaf 0x111e1c436)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14620c11803)) (.fork (leaf 0xe21bc3382f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd212422809) (leaf 0xfc5f13e0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11f88e)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12f65727a)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xee1bc33847) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xecdd2254)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb5563234)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11fe38270)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e61cc31833) (leaf 0x15687c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10760740c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xd4da2246)) (leaf 0x3343684f09c1362484501a)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13be704de)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 59 [57, 51, 123] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 36 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x124898)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xea1cc1a833)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x109e0c416)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x10ea1b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12b826)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb8569236)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x122e3e272)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xea1b434865) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe35bf24e)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x17e2ec4f89b)) (leaf 0x1ee1dc33837)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x114621440)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb613425843) (leaf 0xfedf625e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc8589310)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13e8cc)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 59 [51, 27, 123] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xe61ac32863) (leaf 0x145e84506))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdd5b3364)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xbe16c2b853)) (leaf 0xea1942a835)) (.fork (.fork (leaf 0xe214427811) (leaf 0x134838)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x6d05a)) (.fork (leaf 0xda1ac3282d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xf7de825a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xc157b2f4)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12a64d276)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe7dc838e)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc728e3)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11ae2e26e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e61d439833) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x103e00260)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x122894)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13866927e)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,(up h 58 [50, 42, 26] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 34 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021842c851) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xdb5af24a)) (leaf 0x14227c4d88f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xde19c27847)) (.fork (leaf 0xfa1d439835) (leaf 0x2bd))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ce12266)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x87)) (.fork (leaf 0xe21a433829) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12c8a8)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbd5732e4)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x126645274)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca1d436865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xe5dc4250)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3946a8c5)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11762726c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xba1540e815)) (.fork (leaf 0x1021c437869) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1308b0)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x121812)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x134e624c2)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 12 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe619c31843) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe05b9370)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023f44087d)) (leaf 0xee1cc33857)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11161b434)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11620c05803)) (.fork (leaf 0xfa1b42682d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xfbdf025c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc4d82302)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x13d84a)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xee1bc33863) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12a824)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb4561234)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11ee36270)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x15a29416825)) (.fork (leaf 0x1e61ec39833) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x106e06262)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x123896)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13b66f4dc)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 13 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 59 [57, 51, 43] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 21 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 5 7 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 1 2 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca38c52865)) (.fork (leaf 0x1be17c2b81f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xd95ab248)) (leaf 0x17a2744681d))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x20230440841)) (.fork (leaf 0xf21d439855) (leaf 0x2b5))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10ae0e41a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xd219c32849) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf15db256)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xba56d236)) (leaf 0x3182b04e09011a2284200c)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x124e42274)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca1d434865) (leaf 0x1468dc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe45c124e)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1722dc5a8b3)) (leaf 0x1021e434859)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x115623444)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xffdf825e)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xca58d240)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x133e604be)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 11 6 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 2 7 (by decide))⟩,(low h 70 [69, 72, 66, 78, 86, 6] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 33 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 14 7 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 60 [64, 52, 44] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xe619431823) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xea1cc32863)) (leaf 0xf21dc39857)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110619430)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2402803004003004)) (.fork (leaf 0xfa1b43284d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12e8ac)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xc357f23c)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12c651278)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xee1bc34867) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x10b13f) (leaf 0xe9dcc252)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb255d2b8)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x138840)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1422741081d)) (.fork (leaf 0x1e61dc39833) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x105603262)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd1d9c336)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13a66d280)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 13 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 59 [60, 57, 43] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 35 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 5 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d638c658ab)) (.fork (leaf 0xd619c32863) (leaf 0x144e82286))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdc5b1360)) (leaf 0x13e26c4781f))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xbe16c2784b)) (leaf 0xea1cc2a835)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10de14266)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x5d03a)) (.fork (leaf 0x1d21a432829) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf55e3258)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xbf57723a)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x128649276)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xe6dc638a)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a8d3)) (leaf 0x1021f43d86d)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x118e2a26c)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e61dc3a873) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x102dfe260)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xce595242)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13766727e)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 12 5 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 58 [57, 42, 26] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 4 3 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 62 [61, 64, 54] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c5786f)) (.fork (leaf 0xda19431845) (leaf 0x1458da))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12789e)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c4f88f)) (leaf 0xfe1dc33857)) (.fork (.fork (leaf 0xae15429813) (leaf 0x11361f26a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12222408809)) (.fork (leaf 0xde1ac3384f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xfcdf23e2)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc6d8623e)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13065927a)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x9611421803) (leaf 0xeddd4254)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xb6565234)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1398c2)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x620bc1682b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x108e0a264)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd5da4246)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1418d2)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 59 [63, 51, 43] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 6 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 36 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 1 6 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 25 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x228a3d7c72b0f5b1c2c3a147ab914612fc393871f0ee11e9e44d815f0982156a3d2c89d10fa1aba3cfc15f08f91dbe1ca839109791ca60db889a8e4f1dec3ba84be8e4b108428547198a7213fa381c7d50e051c1e45383e307921c161ac835b09551c0e3ec84be8e03227429c8097044514ee29c853b0d691bf6088811309791b8644e853d0136088a355c90b0d491a9e29e84fe8d471e543cc84ae8d3b13fc1aac35706aa12aa339c76f1145195e1a283410955195603c80e481130fb404480e48ca70d2c1a484aa8c9f0c5c18e84bc8c9b342c68d45678ace2e22325c567170d19162b38b848c87159c5c1431986322a8230ec319153d17ae18c8a9c8bd30c6454d45e786322a620b1c163152517860b18a908ba7058c54745b982c62a322dac163151515262a48a748b67152453945af8a9229c22d6c54914dd16ae2a48a6c8b53002c53245a78ada283a2d2c56d1419167e2b68a0a8b1f15b450445878aae27b22b0c56113b9160e2b089da8acb15944e745718aca27322a7c9bf0ae2153c4d845818ae226b22bfc8930e3115f644b864e8af7225c2cf45799126163a1f2c3e5114d15de1a884aa8aeb0ab4185456f820e22622b3cb7d00022dfa2afc6bb0d7a1afc36084bf0f1e1e4445a455b8366226a2a8c89902060114084454d80f201c22a5c805100e12ba050c5e1014222722a4ca6909a629aa0b1ca87151205860b0864d02c622720b0c1611135150653b88f714f10c6654a84d7152d03e652a8a5311de28a2079ca3d01e628fa005c00b149e28f451f8319001615a42b68a4f01f227fc5078a21001615b42ab8a4f01f2294451a8a3714522874506857513f90c6650988ed142903e651f8a3d13ea23844fb400b8aee03e42b68a110ad2280c2b389f30ac2278c18c85490a9615342a885410016346468b89728017002c4c045418a82263a2a8c55b133115362a889a68a9715344db45498a92271a18cc55f13a903e62b685690aae15842b28a25144e284c50a8a0f13fe28044fa89f713de27744e780f90a9e152c4d789b11356267c18c899c81f326fc4dc89bb01f215ba2bbc56d0ad2155c51c8a3b145215cc5108a0f140215d64f689e511b2279a2b9ca29142623a450a45718ae2266c261899c8ae3152c4cf456f8c3a22622b6ca0509aa281a2b4c5570ace27c22abc5690ada155c2a7854b1382270c4dd89af136226ac4cf8311133915b62b289d08ad315844ef45678ace15942af89d28acf15844f045659392000c4e5456193ae13444ec455f8a92155c4e245498a9a15244da454d8aa215344d245518ab615444cb455b8ab6157c68b8d1512e1157e005897e8ab715044c645578a92153c4d945498a9a15244d1454d8aa215344ca45518aa2155c68a8d1312dd155e005897c8aa315044c5454f8a92152c4d045498a9a15244c9454d8a9a153c6898d1112d9153e005897a8a9b15044c4454b8a9226442a5854d1a1e34344b4454d801625da2a5c541130915262a4854b1a22343c4b5454b801625e22a4c9870a8322544c1400b912225d2004c0091272002a294c009126e002a26ec009126a002a26dc0091266002a26cc0091256002a003c009121e002a002c005118a001a26bc0051186001a26ac0051182001a001c005117e001a000c001117a000a269c0011176000a268c0011172000a261c001116e000a25fc897112622c225ec895112222ba257c893112e22b2255c891112a22aa252c88d00151226394800688f31c9c00344778e4a001a222c7070005110e3828002887f1c0c00144358e02000a219c6fd001510ae32b800688531954003441b8ca6001a20cc6450005105e3218002882b17a400344138bce001a208c5b500050f062d98002876b16bc003437d8b5a001a1bdc5ab000d0de62d4800686c3169c00343478b4a001a18dc58300050c662c08002862315fc001430f800e15f400242e3800e15ec00242dd800e15e400242bf800e15dc00242bd800615d400042bb800615cc00042b9800615c400042b7800615bc00042b5800615b400042b38ace0022158c56500110a8e2b080088507157c00442818aa2002213fc54f001109f62a5800884f31524004427789b6002213ac4d9001109ce26a800884e3106c004426f88320022136c4170011090620a8008847b104c00442218822002210ec2bf000907ae15d800483630ae40024189856e00120bac2b5000905ce159800482e30ac4002416f850600020b6c281000105ae13f800082d309f4000416784f200220b2c2750011053e1398008827305d4002413782e6001209ac171000904ce0b7800481c305b400240df82d6001206bc169000902d60b380048167059400240b1826a0002057c133000102b605a8004815702cc00240a981620012053c0af000902960568004814702ac002406f81520012036c0a7000901ae052800480cf028c002406580de0002031c06d00010186035800080bf0194002405d80c6001202dc05f0009016602e800480af016c002404580b20012016c057000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2262317c4d10b6d18b631a88988c5718ac44c45af8c6622622b5c62d113115963178898893300242b54495892a126445940bf8b5e02fc52e8a5f14aa294c07c8119147a290c51685650b3f284c50a80c5818a229a05fc59f147a26844c880bf0aca28bc50b858f12e225e42c18571130e16044d488cb135526862cf8a3d132228a45168565017f284c05f8a149297227c4a586d4933f150c0af8540933b032406384aa9337226c0a981c10379266644c82650092040a33dcad50cf62b5a4cbc3390ede0dc2084c1091131265605e811701cd261e4c389bc8b3f167c523451d8a3a337a4c9c51d19b926462cf8a4892f325e44f4497192e227e24c7c89d013a263613282228f6f229438a87eb0f6d1d163a288a08f7f32e42668cba898f081c47c820a8973131c25c88b28aff1c543df431f97d60c7c5f641b389a20d140d94477964e1b0c5944435914a0a7421a84770afd1f6e61687db185d262e5b1826b16c1262659a8b37164e2ca458d890d1625256e5f5877d17d9239e3ee88b48d5f1abc44e43c7914e0f1c47383d085db0bb4450491d81ca239407148f1855a121a464c15f09092176382850a8faf22742a180950445166e028859b11311f4e452833907b60dba3d2c7270e2212fa0ddc1bb11351be60ae815b113a1bb444d46f590c2217445a466986720f32330c3cd123a0f1a30ac2970a4e11822d4c7d70fa622d2149c293091e11922d2c0ed119203a22c3c543044515ce44e8231045515b644e85df0f491316262817d094509ae44f856d04d61bd444d456d8df22262202c403080a22642b4c5df0c55155e01981928a9319b433784ae8a83132c4ad43198cd219842574163891a200a086c8a10e5a20b43a540f3913215bc46f810c81e30e4c1c788b281972fac1958bec80171504478831902c6158454285490b4a161c00585570ad215b45328a5314ce284c2b980f11426294c06589e481e327b450080f3142a284c52a8a5313ea27dc0788615113103ce50789fd141a288c51a80f31495161e2c38a1d0b5203e451845a58b5203e42d28a35149a002c53348f18ce22ab22a0cabf157a23c42a08aae91e3158454085e10c3a16ce3388aaa8ac316cc478859f149a15842d28a3691e3298c2cf8a47147a28fc5308a5511e2294a2cfc561146628c42b985658a9e28622b0c54f0b0e287a2a7c59f1312262c2b08565130e153a4c5c97913d526264b889fa930f26244c388991372166c4dd4989914626244c38899137616644dc4989913626ec02a89b8930f26e402889ba930b2dbc0038b7093072ea40028baa93032edc4c08bb717720b344534981914226045db88a705aa2ee24c0c8a30e622ee24bfc97f1132316c2078c5892ff31642058c5a92fb32bc25a8cb08a3b336c28e8cd892f733ec2948cfc8b4f340c0048d048b4b161c51185a712e215a44ff45878b4a25ec4bc858692f725c44fe497993ca021c4f34671954619c444f4977973a0abc5cd4223844622724bac155038206ea4b9c89b038a010c394497193ea027c4fb41b797ca2fd45fb8beb17da2f7c4918bd8836701ec03840b3913606cc05981b68e231c443a547e58fce1f9445a496f8d7e1af4393478380020b1c4b645c58b861714452851907be0a3c1b3477f8efe1e0a4b6c28d050917262e486a48f071e0c25f496b927a259a4b4c79d0b8216da19ac3350efa22824b3c73b07911ed63da88a4866f0cdc19784bc92172274485809509791f866168c2f072e1f844524577869a15da116c22d1139258e4a6882492c30e040b9838692b70ab423e49578ffa1ffc257493d8e5a229c1f188a086bb0d7445341d383a6075425549398dfa00e40734937828a07040cc49358dfa12f401c80ee92670574111492b83aa01c2029c7370e7212ba028c05300a2226a3c9c48f092212f23c6c78d0f2612fa48ac8a50f76255c3de40b5816a04e4241490f8f6e2292485c223045202d447bc235097923be04280e491db1f7c3f184be840b081446a8208896b12d441a88a091d3051c40148e18922051c23348d9854e123c448c48711fa12022cec33d1121014e029859d1145216629e885889db227427e84ed0445234e44f86ef0d1e1b52468c52706cd231647d81b891871ccc3a148c195b62bc245fcb2704722ca245ec93f0c69042e0858898829f053c0b2820091771efc45248a9884222a2221c8a1087e110c3a1485190ea214245cc89b037a23f439444db9986136c6624397985a0e5c61748b7821a2262458c7110f7d22be19e8502820f21d443d88168143226446e8106813f027c0508898915b301c60c48ab98ca1364633487399ca21ca3aec75d11411ae635c889c90ab2154677487390aa33b23fcc8731149102e3fc840b114522a628c8508912b142448384fe8ebb1d743ab8744912717bc2db48918a32140a1e4c3c9114d223628f81d70a0921fe28f850490e70dac48a836c90d332542498c9690b3075c285485791421d0c4ad874090ab33a426e8cea90a724a41e746978d321a5c25748238f46208a428c87b11691a4e34a8693095d20be49383c890471e8425741bd837a226a410c89d0d72254c358481d878e229a40bc7770ef222d23d7c7af11410f2e1e588a6901321cc43c88b49007119448a84668ed7228c3b5895b0ed11f5619c83ce8f67120c48c84848aa713742a947b18806) (ReplayFast.packedGroup 6 0x28ae09f8a2782f21362489c2eb12260bba512c89d046a02541134a238e1a1c223d2c7a51141231613586d4845b227411588e304591ca644d88c50e5123be12988ee9443098413388b2943f22945058a0100fe1fe250ec033018605ec0174a1b8556225a50cc147033102c605880af09fd285e0f081df09552846129807701c9283e1478896941b1bac36b86d4941707040e2876e84bf097c36a415982b21362504c439086e12aa503c4b3029628160c888ff0325280e0cd8a018382071425e49ff810a0d9a4fec8a1052e12cc17449fb8a32142a4fcc09b00ee23a24fbc03b038a065a4fac253027e064a4f9c5f70c5d0fc61f887eb114927c616b82d90955200640087178e421c2214dc29b0e2e22824f7cc3718720e5c4f6cc211816304232cc659113d0206040824d040127ae2468531090d27a607688d701cd279e03f80e88c8b31d4628864493cb30c462049e3981e308a4f0cc0f183d277e5f78c0093532f245ee45d397922f822c7c58f0ba5260e5968b4093032cb45a3497d90822c5a4bdcb01162d25e65808b1c8ce319c457845ab8b562b324bbcab3159924e62d58ac691272acc5634889910e260c59748879082260458c4841908225f458148418ce225ec57946718bce19c456e45e78b56179c564454d89a2004c329854c8b5714742d58ab48e37007400d80bd1271198e331889e8d131e8c2df84d10d12176c44945a39082168a2d0c8890b4116d6443871a8a9f153c4d445818a9e290c2c0897914b514762a785b512ee291226dc4db0a3925fe4bf851c9317136c4c549dd92fe262a4edcc93194127666488ca093af324c64f49d59922327a4e9cc7b1911274663d8c86939f312449549cd985630f24e5cc29187927266158c3a938f30a461d49c5980e306a4e1cbe717f127065f48bf8937f2f9c5fd49bd97d22fea4ddc64317a9159e5a6856693732d3c2b349b7964a2ce24dacb23167126ce5928b3a93632be458649af95f62c3a005c00b15d126ae0058ae69353290c2da454f9352153c50d49a9942e28ba2d3ccf30b4d187667885a68bc333cc67b45b399e233da05fc0bf15a1160e05f8ace801702fc0058ad28ac3160c55b40bf935216cc30e85e1017e158454149a98b062aea4c9c5831571169e67a85a690ab339c42a451d99ae14724c5ccd50a39261e6698992930b33444c944db995a136a4bfccab09b525c6653897092db32944b6492b98ae24aa325cc550c9522ae62988ab12fe317a455c8ab18d5190e5cc86428bd72e5c2f545e9972a17a22e9cb910ba5159e5af85668b732d742dc45ad96b616b22c7cb570b1d260e58a898195fe25f6577897b95b219c656285e78b562ac22daca590b0116ae4bc86710bce16d453d8a570b5519c63388aa492f329044bbca17145515c64d585708c9b26a42b845a78c9a169c4bd8d008b4f169c684464d8c9a25dc4bd8cfe92ef169c68344db89b633044be8cb689b7136c665497192e232fc4be8cb492e3136c664496d92da32f44be8cb292db136c663492b925625fc631492b915631ba325c64b12fe3182325c8ab18d91916322897f18b919164558c688c87190c3228977174d19164c18bb48c8726045e145eb8bd6190c4bb8ba48c87260c5d945eb93022f022f4c5e90bd625dc5d145eb93062ec22f4c981177d174e2e985e912ee2e822f4c983175d174e4c08bbc8acf159c2e9898b16d9174e4c28b7a8b73192c2dc898b16d516e64c28b788b5b19142d6898b16d116b64c28b768b1f190c2c7898b16cd163e4c28b748b07160c2f580bf14fe174a2c1c671155116062c085e90b7216b453e45818ce22a9a2b8c58f12e225e42c185710b02261a207cc4f07ca3132205c40b081e2262388c6bb11421afc36086bd097e1f94388473b80021cb439d896d11411a7629b869c91cf134404b892a8fc330b461787e111cd16de26885bd0b6d171e26885c70b6d26b6453835308021982038c4d100ee01c24d3c8a707b619a2478c53711e104ee2698425028204ea2e2c3590b89269626880b9012e01c24b4c4d112d117be26885ef12d123a6268892a911f1244474428580020a3421182848013002444749a389a2224a48cc38712320e224d0c0a700ce0e124c8c06b01560e1246fc38b11be0e120bbc4d7092205540e0814702ed23ce0ca88f3032d221628389290a050286050810a816f135405b46b78d6e2272359c6b311391ad635a889c8d631ac444e46ff800e1bfa1b3c36711491c2600087088ed3137444245638ed2228a294c5290ac50f461e888a6879f0f3c45343cd879a229a36ac6d5113d17b626a85ec8f7b1ef445247b98f7222922bec1610af9225e00082848bc7027c44b85e28f771eec45245b1800616c23a5c74b11411d263a488a08ee71dcc45147718ee2228a3b6c76d11451366269813a86cb0d94452436986d222921b5c36b11490dbe1b788a4883b136420e436d86da2292465c4d100e10ba617488a0805f130c01741b98372226a173c2e711410b0600282c09117135c0bb41b5836a226a034c00300d1089e113889c845308a444e4225844a227213dc00704f508ae115889c861b0c3445142f185e22282177c2ef11410bae17588a08e831d0445047438e8622823a3c529111518d63a388a086270c4c451430b8616228a319c009111d041608288988207040c44c46318c62))) (q (ReplayFast.packedGroup 6 0x3e428e8b4314792bfe28d8afe8caf229c32b8a8486cb22941b2892506cd2a7e28f836694fb226c0aa81c1037129e626b84be94ef22944338b2a85330a6445049cf85361cac384456194ee2b0c44d8aaf15a215845658ade8f7f1efc54f49938f7e29f24bfc7bf12fd103e20789ce8c8b29e4207864492db1efc4b648ab881e22aa444ca771325163e54a858e8bd32a542f4457194ee15c44448b468bd72a542f549bb952a26ea2c1ca770b052d0653b85608b5715c453b85aa817f29dc05f497d94ee15c44be488794ee15c444349398ae229dc49c4b1d8ae229dc4448b408ce329dc2b886708bcf29dc2b885e68a3b29dc2b8851c81f329dc2b880f8908329dc2b88841163926c600589b0935f002c4d749dd8f7e277226dc7bf09b5262e3df898a92e31efc4b849d394f2274a4e8ca7913a1192e207864a9257103c625892a971f29e463b4b8d94f231e25c5c5f30bea12ba5c4c7ef0e8d0a7605e83d901d10a6e14d829d11492e1e089803701d92e162f985f50a952e0e0ae84d8970312ac2bb8b7f85560e025bec665113d2dee25e8793052a118a4aac15f045520ae45284af16f21c2c4874827917e2cd2366c827105622d2365c6cd0d9612fa075c0eb118e03a23ddc7b912aa1eea5bcc79b0f3a12ba5bbc899017a04225bac39b16e706c425e4a07807a094c5034b71914a0ce43b787f887472c9c1268b2887370e6c1d188b296df0b1c16584aa8cd3229c1ef866896db22941ef87f88cc319844534b6b94aa18f45294581914a30341cb858096d322742a1815f0449252644f894911a52d9e0428087121d235607388d501d52d9603e823504152d8e01e83ed11dd2bee2938afa96c32f6c4518bf517ee2a7618f8bdf178a2f323eac8a707be1f5254bcbf117e60c7c5e289a8929f21544c2887316bd1cbe358894f0d5d153e377868d0a9d1cae395872f095d29fe45383d114de0b3c52b482f905e0f2a4d5c82d1049002e53b89ab00162b44560400b8b06002a53ccc71087631ca53bca77029a29e23dfc7bf114632ec53f8b18952b2a5454e88a4881f103c54b88a096bf33e42d34b5d80d6019c0744b5b8066129c5acc14b03252d5e45285cb0fc61ed25aac537115128660e08a18969f2b4c52284bc899f133c2608824969b0a9c1c888de9687295408c8a52967f0ab41fe838a94cb299444e4b3b80962ce2441c87d1106142259cc033005d2a1654288a6965f18c41b0862a965b21f42a2838a9657229414d85cd121d0c6618c889a806300c4020802e964b13042514ab1905a2ac2151c46308c20a8c53a4b238bb2268a58cc83d113520d645088350e892c5e14787ec8fe3228c41e85970ac511e63a284790e851fb6154889687df1fb43f883ef11411fb63f688a4962b00d40174073811e01ca586c8a705a22c0e1fe83c6960311f424282a7026e12f2389c8a10e4e12fc389874a86430c8425e4aff8a72142a046c08d00e521e653a8484801321e40044afb810a2ae2579cc8d19312bc60aa84910f652bbe59386c516512ba60aa888a8b0330446108c328a9f176435740f98a9e03e42c04ae780fe2802326c03f0b160392170c2df05c2064a2b8c64d007e15c256ec72714d52b6e5e68bde80b703a4072899100b612f256cc0e900b60392569c8a500fe0e543fc4ad195aa072456b4acf985a0e9c6174acd897a280401b8a46922f120448b8484959312ac0b58460958f31fc6464ac59132027408146c78d8e12fa55fc07d0f252ac625a8ab0957b2bf45824abb8066291a55cc14b04052ade28d850a956b20145554ab3964e1b1c59448ed985a23b46174ab18296119a20dc6b508361aba004c83b0011105645d8415121d2ab6155847c95571c2c3844aa9899e226a553c531091a1202552c2d3059e12aa551c091016d2566451876d12b219ca550c5930ed92a6654c84ae953f322c43489d5191e326c53e4a9d97160a745c64a9b8f26120a54cc00109552a5e62683f1189d2a565c5829b171929d62468a74952721f42ef856d08361ad2360c6bb0d8122c63ef88b09523228438a810c951f29545298a8d824e04b425e4a8b85562242360c6c111692a266128c3680e701cc4654a87809a287238fc8a30e4e12fc38f8772950b0f7c1e44a839906323c64d4a8188060f1a53fccb9099e32ea53ec9dd12e221544c285b310e6187253dc495097929d624588b294e70de41be856a94e31afc25f4a6f914e0f3448f83c894db2c1458d4a6b8e8a255431a4a698b8618ba533c48b09761212532c6bf0bae1ad2531c5bf0c5d250e21584290d6d18b631689430ac92986450882d14bf1c541bdc74306f61d2a52ec51f0a01131625384c494b7229438a8871121d29662ed862e931f22742a1815f131d085e10a82170ab51ede45288710f6d295e06080c309550a6614d82991149294644e8095044a02a405280ea907320e441388248453089c47d8228949f03040618a08949b07840ef89f0949728840dd482188fa0e040b0809f1041292615787cf070120a641c88291049291e0ca88f503352916452829507220dba521c131025e22ca520c53d111928ee4a486d4947307740ed89f084af095c36a4a37913a08cc0a9822c830306042554a35884a108c2554a33806623ba0e9c4ab03a628aa518c7fb0a6e2252517c13f02b61362516c0c1142127e61a880c113f1) (q (ReplayFast.packedGroup 6 0x5045b7438387060e02492c88f194d0e0e4928382994f1dbc5a68387012612f2652c14108c12a561b380a706dd26e645285cd194905760ae813a8b5b2a542d6458f952a163a2dcca950b7124b654a89b88acf2a542b3445f8a4e052c22f892d08c132964528867121d328625581411005327e2a18095070929e653c84bc900728d43c98802805f0324024802e95cf0dbc1b5829115cd324e2878515189d324615688f101ae11f2644c03713d12a0e54a8b0b121a2c7c2b38abd1505321e1c5806f070106de5f281b6990b07741ab809900e1320e0a4849108cd2d7e6088c27139a30ec4ea89dd10aa2d7c439898512e2326c6478bd5188230dc4f78c7b8fb6307255ecb35122211dc55e4c79869e142263bc52704051e1e5f5878717d931d645f8b308a2f145c29440cb97d62fb4065832098e701f40774c7181ae121a637c13308d131b62ed862a954701f45514231846e08c44594c6b899a315a614c01700220d523c6cbeb0f1a2fb25ffc8a30996013c1854b53822230a25a8c4cb11452b8e2658c56952b2d4c12d8b50817f2a5405f8903159502fe05f8ae292072b5456b8ac312062b025fecbff06a62ff2634c55d18cf0d0c542463f8c7e190425f4c658be22262631c03f04a6066a630c7210b2a12ba62fc5df165d31761e983e707b222ca333c667113d0db60b8817306d9316e10e81eb06d919562558a570ca93166150889698af14e43cf4c5587da00f448e454d97c21532629c5f70bf212ba628c8a3009e100c1854c4f838e070c4594c4d8ff61a5c42d4c2b8b8218ba611cc1f184630ac05b4c478a82132c156892d08fd30f6022805f03692f5e61b8c4117a92f4e557897715be2b845688ac111252f461f288a0971b1bbc2f88630962f22ac02acc33186a1f6c60e89e080a30154028889886a70d4c4534ae587c222ca4dbcb2704922ca246dc8a506da236c1b749b38a6e10ec2a0490d936e26cc5938b29163e2c4c4868b1093a714ac431834893a317dc2fc854a8b3f28f42cf80f88727226c1c9838f1416292a207c40f13a524ae49589d28bd324ac4e845ad8b5a17a22c1c58315c52a5605f8ae493a72e344e94643971a32122f5c5eb152a190c5eb4aa98bd62f4a41fc5eb17a1192e623864a899b1334451883f1551279600a8c3c939f0aec4f242cd85720b3214cc2bd100a014c4e782990e1128c621d8a3086830b3c1a08b1697731e5c5dc4c4b869e229a4ffc8a50a4e27fa2a3c87d113a151c4aa4b3b81762cea618c8a707fa0b141e74a939526227255ac733156929262a28a48941b283444f48018f422002535c6850b8627ca517c179145d283e21182ab141d232629c88c88a9b00342a647f3809230c2161c43705851eee3dd88a48a9f153c44e40098fe6002251dca6b11411e0e211834d05561e0a2e7ca3b113d16ee34285cf0b7627ca489c913114125de44489768e5f1cbc44e4c498e2a20b43a1427584ea22ca622c8970955310e38a88a0988331143254c3d94121fb24d1c4ad091611a23f8c79718790c6644d88a306321fc2437c5c113450c6639083188e8f21bc3a34c3d8a962ee643386818d022ee2216c42d085e12aa467c8990212233c0854c3b881e2742618c0bb02f62ce22ccc5e70ce223045688ac080ab01542cc889a9857019c0368206985301f42d24b8f986622ae5c78c43115508a6114889c9847029c0568206983f028c054820698371a3434584ae9547008400f801911ee2a8a60cc021003e2a3a607c6ef113127964ab870f0e11248e451895b11410cd65f5892317d90ca619a8329114519164f286449813227c37486d90da9301e39684b5104930060cd88cd03311cc62488157122d0b5633f85dd14c50b363518a6882570b5416688a30e622282092ca75024a04ac3c94209840602941044bfb913a2c4423b8bf996362cc25b0c527010a0832595ca2916552a0e4dd8b49138616e445685eb138e2f442078be313a22fd44ea8c0513ba305442a8c2516be30dc4398c45130a192c4b88b8d150506de0db8b6092eb25d444d4bef973a2802551c6fd154523de11988f697d300f412980e2966f0d0c28f850a946711f40ba848493130f7c0618a32869314e40eb888485870d2414582c30fd9045608a8117092a1bf2488cb3713122c4458d46cb95de2acc25f42eb964e1b2c59441cf91420bb448882ea839b07340e788b297cf02644654be1817202ec2554bdd986e326c6228c8f0c962f565c68c8297971b7c41b8746979324441b54bc382ba245a5e0c4c108f92efe2608484977b229414a88d691cb040c472810497771a3c5dcc87d10b52ede15788de91af22941b788d706d12ed614a84bc976702741c34bb18d0e219c42d4baf80060e8425e4bad82b611f25d5c89b0086098c0de48dd913a08ac46e82269753226c0dc88cf03752e9e09f8ba584a6080a391c72308f905960b280f0974709942ad4b9f90fa2e7a5d0c94b0daa09ac0de4b9f970622725cec56f00d6040a2a8cb970aa2258425e4b9b97b2228c5f88bf312b62f1c4d44b998cca226a244c74b06f6122425f4b9791320444049810883a3039405180e683972b5456b81cb03a212f25cac09d0701037e0c980df0329250644c8565128216ba070c20301c2081a5c9c115022e22ca2cdc21d0979015602a859b11452e4605480a304012d1e1ef88a69657) (ReplayFast.packedGroup 6 0x35465168b6e944319f436e86d488db0e9c3ef4375880222642f883f50cde132425d85370a92354444e81d7046208a4116809f06ea288461585110aa61a5c236888484ab15541f082549aef35442a44d7594120d226b9c4210f2611aa6b8c8a1007a34825a8cb5111352dfe20083ce86ab14dc255835516fd2b7e56f8af485cf0b9c1744d6f96de286a65dc577197535b62108cfa86af0d5c6a948af8a3e22ba6b5c2ad0aee1fb465d4d69896611aa4f2c35513ca12aa2e8cbf118050bd626b863e85cf0bd417345b78ba216da6b3c899159a1bf46974d65825e18c2196c32d0461358e5a080bf15ee2c2c4138cdd18362c1c5098d61912623026afc085132d357637786b49ab7076c0ee84aa942703e45098b23147d3566453834f1605355e0a2819a96072c0c4534d55807e00f43a1412b8256229a1f5c3eb05e1354e04c83808f4b1fa43d24d518d1a2c8a64bc9050449127624e8c9697cf26745f34d4f91822c1a6a6c9ab104a12d42304ae595ca0bc26a5c8c112f535266168c2f159e1f7a6a3c96d1a8b261c43947e3979e2f7a3efc7e30fbd350e5f88c03182109de139827703312a5e54b8c029a17218c68540059a0a00143654cf3960e33ca6a0c665113d34fe2d68b07168a33ce5888bfb163633ca69ecc21171d34ee431885a91972d142d6407580ea232a69cc38b190e166a4cccc8f193623364b8894e8a5f02744cc42f185e2228213fc52f04fe0e2a28bc52f0a22141212ac2550a2d0bc617888cd05dd34de28d814b096610b42304d35896633ea699c0c70132040a24fc4b519f5127624e849f09791e9639387a48b1316243a24abf91aa00dc55f80ea905f20bc45342ed9826308402a82ed186534c612881949a5f024c4674d278e2a20b46934d2d84c615ba2c8c1df02b10fce2d08590815f02bc230425984b20fcc28b481d8e0a2072695c4af1a53176c5354c6d863e2f1218cc8991136228c18c85970fea31b2693c649102134964d489de9a471f643dd4d2191420f8c1744d1f91ca226251bc65d113d242e44c87f50bbe18c226cca371215050e0a184d88d4f0d3c3534d178d1a345a68ec34f114d346e5c980f29a33014c3874d178bba30aa345c68b0d1a014c60d89571a290fbe1f783ca8e1f1c3c3fe87169a2b1c3c38b4a5b8b9a296a689c7e90e2a1d0a18cc319114534462e085db13e5343e56784bd1a1b30b41d08c2e99bf076c66f4a9797b6228c5e78bdf152d1fde3fb8632975f30b46178acf175e23b2591c5c11645342e38a890e9a131c3c4874d078e1e2002682cb2715da2ca2681ccdf09550c66029831899bf04fc26c4bfd869e225252ec34314b91e9651d85890f4924fe0ab888a8633228c3fa831890571fa44154773985a0e746174673914619cc49f877296bf19fc5914b2b8f0212fa286c50d0a5a1422176c397181509d64c2887284830ba4176824104e92c76286851311652c3e1a78b0c9427284c5954a8399be2d7a47ccbfd19be2a0a3dfccdf0c861efa2ccc8f9142616624c9ccdf1325277e5fe89de8ae3284c47c8570938b2ff44e248ad97fa22b22d5ca130b5525f650988f912f9221e50988f9110d24e6509893895f3284c47c8b1c8ce3284c47c867081f3284c07c48c191f22302420c8f9142621024d8c8f91361002e47c800b15f22c3a42accdf10a921ce66f887298072ff46014af791f22bda57ac8f915e930165fe8c049a03229c57288b307ea0f42127c24f0386066252dc7e914b511ae0a5851b08d522f645e863092131424484850091d70f2447583d094e31af45384cff8282136267ec0c50da900be01a802e99f7052c28d84609317267440e494f99be262c4a74cf9917e2c4267bc007116533d6332889a99e72ccc57e897a99e300b418a4cef8c1e1d0a676c8f9142624e456888c0930326042d64ce9807a33a2675c03f01c533a60a08ce78966064a672c2ab0709087610e81390979017e022805f117108b644e815f045905463fd89aa827b054409e84d899c7228425982e698ef052c63b4ce197b20cd45ed4cdf99c2151467149af91f22bdc4d74cdd9642244266dc26b0da92bb6126824909792bae453812b018a20741fe896b114519ae335817f113505660a0815891f32bac0ec8aec904f22745898b1f104d1a4628c83430a01076644f869103b22272342c68509fd119623488f908c933661f888a099af017c25e4cd5914e0f8c6624cd38a7a2daa668c4011131060e5ea8c8e8303060c0c04ccd9306163a471c2970a3211a21c4c38911c60e2a665cb0517f12d960a5825316c9248645383cf12420f32664c147032d331e4538403017a0f2a662c8a7080602f41e745e79426226451f8b430bcd28565bc88a48a3b284c28e8b2a9427284c0628a1498eb2c1c58d8c74998720fc5f147b5914a1fa42e687b49983229c1ef8cbf817a0f3265ec7330e6a12ba65dc4ab01360e025b5c4270aba24be1a78ab68d0b24bc28246838d061a14257451d8a3a03e45b58a3e8f73021c04287b8997328241568bac995b00ec02b819695cb0f5c5724a79812632b23efc3a10fbe29e265bc03f007a1d22658c11319112e562a18b94976b2ed43b78cb1097932d61ca8093123132ce44f86dd129532c63c982c08edb102c3b6433797d60cdc5f64caf8b5a2cc45a24cad874e2462655c33b095504d609a84bc9953)))) (q (q (ReplayFast.packedGroup 6 0x25721f2c3e510a60fba4aec705085a119219ac8a7069e0cd2379cb31130116b645383431735127e24f8c74865b0cb447b43199136226437983188ae315c42d647418e9225743a04cf78a7a136255cc51b15711b9e3f488310dcd260e460897890e725f445f89828dcf1b9c3a347e197aa31fc6478c8d193632644b88872889b1dcc67b87e0888f111c2268d1b8332231c0cb45618ac22bd2601c2af190d2f4e5e98af497e72fcc6014d03905a19b43378cbd1b1533462f886ef144132fe37e88ce995332a44fb449f893e2cc25f8c543055a0ff46b582cf19752eae453833917370f6c1e74b8790621b9c5c44b5191b22b325a4c4ab16572dbc58a4abf854e237a515c40101fe0e024c3c7fb13550bd652a8a5305ea2a3a439c4db12da21544c385e110e6169a1abc40906ad0d7e1af83cc93330fd4459446988d223d423141cd839a12f2375c6eb0da924be5528d5891cb16442a445298962144c1f3825d0a5121660288a1c8fbf044c0e280688b231764535457b8cda152465e8aaa893f11dc589415982b2163a232c1790b210f0e1328102877f190c4ea899886eb027413288e4866b100465f4241838634c211ec643191d07ce06285f119a219820f3c0510af505666a58982829f2fac5f68787165500d601a824081032abc44d8ac315a23582014cc03066a2e6a012c081113a075c44f814f0cde079c4028697084235e42c686651136020444e854311b2152c0a589af0a4a132447e84bb0cda19ac4538159131e15cc51288991166280462983750f2624bc1fa84d111fa052c11e83c50786286c2558025005207cc0cd423d847a0efc0188576847b150c2388389070208f4137809f0bde2afa1bac14b08c6146a14ecbdf0ba107ce12d8ba083cf35e444f84210cca226c26588a30e5a133424f414f8102229c44e84210a360d22040cd79113e0dd42c684210fbe1334332866b0cde226c29b84bb09961324451872d093e152c46c88a708ca02040f9834f1af2227c1ba858d0fbe052c210866b0cca226c26588a3099a1cb424f866f0a9614dc46c88a70d1e1194040825309a2132447e84bb0a4a26bc37789d10bb229a42e3814f08022e4c5c3829d01da35fc4598c4f00662a2c2318263095609ec0f38a2a829f226c26484bb0a4a052c4d7885908160fd431588b3189e014445c814f0a35216612984c90a4a052c4d783cd07b2313c0cd80371afe118c28d41f384a614940a589af113210045c98d67092205dc23181f304860a74459408184a6052c34780c5017a226437785d913e629a428d834f1092216423186b5092202045664465913e199444d8375099a35e42c684210996228c396849f114e1324232834e8a4b052c258852508c126be290848d08c51f7e4538929113e0dd42668d790b1a052c4d784cb11461cb4210849f100a152429b88d909a219ac3ef88fd114e0ac42328253169210046c78b511af2227c1ba89af0296132c451872d0842133424f8253100a152434789d10bb229ac2e3869296a3359c24881771516118c0f38d029693094c0a5868f113227442ec8a6b0b8e1a4a5a2ccf3117e2cc2349c4f709c6080a232c66f0a6e20142a488150cd619943478b850d26334423247df914e0f0c1e289af0842286c47e866b14ae337a232c8d90b6e132c451872d11fa12ec0a586930b8230ac44c809f07022464238846508c612cc258852b0a42149c3d287bb05ba29e41ce87df14022eac45949af913e199444d49859a3622622c6c4cd0ff626ac332872d16a10dd62108d950cd60ac46bc889f084214dc6678aaf168202fc651814b0a36361c453834f0aaa22141a48b3d03b207740ed8b110b1a35e444f84210a3613346c388a706922c4429b888503b607740ec8b3d0aaa0d3c4348ccf183a2abc5a080bf15ee26bc65187150cca226c561856109962b4457a88a317b22c2c396895b121a2c7c4d58c8b11b230fc2b38abd0cde1ff44ab8b4914260dd42dc8893145217ac4608253140e270c6798bc5168a20fc2d68be3179a2fd45ef8c0517e227146018c17184a27344f78c41125627544ee88550bc2169c439898512e2326c647864311560bb44ef89a90b1e36346c784ab1516361450d458d98fa35b44d18463096a12cc238848f091a2f14332889b0ac2132c57a88a312b636442c6889b09962f64246847308e2322c43482b1183a2bdc4d7840111be35fc5d588b301e20e746058c2f187e23e22c6c8991b261fa437785f11aee095c2c687ae9b2736141298a1b1b26066a6cacbfd114d364e01984aa8b1b16340cd4d919402313c1fa8c869b1f1fcc01983b703a22b726c6c899147a17645358afd12f62be44c189b7151d361e28d84210a6e229c1a783c5110a286c0ed8a5695bb280452347bd89ae2b721bac4d10cde306c25d8555069e0ac43f485f31aee170461583751132027c1aa88cf12320124137810304c622cc6c383a50f79362e4ab88249b13229c1a783c51436199444d88fd19be295a6a9c4011aa5361e19c80f11231339e01e8ce697fb14dc5fe4b3b867203c41c5459f9676167a6c2c2b1076e0eec55f8d7f1b0704a40924693900a1a4c591854a9b03124408a8abe9aff11c423784911a71127e4d5849f104915ce44e82610ae535f645383e3149e20ba6a8c8a1007a0f8c6a88d709af72d242dc4d799142227c3328a071135) (q (ReplayFast.packedGroup 6 0x4b64518bd9180e19bc335866519be226c1b88bc5167a2abc5a080bf00162c24486885512b6270c5618acb11362b4456f8b05164224446bd883f17c62fd44e2872d0fb61fa461f83b91a2a15242a5870b0f5e0d24281837b0e962c440ec877516361b2c59888cb179a2f7c2e88af7139230ec4ea812d010203e451f85f10dde0a82096cc3f0fd2256c3968bc50fb6328c68a85490a961c2c667834906f61d2c4ee8b110eea17844bd86cb0b4e333413a89a912e2277c64d8c1302590ee644e81d70692152c5c2884f1856344404f898d11310dc61298acd00fa2e44100824511660f6407583c5112e295a150c60f0da904b66478c2717ad046631d8009113e009426682b1114e163441685c10aaa19bc68186650576226c47e84cb0976228c3968421025a1a0c2e187b71a52226405e825307d600fc51d89d30eea1dec69488990b8621c438a85dd12de29a436886a50c921c0c57387b9023104b644f8009114e10842c68a1d004a1f6c44f80090c762f14332889b09962f64451895b155e19bc2668d03114e1704514851d12ee2b4456f8ac30576358c5a080bf00162c2c4868b3d1af617ac4e1883f17c62fd44e28081160e2bf44bc8b4511962f345ef85d115ee2724396842111fa19ac66f8253097613442c68ccf1252155438a882d19460ac434585dd06e21fd42fb86ef13e616dc2e386d5025a134449485550e2a02f415083b707e21fcc1bd8d5509561c4c0768c590e0104b6597862b0c621c7c028843309ae0efc1db83b907e22ce40968d55095603b462c895c877f362407280e91aaa00fc52187e70f5228ec26e8751102e22043e843719916256c56884d1167a28a44948555178a2abc44c8a3f017a2d0c1b883b70fe6286c2554371987e16f44d489df1826309c61b8c4106e2103c60589e3186621a41df4a1d913a146c1a449d3913a14e40eb834903ee237208cc11901d1257609384bc8e03135c37e43bf91560efa1b8c2530a3e02141b8870101d205145c9828104011c0628f808506e203a45c983ad0df916f657e8887199a33e44ae42a189a2021c2de80e501d200cc01f8b93095628ec296872709ae045437e82a1112118ee44f8665140e226a2e0c7e90e2a16342668d031a2a170444e84210c751b3628f83488c770d244e9851f121d18e644e86650e1e226a1f5c0bd04a623540728b9303e20cc21ebc89d03ae08c446e40099142227c01282b1180a094c3358665113623f426584bb11460bec26888a70aaa24a41eb80091142009444f86651136132c4518c0505f60aec45389290aaa12ec47e866b0cde0ac434585dd182e07bc1e284b31ae10f5e44e85390e1e075c118822b034206bc6008a1d027e282450d84aa83df0f8c2688253007a074407288d5010e27cc44c8b93005e282466f833116de12ac0f78c59140508c6450832d07d608c2198c52d0a222212004c009113e031445080250562301433786651136132c25d88a3114e0bec2aa83c507720aec68a82f1113a14e40eb832d0452027c615869718290cb6118833106590bee3368d190a91088644e82650e01002665c889d0a72229c49485551142227c01282b1180a075c17d80090cca227a004c89b11fa12ec2b9866d0cde19ac387822107ae08c445987fb0452237411584dd013e226413587f50be2002431886390c761b34267873700a61a5c615470f82560b2c163870f0a92134468bca0903a50f5e44e853911fa075c2b984bb1142088411888b3045208ac28881af06922c5404d8a08844322841eb83cf04420bc217dc8a7114224a445182c505f60f8c1e74cb9913e009445388a1180a345c65c8929114204ac39b8d77113210041f183ce9a2f227c45184cb0cca226a68ac5f31a2d32e6336870f0a922e2c68b4c1790c621f462642fb91420b1417d83b105e130562108d690a3611bc4424c05884234d2466c643191e21a464d89db11992d2e60588f88fdb0d643f64ae7897e1c0c2f6492d914a0fb457343e587ca229a007c013001e32e22a6c013002a15322f5c92d0bd5159e2b385ea937724b44dd48558ace26ea2f0c8550bc116ce42a85b2938b30144e24af7980a305a57acc051829160e2c18af6817f02fc57b45b9969616e2570cae115e923e600588f89a170f7c6af47a58f4a2282679c92f114d336e6bc88a699ab33544534b7f96fe229a669cc67114d334668588a4990b34cc44c4a219442227a634c7951a2904b601b812d01d92e360eb8cd296bf31a44534b25971a22624e7c2b7139d0b3615a82cc85330aec14c441f883e05f42538b24816f02dc453452999a2227a232c42f08c912de2aa852884ab12dc12a4ab58b7e2d7a52dca5b114923ae47588a68847031466d40b9817232121a0c4230681283e3cd8ab486770cec507449f893e33ca176c2ed0b010876056821c98eb31d46794873806e044c0e2804300d1163e439858e8f6f0f7c3db4d79868633026b5c81710d61f02696c899172634b44594d6191322e4c5bb420383ba01dc1014d3180ee269266ac34307be29ba607c0bd181e1b5214fc29f112d325637e856e805f0b2c01748e780f6239a5cdc1df03c22dba5bfc34f16fd27d60bc89f4811717745344075811601d257cc17b02f212aa4aecaf90b1d02de16283e319aa24a4663402f82f600ba041c083016d127624e8c9490a72cf446543ef86b6) (ReplayFast.packedGroup 6 0x2c4330840b07ea22846b882cb07c600f444c84c90976094c5fe8259045627d46a88a090a2e01c42f880771166027c6b280ee89ff04ac3968d70816314dc0628a4f016213fc12d81d9181d25762668897116e35b41ae882d14622092058c0c1007a02c45b78a1b14ad02c60bc80b10325251601e83e301cd24863ce879b0a9124760bd855692231e743cd8548916f03d46b6489789821752440c3d907ea248243fc8170ce521ae39688a08bcf28a42f347f780361fb23dac95f0f691fb600c801d15991f465fa89c48f73302c4f047af8e5a261a3d4c4210a6e140a3b4c5bd12fa1da23bac95b178d1da623b8ccc8e1f310c3a147098e2a1d32380c8a317b2256c692446f8842146c23788948dcf2e2c51046d180c60e0234bc8a707b20fe41e6444d985e0e94226468b87b229d2340c3e3186118ee450872d0f4918e64518bdb063e0a72237c46f08d1187616787ec8bc3094c5ac45d5913e199444d45c78fd226e22e0c5d50d71169e2f085a68b67024c08545a993aa30444c98c2717b915ce0ec868709fd13b60ef815c81eb03d426084ec87730d3c1dc4547855e0e12288c5d90c55141e0eb8b368a0321c420a44ed9136199444f43b988020ee2244c8990f6e0cd220ac5cb1a450e8620a8489117507361d081cc88f72aa45f1447383c226921ebc9450d710ee629e8bb2873b19f453886a4866316cc30e432d97f6232a18cc5cb0bae17b20d7ca5d126206ba178c9310a010bae16382cb1a2d0ae63fe8c6884e3094c0f8891c84ab03e4449423797c608c65fa8af48457077450481dd03b62dbc255870508e5081e1ed88ea83df0d3c17541af868621fa096cc81191a32744b884db0b6604b430e40f5913e03d4210858d00122ff4453418d807a0f8c07240f5899a009400488a1007a08dc44f88a707c606bc43187fb065a2eec451889d073a0bec26882b50cd61994626889b0976132447e81ef1a52226405e8265005e18e45048d71096a20944b383cb0e0e13f42768b9f01ea063407341ef8cca226c1ce8863056a313434c82b9113a14e445083e3007a094c12a81d70e1e0f5c11888990a8e314c3fa85db04d6171c31880e308f6081a0d7c8a7113e08dc0128009077206bc012889f0772228c17d82b5114e08dc004868b0bba07ba0d7c89d0a72228c17d82b903ae06bc06280bd0186293c18c8895145e1c120d7c89d03ae228412a8539007a228c17d84d107c623543358665113612ec26488fd0e1e15cc178823104e208ac45981af06622c54504447b8a22290a0f7c4d1114219ac332889b0976132447e81ef0186293c66f8a570e0a2dbc239c89708f622520f7c25504a613441f1803d01ce03940f7808713e622645c9802f0a5a14443828a0903b6141a1dcc89f0996199444d42e794aa290c5294237913e228401e8025077208dc45388a307c60b9a1dcc89f004a229c1dc889f0996199444d43b991460bec68a82a111390cb645082e789660b9a11bc39d10c61fec5dd889d0a72229c450825503ae19b433786650a922e2c34b889b12d212ec26488fd0ae61c3c04f8229114208dc1968ae4873b1cdc68342eb8a6e13fa110c5d117e61e1c4d482eb199907361d3839d039900262508008825b35144b68869193104865e283708233278c58b409195fa2c144bc8b4480130ac4012889f0012046421088a7025a0ee445181210b82138c27b846908e211cc0488d290b6e1522048c42108d2124444e85391252155444c80bd022a19ac332815d1136099411083eb04460eec04885a88b83048444e82a1114d16de3908a0e8b5310cc05044dd984e30da219c0430f250fae3f98c44824304b445389290aaa0464210889f004a0ac409084e310ce1a0427b880508d223942388473113219ac33285490276226c2688d15017a123c1298d8107d603246c743eb876e3112090c51b02410efe157889082432abc1df8a290a3a25dc667812d08ee00241dc88a312b61cb45ec88a7167a24a408c8869084231f431d8bc5113e00943ed84cd19460ac45a080bf001611a4238846f091e322c24884930a062a3c332889b158602045688adf16162c1c4868b21122221546bd89c3107e2f8c5fa89c502421bbc1bd87f511ca30fc39086730ed60fac30f8a3d10822cc44658bcd17be174457b89c9187627544ee85e10b4e09d44b88c9b191e2f546208c37184e304c4ef89a9199a25f41508b1087d71de4377867d141a1b5436f85a907d50486568842108d2124424689a3145211dc451895b17b22cf449485550fb6226451f80bd022a30fc090846504ca08640f08d61116e0eec0248c4487d725bc40b886b10ee1da21dfc89f025a0ee445180251a2a002437385cd0fd219f4396863b0a921c2c3908709102a1d2c3d787790c02302451086f10b5235aa090caaf168202fc0058acb15be2c2c486885513862c1c59089111af620fc5f18bf5138a21a463e8b1117f6232c5e68bdf0ba22bdc4e48c3b13aa27742f085a704ea25c464d8c8f17aa310461b8c271822304c60589df135233344be8a5514a630640a5812116f50ee644f84cb0cca226a1bdc8810fed0dc62e985d117e6256c5ed89a88543108428d8348825b229c4948555023221a42108c7d0c76002444f84cd004a0ac457e8d6d0296146c25a8273135e11a4238846f08e6123c6458491025a227c26586651135))) (q (q (ReplayFast.packedGroup 6 0x52c2f088ff032106d647f81b4976703141e74ba5872a0daa5cfc3df198911ce03c8472972b28245aec2a515c52d6e61389cd187627544ee85a704ea25c45accc9b191e2f546208b4b872e30da5a2c401114d2ce64168962966f227c2f88cb2965f2b7c33d8bd2964331c423e4b178a722f0a4afc6fd022a257a579c55d114d259e4b384bc850f0a1c62c4ae7983a27bc6208c8b18fa2f5464789db10d21062572c09111952a4e4ea8418950330d445549e99136280425e81551751037e06f89e894d328040dd49e98dfa27a252fc1c114021bf4404c07f01d51bd640486f4839b0e940e641538382054c0dd45b3913204442d9478980f203aa24fc1c1038a2804153849e8a9b02642a6472f84d6097a37ac6f510b51b0644e86ef0e5d157e36087890abd2976055806b070d0da64528bc906d1290e444889b15862b2c3584a33960a209c5908abc9463007c00c80930ede0e1a49fc4a7029628040be8d1a8f8317343f487c08fd71fac5e848338f2612f447b893e833312d44198198945f0ff4290c2ad190d0b9e29082e6811f023c2554a1d9132024c48c80ab0209127e69c8890812314744448acb15be2c1c420849f0121284e1558b94929f326c4b8894e93eb226c0dd8a331401277e44e86ef152526fe0e28037148d26e63f583df074111362268c2c935f026446743c39132044469740979132025c1e149ad80ee15421fcc40707f2313a4d2c0490955263644c8a3f168624e2312cbc50e01040e04f86250205262e12d814b0325261e52380df19ad222e44588a692f7094c5ad4979838a011c39448cd8ede282c66448c1946a224208ec8990f2629d40218263023a15ba443c08504a631522deca29113228fc5a185bc8ae3322c46640918a3a22245658adf112623040488afd110e15c467c89808f1732f44e784ae8d831b043c5855e8a0714e428149678f26257e152848692bb0ff4023804d0aee34e20a4c1490922118a2c3c89d02be161a4aac2050a2d15460a58ba48657229c2ae855086430cac190495198de118203ac0750955250e0eb889c80eb356c5f0807492432d74467456d82c215b247cc15f11390636129818c91cb026c24e48b784d2126244bc2a5062e0c52215c42b07ae250a445ca57079121ae52f88a08a2f23dc28b84bc8fdb099444e47e1933a0f3a3c3ca57079d04ce099820085cf091c100427d991621a4579424b8d4634aa0c3c18705cd04de06b81371751091e1258247097909e613c827d11151b2e44e826509391ace0ed8a2e8d632b4456f43259132013c19483251a59192629b8c9086bb0d7445345d58d621acc4a8889c8b730774038456980fa03b22a8c8a705a22a0228bc07d18451286028804f0c55127644e853902be088a238c89d0a722552237ccf7113911ae5828bf9119506163778568816722640598c94828706140ed815b0285003e29b800e831305c40c4830c888b05542488916840b08cc1024419983a0bb44f788ab0c961f821aec40313150b9e0c284aa840b052410242b1809e100c628877d06290a0e3fd8bba84e7226405e889904ca02742008550849f2f6445189c3137e2fac5f6878717c61e0441f86cb01632cc42dc40098baa132c004407392f6147404040358fd233ba004c00906ba02c4158889f0baa248403988a702fe155447e88a10966108460a814b19be35a40ee824f034a2dbc2468034834b35bc25540739146133444f8009016212841ae85d500e6301c21d8445083205fc33785490d46229c26882e711fa14dc66f8253050609cc158844b11b22a2c2558a570066291c0e181a514020e6c59c807d076e0eec077806b12310b9e2ea84cd113e02c400484a100e6228c60388a704a62cf45688aaf168219945618acb15be106433786a3183a30fc0bf843b12b624846678ca317b22c4444e80bf18fa34d428d87f7178a11a464588690f2612445678d0b169501ce12988a312b6227c00480b1094224846678ca317b20d7415885d515a22c4444e8aaf168202fc503851b02962f140bf86650cda19bc49b87f70326066456186a300662b2c60e88a7187e2b7c68785551a162cf46058073099a13fc21d8d730a6e11ac0108471091a3642039cc7d19f6322c278842d11f20304039849c81eb03e428e8a3f0a5228a2004c0090163175405880f50996228c259886a81eb1754265889f0a2e03d43cc87950a9103d6453834f01e908de4028548836f20fc11b40f5899a227c44b80b1096a145c07a84b3187e228c450895b114e2f1443484b111ea31f42ea84c917b2209421d87db04e6328c5688b11113a2abc5a080bf001614dc237851b135e1a3c645880508d22cf446c817f0cca19bc2a484911586284c68a8acb010228a456f8c7505ce094c56687ed1616358c2dc88cb0746342c48689bb107e2f3460589c3036e2f7c4568af50ba227246088c3b184e275461b8c4117aa323c64d897109b60cc46a2896d1932323463f88ab1866278c3808ccd12f625f457e88e5147d145e2ea84cb1146145c39680b10966228228bc897004a0d7405884b5099a227c4908825087614dc44a439d85ba19241ce44ff905a1cb441240b18baa132c05842598c7a03ba115c5f1144102c62668897116e228c6b688a709fe0d7405880bd135a22844168a31104902c644f889d11321bbc2ea88b7114e0d74490895d1142) (ReplayFast.packedGroup 6 0x2c6c5988b29164e1b245598aef0be21bbc00088131036152461485d9017600f45018287058e229a087c8a10e8a1d0c393829b0c3a228a05dc8a108f21d1425f878f0f220de445a84a50c6d012e05d80490096226c41e88a2817702ec266883d11461024156830b05a6229a05dc4210ac2227c580808101f228fc28e8a29085614dc05d8033099a085c5888d1d168a17c437781d904be158444d810f01fe2cf4294896111962bf45018cca821f226c45c849f0222024c08745898b121c4a215c89f1136349c45187f50bbe00cc2f886ef03b22cd421586090c22183c40984b30eb922a61a188a88ebb1d7431b4d2790c2229a5d1c89b02be2e8a5f7c1d71139001657e81d7160a2cf444e8b111636232c0028b3094072c9c1d181e31405068e0d18bee9a472b2c56f45119132314c28884ae8f6320b441288a7107a1ec2644c8a716de31be1f1888a97f72cf46bd485397f6214a580c1d7167a34fa4ebcccf09f5235e45280f111ad261e552898a8377229425e876f054e0dbc0f5889080af015c58081ba80470084011801d0a3231ba20ccc1d181a30446138b4b0bd216043258bd513ae1062345c3e70d1504a6078876f04a204a464440e781ce07444c34b35913e1bbc36a400f8996003a1d5c3ab083929ee58f8b3486270c4c69c412f825e29ea68cc8a317b2256c14e4b55867a2d521c3c06d015a0e1a1c4c3390711184e2e686129857014409582ad07fa132c3b0830a97131b945c44b25813e0254592889c8b5f22642b285af013e30aa68bc3f50839345640b885f171104d644e815f00ae11c424e806d0269065601d81c503292ffe45182a917fd3446688889a9a27227437785df08353446265855a862f344c45042ef862e0bba5e1c8a5010a147c5e14d0780a2133433c855a930325f445f89808c5b18b444c4b9389662e4a67dc8a50ede0da25c9ca1914161dbc01d8a4694b30cf467c402d91360714523802d1171291628c872493fb1e8c52c4571824e01fc071449b91420fb401e89fc853f229419c8a4485130a2414f4497988222ac4958570822b045424b849b17250cbe3be832f114133e64528519169d2e96452807f17492396472889c99ef197444f42218ba208845f64cef81ea02024a7cc8f13ae253a177c29105dd335e2a18b8099930f8c077488f911e31c40108afa9973236425e418591321fd40c247258a6e1c923cfc83d11360aac3cf4cb3884229d423349fb868627ea326c3df0c99325e0ad87b2863329c43818319097d325632e889e98f3156463c422580d602a41124a15810e021450a862e987b226c264815f18792eae4538401175504d609a81550979324645283df16e1323629b833d16993206532871e98eb0f7c57d4c71911e2f225eec04301e52a864518409055a2ffa3bdc8a30ef62a824a6c66b099a25344bc4b59913605ec132804913352aae5ee88a6932714642108502844f027c2ef82268e6314e421087308e571cac55548d59822309c4e68c3b13aa2d644c9422980d608a23c0c0bd11a9088e64b822284431744110878117d51cde1cb8c3281070254041450590fa31c215cc73705710bc6178850498e31e5c3fd8d3a98df10845e44c69855a10241c64bc9897a1e4c5e446af82c2057c35740d1819a03441b349438b2616c2237c94308dd316634386dd118931564028b870a953136218855d17f92bfe028859714f906fe132804f037d2bee37e8809097924ee450893b0e952b5e1ff8498927f229449f8339114d2b561298afa927f24fc32e8665113619ac25389b9114a229c29383df169d24fe49f88a49373051c0e08d1a927f1974332889b114e0ce41ef8ad3003a24fa4a5c94b0daa226c135804f02fe156a371c8bf156622722c5c58b0dc6184a480c86111350c1620583050ed5160e2c18ad5017e2d04557890115ad17ee06285fa8af300fc2bc457787c626e2175c15f05d506962bb81a48ce3075c57f40918ce20242572c67115c931162a4889e8dcf1b9c44f4035806a22821cec30f0739303e0628c0e973f21c46934b87856a15224c5cb9f114d25e64bc889a82a7054c44d442b8dc6262a214c429085506160c288989103220445341438872050a045c7990115105620a88a48b8f171c45245018a0222925c1c665113d2a1e332889e88e710e40ef8b8286970d2c23943d7913a0f5c35b410384d6040a430c2d3150d07560ea8d308df721845c3437b8df60dea30ec4370c39310e3cc8d1496771e646944b2f965e290a4ccc999167530d621088c8985709ac377822291b72294148839111b5308e50081b8982f282c3fc416f82da05bc23e4c15951612aa297c52f11311e7e26685430f3d301601f80e497f3150c46c43898ede0e225f0c7fb16710c4e1898059061518560a584b30c29048609088a097872f0c45241358376015c09a4bdd93e22d7a262c12313cd109e21384c487ab0f741ea8c4e814b0294033822497af02b4037822497a30f741ea8a7497930a542344233846605da5e3c8a5052e27fa06fc03d01bd2f0e1458366824b152444f4123824a360c091879293cf32244f38792973b2264201804f17392dce45283df00f22eec075836b01562dca5ddc8a507be01e41b3493b927618d2231c28f08c508ae115889e8fc3229c20187e0845f02b4037822e91ff0abc23f40578376015c2ad45e184a6)) (q (ReplayFast.packedGroup 6 0x2abc12a47b5914a1c5443887b514b52aa658c872b14bb28fc5598a288c1326c43044a45911223f44868b051645106620c88a488f31afc23c4a4397ee2bd250acbf715ed27165fb89c4930f2fd457b4081955202024c0caa917c920fe41f808091972ccc46545838b062c224bbc5831615002e2c1800a817f02fc58448fd817e2c2a444c0bf001516662cc8b068a3b14744bb472b8a3a222207cc0f912ed05d60ba889c826b04d444d40918122260215ac2b5142917b647e88a30aea056c55241a7802a17b20d1c1a7034512664c388a6857b0af4395440d881a1262372c2d10dc922f60498b2490db0cf45224695869e229a338c86d17950d162108670827705e409d40c7818e0d122ebc8bd1131172e2eb85ca8b6316c44504309899a0c22240c35109011a363ce8694851b0044146467f8bb21a344f942b7856e2e1a182c4cd060910a6214889c811719fc0454567967a147444480bf113228fc2d58b43165e2bbc2b38d7b161e290c2cc8659155d210644c8a3f16862102521cac31136226451f8b4319d903d659e8ac30b0622745888a5d01ea159c5218abc963f2b0c2c1856115de2cf42b38d7b163e33bc587437588020dd2598c8a3058a15d216ac7a305a918264868608964735ec2b346098c12159a55ecabd1af52c7e5858826963303e44444b0f96162c1c66e4b0d82be311a582c89d162211dc53d4b01822201fc0774aef80162c2c4864abd96162c7c55e45ab913228fc5a185aa95671bbc1154a5d9622227400589b5121a11dc57e8b08903b22941a1881c94070d0452b49119222227a4f1c7d7140104ee0ad813a8c4b02e45b742218c4a2282014cbd917be228c11080291789239e091889b113a099c0af8c3d044a1e4a1a2c34511cd27062d28cd901d1179645382d1198d025e44c8403012d168e2f285a303cd16b645382c50b5908160eb8204937b2f0c25544f9810a147c27ac1db174d0f2e1e784f507950f2627984f90791025e44c804f012d26b600a800d1ab626b24d4c12b0e5a262c45147418e82228234cc6fd0d312586129814b04191a0634088a6929f229c1a78af31619126613485350ab212621eec8a70aaa0f741e64933926622924a1c9b90df924ce1c88bbc8cd3229c2008668923b098c13488d691a31fac19a405593c60152461c1d7156d173e13585ce903731ac58c41b59136132c0af881b04ca013c0da47d9983a16023c4c34f0e491cde60688a513c61cda2f6ca570f11172e2e586bf0fb217b231cc89f0be22522014c63900521742041c235072a020a45ac8990126297446748938a3610840eb850290a717445f98ce11351207645283ed178d206e44d804f09962e8a3c7c4cb0ae91e161548ae28eff146c3d4476b80ee0632146c015051a34da34ac69516451d7651c8b6a875b229403d88d087530eb41d48c4e89470b242ae84a2890300540098be682af055c248848082bb057425546c582560f3a11cc6c5047222723aacc2d0fba30ba3a2c02f09551c9e0da855a8e272f6c4518081138631b441f46e582560b1459c88a08d932f544a746b3913a14e4499457591460ff42ba46a99892228234ec1130d3300dc077467b9146100c5ff46378d3227ca319c11118e5187644d8ac10cf6348a304ca331af516c6416870d1185116e22b845b1a41167e132885286130144184876a8867226424784910dfa10040798b970865118650b871888571b6437288b4865f005c00884370d39079669c848683c72c3c45341759136232462b81750269072621c86b2810326f44e08ce117c500160028a3d01f22f4c5808d41010106e64538403017a10aa002c66b0009043e28e88928097229c1a18986800b18743898afd03b60774002804b154a229a025c8a308c2229a002c713167a232c30e80f9147e075c44e889f0a3a28a42f88b1115fa10840ec810f1a82187428e8a2901f228fc38981d7113a076444f85f1166a183c30486110db21b940ee81db0b3e12ac1548b3d11962c441298afd0096226c2b0804f09962c1453e8b1b16622c9c5948aef15660e8c0f186c903720014265804f055204040cf8bff062a300468d832111421cb441a4005917225cc0e4800503ca1bbc2c985b10eaa1dfc3c28637116a1aa431941e598a2229a0dccb3d1196075c5888afd160a2c6c59883a31136132c02782a91a2206e408081c5039228045ff8315000a0cbc4a1410f91462cd4308860f114e1c9c0eb889d113e094c0ee81db120e2c9c5778ab3136e0e8c0f181e5021e1fcc67a410f817a12ac382810f07c60a1c49a472796622c6c5828d410ac111860958b3d119603e451f851d1452227c2f881d71622227412981dd03b6241c21081d916de228459a86110c1e350444d8561160a2c6c5988b2715de2acc0f18727021e20d448e8d5a821f22843968727021e20d43a4882d0536118238fc15f1a211c4e5f7861d0a3a28a407c8a3f03b21c4c44f85f116691c4e30e851d14521b7444f439d8dba1734438839c8c3b2f4c44f8b010cca020206cc0d901e516260ec86d4894b15542ac88b288f3228435e896f0b1110ae4538aa510c22072185c8a30e5a1c7a05dc44908a2346a025c04b03ae2272025c89f0842012c33285611602020407c8a3f0a3a28a42f886ef1ab6226c0ec8b3d14422cd44658afd04b61b9436c86110c12183c0eb8b051622) (ReplayFast.packedGroup 6 0x260a069c17f02c6034c377889d020a229c33b826b00a2057c38f87a70ab6341c451858d09fe10ec1a481d703ed058e4508677114e058c06986ef113a09ac028817f0cda0c6c2ac8555069e189c30d81050a2a22e445181c7062222941ed8a0b0de10c460e2889d0a7a0c441cc8a01054e0e2c1cfc2b904950c46010846e838f070c44e815f0a7a15642aa83bd07ea0eec6278b15038e227445e823f16d1071e50082a7092a224427886e11411034e188817f02c6229c028826b0cee22e402885550ab2071c4528a0b114a0d3c44c80d3017a2614079850f01aa0daa188c31b02c6229c2ac855500a209ac082867702fe0d3c44c8401190a081c29b88b9062207cc50e839e8623240c44c41f38cda310c35182fa820b04140f986ef0cee189c30d88a704d601440bf8522820b07cc33b86210c36251c08288a700a22e1c18889470b9a1fa42c58b87007e1bbc44e826b030e150c0af88a30e4e133426084c909762664150422d800215220f9c8a71132100433b826b00a205fc45c84210a6e23641168a00830f150c5864105820a1bbc45381f3020a19dc0b18051030d07ce44e834f1125061e377826b113a057c2a1817f117213dc2d289e2820b014413581630cee229c45084210a6e23643c185590aaa22642008c85096600bc57c84ab117204ec0a081c3140213840828cb2823f22643c9811f0239058e4538187114a0ce40f986ef113a058c520451582be132c39341638a2a058c0f986ef0cee2274135805102fe06f60af87a7037914560c381f30dde19dc028826b0c36189c44e817f1336229c0af88b90ab6132428a4523913a266c0af88b90ab6132428ac1c5114a282c44e815f0672008c25e88bd15822da43fc823f07a90a465ec829c840f2e6445141f3914e061c45283391132100466041bd8b1a1c9a0b1c1870cee01440b186ef113a2294453833914822284377889d114e22941ed833904d6057c39384c9097605fc4cd88b9038606f428a850f09ce34044728abd16dd06f60e288a514160dbc67d8291158228020b1c187114a2284453867704d6014444c8401040e321416382cb16de09ac44c8401190a22941ed833903e61be40b1890311b606042918a1d140205fc0de452390ca0b5414187a11889058e14b8a35146e05fc2598727028232944fb88b902c613242918803020a313a44ac537084214220c3c5cd114e19dc1358051172e1fa459c89470c361bbc31081870b162274188803f02be150c39384cd0982132c26484bb11462e8c2c684ff08760d3c44a4ba391461bbc44e854313320a8259cc26b00a22ce24ccc5cd0bde219c0a58c55180e05fc3368549048228144158a0f0b6e09742108163055e26625cccaa1001e2a92116c0931a3d07de0fb822c972f28dc50388a0920b26044824b878fd2061a5a2cb3d135d2ce644c80d30669081e4538339040d23564528c0d11a9036620088a681a7034c06c4b37885e32921fdc5370862142208dc24104ba03c2082c8990126046c1fd81049583227429e80a48de3229414b851906dd157e378855e8207229414b851906cd012637681030092226a551c5371412121a54fc22f15452a7620088a694872cdc5148659155e147242dc91110b527fe44e8b13117e05624f8c231153a290a235c8bf08d526be45f8cae8d93322c4c38a83184a0e5c4e48c3718763104364497b930e2a0a498c29705e5248e20088a6912f04442b4470f8fb630746104657810a2a7a2d2c42111b103b62d280ed138200fc3874229815208a2309c4cb173101a60e2804700d10d765828afd14650b2644c88a707fa0d744ce89af1549061e36e86128303356c0d740318a362bcc3c4800103ba356c018865d113d00c60c0897a8027146c44d82c915e61e2400981dd112d004e218889b09822bc41a788a507be2d3c5798789113600040098af314721e22009c031001a004c03286568063061c0a180311ab5225e45084310a6e2bcc50782af1782056c4f8841e8063295c01848019132100465f478d93e2107a290c9ff11490b261648af3113e107c332889a836702640d94347868e18d202ac0550e6d120e23f893109050cfe19f8caa85df0bbc45041398dde317a099c139026512a6265804f0806225a251c70d10010cde25484a2863f14dc290414f8f1a053c450831f1145032e065833712451bae3e8867b13891b662f886d90dd5139627184e5078d187628e861d155d00e61f1803886e3174c1b88a4318222b8252dcac114b52b866458b5b150524161188a430cf733845ef405d80ba33c200bc3df11dd00564518017002a2a9433d41139132044c5ee475f8ebe1d643a54903913a02744c7890516d1147628e8adf15c2240c08741ff83f607fc0724a83981622946458a828e4f1c9c44d4b3393f22dba597c4b311e50db662d836d08fd2c9644c80e501de17c431e85d6843f086c10f81bc9227199432e8a07113500e601c89128c9b021432641cb999a072c6a549ff87be27fa591cad115bd1e1e3c388a6961f229419c8b4e957f157429b875d083d0e7e5008abf073328041cc839f189d1b2e44e8a170d952c2e29b82ad06ad1ace0ef86b2961314dc4574b07821e352a57bcb111a95166e47189510b352bd644e8b13117e2bbe58d80b0957b04fc239482b9056229207cc0f915be2b84481825494b72c645658ae10c3a))))) (q (q (q (ReplayFast.packedGroup 6 0xd7e651844514fa1c042c68ae6861f22641d788a708020c3c4528339196a1a1c069817f00a21b7467e831d113a19b433283d506721a1c06986dd19fa1004134826314421b9c4d383cd170a2bac4508bd10a6e14641af81bb084211a444882af05310f562b788b900be07045008ca7053e14fc29883d486bf26ac511876303750c3e1d788a70d0e219c29b85cd01a6226436e8cfd08020c6c028866d061e10a42f98b85105615ec1a7835f176d10a618e8a2111390c3e44c8401114219841a742bf965208e4593414f857e0b740a742e385c60c3c0a7401b8032006c06543af8cba014445383fb114e226405e8051080216cc00985370842236450083751622227423b8a290e5616ac35888fd14f622244868aaf0bce2b445a18a3f0b322c6c29185eb183a328c63e8675158622e44be859f01022cf46668bcf13021bac1d78121040e30944e689ef0bd230fc5738221039202e4497429f914a0a7a1fdc899017a108429b88d907f62be45458433035606a455643fb9132100405e8099190a20040d58af0853f146414f43f3940e22821d7c4b3007a23ca081c8a50842192452c40d186ca03440678a4680cb108429b88a50a322264259806507da0a5c4dc810308b6268c067891d02250ea6118877503ed0d1e5e6888717890cde1d4892c840f2f1409085d3142907866678c1d0f7e22ac6198b5513d9071e11089e0824b22946278c93140201fc1d7836a80cb229419e83ed007a12cc37887f71199004e09288a70026228c430806503c20cda032c1250026228c0e388a519aa019430c41c7824a004c45181c700ca18620e3c051024a229c009821711463354103889d038e07643778b3b11421c54416831b0cda15244ab86a3197a273c28083470e3a12fc148c429173d085e4518537069e178c1fe800f055a1b4455242078026228c26588a700a22cc20e3c8a700262264451812510c200546ad41bb91462c2c103419f915a07dc4e48c3b0b51004e092819f07e6004c18d866d0af2071c5aa88a4833f075c44e412d9a263202009c1250026075c44e4013983a0fcc092865d000a28a439586750ac223f45688aaf1586043c6a78cdd111224345fd85eb010205fc09683f3024a19740028a290e5619d42b088fd15a22abc561810f1a9e3374444890d17f617ac04080130cba281a009c8a1178a2f344c086eb033e19b433a831b114e24442e08591002615220cfc17f0cba067c4ad88a7069e164c61f8ca30522261c22b8b55181504b64528c0d072e22b44e383fb025a1ba4453412d978a2f340fb8c25186e24fc61f8c41125620b445388a507be0cd451e8397181a0d3c29b8c1d1586322c5688a2900a2328c14887d91156125c3218ccf13ae323c27387fb0b1a276c0968ba50d562bfc10b864503762c444f0801d04422a3c59e876887f7229c37488a0833f229c1a783fb098210c429b84b7083e129c286844f08ba0b5c5df8d1b02b6067c52b8ad71102313a148c95b0ba20a445ef8d0317b2134430cc00f19e5115e60e8c25139a333c60889ef112a308424b845d08ae30cc68d81c51a91170648887af0b221d8c3c543f38cba19d418d83f28af32194411828287e7229c44c80bd066a19a41f483e3127a22943548a9111421cf439f83f28a171afc2e0445b974a06ea059c899016615e457d433794121e1450b432f914e0f8c382864e824b049419b81c9114e228444e86190a720d3c285803d1666116a092c33711421be4392832f114e0d3c01e83e3039228b4644800102490cbe453834f09a21644488832f03de10e46444725866e228445383e3066a226232ccd4f0b3224e45578659158504e609c88988e0f228401e83ed052e126c48d8ce28dff1f7c4f446f9866e228445386e9914a0d0c1f681c9010a2f0c52b818c8dc3229c21b84390c9d05f6260843102f91aae3b0876710491a9e33e8c0e8d2b043c6a74337866e229a348c51b0e491a1636b86e90d761bfa1bcc88704410d1e1bc834689131fec5dc41c78572071a19bc82d0a6e0d3c2d184210e4a1a1422787fb099e12241a785370d0a1fec41684cf10da22944888725089e108424382af066e15ea244c8c911390cde45285c30b2212220bec17d066d15e63978cb087e721ac3a181e707e615e233cc8a700a219e406285f10b1519e620982f3144119de5958a088c4f014426686790e4d104e44e88a7082617c406280510b15104e44e88a705e61b74209862708421a1c353464f9666222a313c6dd05e61b5230dc7050689186621c8b331af9178e3c788a28b471cb461588a28b370fbc342437586ea22622c5c89908020c722adc34b0931154e5658b228a6707643438690863b22641328ac480732284162831d0071104e0ec86d485231d5c3b3829086c30d8430c84130b46178a291c42708ee02c2213cd4f15e90d26168855d084d0bce069868703b21a543bf41bd9132267404b84aa8077229428c84b3052e0f6c3788349058a2544327859b00760bca052c8b903860d0c44e815f0a7206f439380230992146450080a517ae0dac1ea8bd1047f08fc2a945158ba22852287c44512cd11c6500899d173911be449835c880f100c2d6429197da0a421ddc6ab03ae11c21ccc533080e22da1a4c2970a322a52188c8a507da01e4081424b88f627c20fbcbcd1209071e2ca824a82c72ccc38341059a9e) (q (ReplayFast.packedGroup 6 0x57657884bc81a71a1442840818a36320a032c68700ca020406986dd0be21b52090c3390802329a07bcbd9183a093c66188ad179a0a7436440818cba0202067c3e305161952040c06501ee061c45185950b2e150c04088a7114a0f7c19c8ad300a21a1c0bf80cf087627442a58bf909a2280445c826b04be1fdc5668a470f2605dc0198a8b041e0572067c17f00ca03dc04088a704a6061c45185970a8622941ef833915a601443fb81650f2601e410388a507be0ce45698121019d081e45085a302ae0ca456682a717f22304220843d0aad03de032889d114e020445283df06720144343866d02fe199433780f70b46094c10389d10a96176415a816481ef05fc04088a7114a03dc28c41658fee22941ef833916e21fe40e08147137229f40bb88b904ee12c42648164840f055c29388a482af1fdc5698933169e28040a3831d14f9048625989b9159a339c22088d8819f12cc4dc88a5052e1e0c1ef833906ca24cc5a78bbb053e27dc0678141169103de45084b31372229414b849b07be0ce45a78bbb19510246153848f08fd020645380650cda05fc3378b79084214dc04885f713a2314c1a784b70102061c27688a301fe0abc2bd8299114200f42598b331a410206514872b155e147447e8ad10cca2b0c0878d4f19ba024459e8d7b163e019430b8a550c3e28f45728081114e19bc3368b790bee0d3c4e88537084223640bf8c3f00a2307444e8b110ed22f3c4c086eb01ee15ec1578891092212342458a070242081c61289cb13de3104495815707fa21845178765167e132c007849f061a2b3410b826d088e0944252885c82af328c45182210b822b9a07fc15f14ce236462b81571122132401280bb038a070c5008b75193d03de50388a081231a1c337866d16f214dc21088d902fe229c032805105b622740af830f1142024412d825f118a2e843108a0114d602543eb8bd70a9615ec27e854681232b44514872b155e147447e86651586043c6a78cdd05b6109c44e818717b20194453817f0cde19b45bc8537084223641878bc51986222448685eb107e228c450895b0fa2164c5898c3f194630743fb8d49138e03dc3fd854b18fa29ac61d862306c228f452a8091179a2f7c2e88987184a2b9c1a9822081ef2b44514872b155e147447e86651586043c6a78cdd05b6109c44e818717b20194453817f0a6e108446c830f178a330c444890d0bd620fc45188a112b61f4460e85930fee35244e385a316262c6c0af8c3f00a20d3c25b8b3d168a2f345ef85d1130e309461b8c4112560ca4566835f00ca05fc16d889d030e228c453866f0cda2de429b842111b20c3c45085a306522b44514872b155e147447e86651586043c6a78cdd084e2f645e28cc3111224342f5883f12b61f4460e85930fee35244e38b1316362d145e68bdf0ba2261c6128c37187e31044958b3d096e0d3c19986870c3e18a412f862314d6100405e886701ee03fc4a288a1063615242a58a0f10b60d3c524433384c2099c199435f91721c9c5eb81c309920ee41994353967a163a199ca3d1142057c533818711b22b445578ca3151e2b342c780950736088448c8ae707ea163443c432995fe07040a3831d8332133a187c89d02be1a1c29b805107c61e0c01e829f04b623145d08a01012a29443598a5685b71a1c337866d16f214dc21088d902fe229c03286ef0b22097c2a4854b0fee0a7c5d8834f096e228443a887b0b46283c38582af11221244246848b0f2634e451783ff07ea228c62788b310521d4452380070fca32da14fc78301cf0f8c01e84b319d2295c07340658cba0192134c7830e8902ce50087d50c02180c2d8803d05b623ca032c66f053e19b45bc866500a2229c34380650dba034c67e817f016503ce49280f193d203562668c068167162c44e8353113210044528cb507be1b140598537169a280451086e70c02180c2d8803d165d02ce06a88a507be0d4c2008cb504d2098c51086e70c02180c000843f0166229401b87f70fbe037412e87f901e20ca41998748816702cc22184b51372079c58740d5914a03cc45c80d5182d079e26f8ca68167229401784b3194226e403c8c9080cb19bc14f866d16f222941cb8c1d181a28fc55780f90cca2b0c12a8ad1163223f46a78cdd145221042918889121a17ac02888a706ea227423b889916862c444be86f3010222b44e38353080233040bf8c3f1916328c43480650cde0a7c3368b79114a229c1ef8899017a0d4c2008cb50cca05fc02886870a6e2d3450388a10b1a27a453e80030166079c208830e80cb31f42aa84f7167a01941f9854d02761da41a38bc50096048448287010831037e3fd8cb113d2163426788a1096a037a187c5a10bfa17ea14fc65d00a21a1c1af80d3061e229c44c86870dba33f4200831d0cda22740bf85b3053e19b40bf814b084214dc46c8a011a3612cc25a8a210dce228430086030e661eb214fc8a507be0ce414f8a1f0dce0004452889909ee04ec2a684ab0066094c52342db896a0b6c26786fe875f1c4435c435f914e226429b842111b201441fd8401017a16cc5038c3f114228fc58c8aaf01f223f45a18a290b323374444890d06ea2c4458d889d08ee02c42f58bc5107e28045688c1d0cca2b0c45c897d0b3e2cf45e68ccd13021bac2e98853040e30944e589ef1882103c1af82531599) (ReplayFast.packedGroup 6 0x299c3d989431002132425881770476358201cc65d0072227429488a7009214dc05988988073227445380e700920ab41a783fd0d0e14dc1c0809f00721bbc2658c4702c205540ad86b90d86037c4ae82170bda146c03b896081cf00e445388990375037e21088f081b30ab46a980bd009e0ff4265800f081a28245518aa5164209fc69c831502260c8c1938263094a317201cc049099622743438039114e0ce443083df0682036444c86ef01be2b4c079889d00920ab401c88a701b2226419c83df01be2b4c07380490e0e19941ef83fd06721cb43ea82ff0a4e094c0bf815681e710ec4e880c915e205fc12f84d1159a12ac2478c9681cf1bbc2658687018a280c0bf825f084a056c3fb8a9a81bf036444c8039114e0f7c02483fd06721c1c156889d0d0e219c10380c910b6199429b8b2d188e28bc1c8838f06c605540ad84bd140629fc56c80eb02fe094412e805f04ee0acc53a40d9809200e4204804f055a132c007833d084214dc3248357196a259c01b87df05ee1fcc19d84aa819320142a440b3809e0ff405e85b3069e218415684cb188e354c0aa815b154a230451a896700ba0fac2288433093e11240d481968073012445288a707fa219c15684cb113a003c1a78911084214dc32488f1145e2cfc1c0849f1a7215044ae809f000600e40b0872d019200dc29b84b7069e218415684cb1aa610343ef8aa50646279453a844908a202ca064c8990dde1b04410884910ea21ec35d8a7110521f9445840b384a20642014ca290a3a043c6a7832d113a2c4444c8a3f16860d1c3b4897d0051012632e80df1146227434380b30876201c3fd880500921bbc33285491032205440f868d156a176445288470d821ad420d857d0ca216d430a88a112de24ec21a86728093227406f80b3009222643fd8b85100a201c54386e7188a05fc268826b0d0e312c29b884d004603645318cb5013e28041c188b9055607244d2404991322e144028807114a229c54e86870dce31142688969013e14dc0e48b8101920122059c89d01be02cc377822a816705fc07388a5072e30746068bd9114603cc450895b113a11dc5888aaf168222244da8bc50cca158447e8b051376270c45689c715a22b0c51f82551a9e2c6c0588cc30462309461b8b3d065a2f345ef85d10b02192c4958899191a322c65180b318fa21a45ea89d5191e326c4b884db0b4e35144b6827d18fe30fc45540f181e231c2059c0e7114a228c07988a1113a199444c80df114e0ce42008cb50e5a1b74343858d0cda27a4021897304d6108c51080b30dcd03ce44e80df01e61bbc11540f381ce226445380f3114a0a5c3c183db067222640ca83ad15f1065645282970966100419c8b93032a28640f387d281cf037c44e80e70dde08aa079c1f903da120409d826881cf228c06f8a0704a6227454388a10d0e1b74433885b10ea21ec07382b70fd2229c44c8401181e0f0c1a7853702fe0ad43fb84210b4a03ca15ac5370cda05fc5bc87f70b4a29dc00489e881cf22843f4872d105a2a443548d150c02302206fc65d113a037c377868701ce20144e88549166a1764426884913e61a6c35a40e784a6039c4518a071142229c0bf829d8fee035645283df067233e421089b901aa2bc2073c65d01cd09de336866f0a922de415e8421077d081e3ce8590835b102c2b240e782fe2cf406f889d187e06b407e829d18fa2b3c60e88a3147a081c4ad8bd914521cac557851d148a270c47e8b051af630642cc832d08f61f444e38c3b00422b4406f88a7113a1bbc5888065194619b4332866f04ee2de4561840b07fe0fd42c884210a6e1da44be85110a9612dc5e7802900020af45ef8a15055e30944488ae714ea088412880e6853b228c10380df113a19b43378b790b22108429b85490a96169415e82af112212441298acc840f281c45040fd9146229c200820701fa09de453866d0cde2de42c885370a92152c1a78c03057903f645188a70802219c343866d0cca19bc5bc8591084214dc2a4854b069e127c15e885b055e292451580fc840f281c45041ad913a037c45188a710ce1fec1a78537040e1cb42c6882d0e2a19b43378b790b4a10842c8857b0a920abc000889108fa124c22a844b02b62e7c68d8a570aee06b45004207940e22820d6c991134203aa07ec0fd1171037e32e817f035a22941cb8c1d17b2227423b8b1114521cac44489b50b5628fc59188fd160a081c5e289bb114622844ad89c3181a22b44e3889916862abc2cc8b1b0162330c1188c25186e2cf41968bcd17be17442c0864b1256322c651886913aa037c63e8bd5191e326c4b884db0b4e35144b6827d18fe30fc45540df835a229445182071142226445380bd08020f0c19c872d17c214dc5a6825301bd06b60bf81ac82bb226405e8401078614dc21083fb11b2010c0ae41ad8cba228c10388a112b62f6444e8477162228a43958889136a16ac51f8b2311fa2c145e289bb13862cf46bd8cc30fa206b44348c7d11322d0c6458ca3183a2abc5688599065a2f345ef85d1142a30944e589ef0bd230fc54982210ed2199456141ad914e081c45188a10e5a1a1c3fd834f17c216343d7882d107214dc41d8899017a10041e188a10e5a227421085a5093e2bc44f48ba91002000c01b804302261f7c0b0809f04d61df41d7415d835a0572103c65d140d))) (q (q (ReplayFast.packedGroup 6 0x1e9418b847909aa17245ab803f029a22741a785370a52226420088df12320aac153809914022be40cd81fb03da1ea204dcbab058e2dbc6ad81b2812b01c445383e30dba227433e8c0f0a5222645bf81c90c49020e002877e80e32abc5a08a290a3a23f4582889d08ee2c4456886651586043c6a78b1b01622f640418bc5198622244da85eb049e228c450895b0fa2229c038802d1946025401688a700e20f7c05e85371152108425b85590b3a26246c08090812b28f461f8b3d072e30744e388a31142256c5e28a290a3a2b440878d4f16360d3c29b8bd9199e32bc5e68bdf0ba228546128c37092e3104176892b04421da452981e11312147c2ac85550f52108409180919516356a041c8a700e200f41ef8b6304a607244c48a2d149e033c0d24071983a302c5578b411452147447e8b0516222b443328ac3021e353c58d889d08ee22244da80b10bd6281c5e2824f115a228c450895b17b2330c1188c25139605fc01688a7194630fc1a78b3d0a6e169445188a112b62f1444e847717b2333c60e8caf179a2f7c2e88c1113de308424b8c33159e094c3bf8acd00cb07a40bb405f817a00f41f182710ed607fc504888480b3010c45c405797b2228c23d83a8807309946328c58805b00e40c3802c808b229c05e8b7e8083226405e8800805b197402b80710082229c19c80390be231642a1815f00ca00b400c801f012a0e5409089190816039c041402d8072057c2a18071008205fc2f88c590cca026c26680571146044c450872d114e0ce4032804511ea301c21d8bf9140220cc129802c808b228c4dc8045003a00dc0594045897a1e4c3b782a7052a0b040bd838a8083015c45383391146044c450803900ca05fc0208095072a327c48c82af07fe0fd4182807f072a008400f801907be150c0af8519084212dc464899714ce06ec05d40418072057c2a18113114205fc02b88a70cca228c396806500be00e40af8543022622840bf8057114e19bc03888a30d0e09ac02084cd0342011447a8c07087627442a58bf904be13443fb8acd148e1e4c0bb80331516083c51384aa808b052c68d404184ce0984135817f0cca0f7c2a1815f0d0e02445008729008212c4256839300b21ecc210404194020f7c68d89b9028212f456680450082097c0d385f701f9017e04d84cd00be23d4603843b17f22804419817f04a600b202fc15f0a86026c25d84c9099a228c4dc805f003a0a9c0c88bb480bf26e41ef8a01097a2b3445c8d1b006e017c020825d04a2046c0a081a700b2055c2554191871205ee3be876c82af28d454540598f26048c53a80591a2d044e32e8a0681ff1bbc28840f3808212aa073c63d12820892059ca010296065a04dc09114d101c602b80390a86229c19c823304e5015e32e8039016601c433288a501361b74343817f0be2231404a8057013e17bc3cd854880af22940a580390a86057c2108bf900ae280401288b90536171c45084b3195a20ca04dc6870be21b74462854302be14a4111407191462294059803900e2027c04d80e70f361e742a44071914a01c43cd879d0a91039e53580e7100a1522073c421114e00e42a18465069e12dc0ca84ab15f200cc07f82af032101c607388a3114a02cc45388670072150c0af806508422fe4038811307fe249c0ab84c302f6030c019854b14d60f04129829f01e6291c45083851402070c15781d10d160c143d941578166228c0738071100a152445288a30166229c0898927081600e421088670a86057c2688a6b0782094c0ab878305561e7c5568a8b11420e1439d80250f761dec224845108da00dc50241578842057c0e94113914602cc07380710072229445388670226130c2a58156822700e42a188a7022600e421088a702be0d441a681d282270e0415589f90842057c0e940718072150c0af88a50842299c5fc88a700ca0d3c25b807107fe0fd4089817b006603fc157837303762cbc52388a104a20c1453a88c88227229c0ca84b7069e11940af8a170956161c2688261022629d40d587b280e32294453834f00721194343886710b62924038800d0066055c0c841bb9402070c6278a75163a08fa0cac4b7069e150c155817f01fd06462a4857b053222841f184b316de0ba20abc03302f60d3c48c88a508422fe453583c104a603ce523829f140222841d387ba80e311941a7854307020aac52b8355142e01c2073c0e70166229410380f30f36152207ec0fd095503ce10386ef1146229c433803900ca1a1c21080f3040e0322079c85b069e1ab4079840b07fe0fd431580fd022605ec57c809b018a11941a78a1700e212aa079c03908ca10845fc820701e602541098a0102ee12f404d866501fa12ac57c8041043d03ce01c854302be10845338bf91146081c45388670d0e216c1a78a49123203cc2328543069e0e041558a57096e246442d8a4904c2099c10a8211073605dc25e807119ae2be40208b2b0af62282079c66502ae05ec07989f50e4e08bc01584f7078d055e232854307020aac52b8a1700e2335a089c8a7096e150c07f82af0a86057c533866501e623242468c4f149503f6000854881e7009414c854881cf2294059803904ca240c01c88a7017a100404e834f14261194073817b01f9039e50b807106a902ce45380390093226405e8265086602742008b770a86057c210815d17f2) (ReplayFast.packedGroup 6 0x27a2029c665114600b403d80c711321fd4453817d114203ec02988a702fa031c44c8ab30dd22282029c66b01321a1c27984f702ea133437486dd0d1217c433685490daa014c39082f30ac505d6453817500721ba204cc899114a229c04c86e8818f229c45283df01f605f445080bd018e263c5cd8b7e818f05f4450802d01f6031c43282830f461e842a440c7914a229c01780c682fb03ec453807b114622941a183df105a1cb4267817d09c613cc464808508a60d9a0bec8a7054203ea0a9cad911d22dcc10d815281f7229c44e80fb114205f407d809b114105f644c8ab30dd1026e45380bd005e22940e4809a81f7229c07b88a30cba05fc129829c80f7229c452834301f6228403d83df0dc2229c45285390a0d01ee07d88a11146229c01688a506860f7c44e8013079a2a14165807b02fa0a0c3d187a10a9105f645088a7114a0d0c4518013150a0b2c163818081f32abc2b080f90a3a1bb40f08a3e80f722844528343005a14ac432853706ee14241b4807b141103ee45188a7005a03dc452834307be1cb427f84cd107a06fc0f285390056226407d802d114e14e445283430386223207dc0fb01860314527857302fa128c2a489fd0b8a119452b417d914a0d0c3cf846081f700b445188990fea229c0af853902fa1cb4452834307be07b4251817f0cda152462986890bb6021431580eb06da09ac07d41ed8a7222941a1888c83cb06fc0f240fb844a29a2015c15f0a7209941a58cdb11d61c9c0b7802b01f6285c50486cb03861c620d7c005035d079e12a8a5d021d004e45380130059079601688a5113a070c5aa41e1845628a20e1c2830cda19bc41141bf914a21945aa4013817a031435381850dba004a0bcc17902b62ea20ddc8a506860b1c1888c8881ef229c2ae8431083e229c07b82d9098214e44648a4d08ca113c42e41b58dee1b520d9c861036905f633c801281ef229c2ae88a701ee2274016867d0a0a313207bc89d114e229407b817d036622620bec3df0bc903de07b802d1146226445388a502fa228439681bf018a17c42fc8013114622643fa889d0dde177c2b58b5f05ae0b641ef867d03761444269841715560f5c28581a70d7a19043d541bf805a226444e81850a52004a0ddc8a30946060207bc0f7114906ce45383df0dde0b44016834319a60f440628ab30026101207ec0fd062e181c2e541039a323042014cc0d17b62a5c6088c271696273424b87371a4a006c081400b94521cac5658adf11fa2c140878d4f034a30345888b1b113a11dc51f897d0de6015c5ec800b136a17ac4e188ad114a00a40d981b794521da41bc41b594121e1425541b398221cdc6138b4b139a125a0d5c8a507da194c4de41a9970a0b542a541a5913a2c4423b8aee834717cc1664061913a14e40af8a17093a05d409a8a0900c20db20d0c4cb02fe25e20cfcb3b057215220cdcc43057215220cbc899005a065c1628403114a12a42e688711886065406285f507ca19b45c586a31a11031e063851f1ae9065e44c83db06861b7416282c30806132c5d9894b02b61f820c8c1911145065654384cb1132013c36e8a21129609ac0bf854902b622e40008470832325643b882af103505ee1a08a171325056645086dd10162034407893b0abe1a9204bc4cb1132100c5ae878502be025c0da81a315f206fa0abc8a312b62f6466187d1191621a463e8ccf179a346407388d50fb6067c5aa8c0a829b1fbc33841418a921c840844121967a0a8419641098cda1a8c2bd409d9132099404e80bd08020454084411f8926204208dcbc51142228c5ec895b036d00b6453802c822712f415381e4805b2afc01640fd873a1e9207bc8a7017a19a2059c67d0dde097a058ca430ac101c6588815880c71fb4481402d992a00b429e8071114e267c00782ad086e018a034c8a707c215541e8406387fa218465d402d805a14dc03882ad0996227405886ef0cfa108406f8c47088a27ac0b088a707fa0d3c59f80b3070234e404f86b90d86018c0e2848b0ab2048c01b806904da22cc12887f7035209ea031c1ef00c61862073c9870cf6285206cc021003e006405e8c74819f132c44c8409023e037a059c5550a262252058c071114e14dc44c834f10c2036204cc03d07c617c40af834f0a7a075c4fc808504a622bc0e482eb086e293c3c380ef081618f42d7817f00a219da038c02d114e0a84038409598a62cd2032c14b0a321dfc0328b7a80e31974038802d114e0d3c588889d08ee2abc5a08889136a14dc5ec88a3199e328c60e8b3d012a22845e2895b10aa270c5598a3f013203e463e88fd084221a42378d7b19861f440588c0b0b3a00145e68bdf0ba230fc36440b191460254450895b167a2c4444e8477155e2d0444489b5178a21540388ab3147e03e401688fd114e0d3c04c846f1af621a463e8ad1199e328c6a08ac304aa353c58d832d187e03da04cc099072e0254450882d17b22cf4588889d08ee2abc5a08889136a2f1442a88a312b6270c39680710dba00b4453834f15a214dc33e8ccf194630746a085291586158444c8a3f04aa23f42008c8d1462353c5828a01065a35ec23d8bcd0fa22f7c4e385d1142a309461b8c3f092e16041ce88710fd21e9418b84790b9205340bf8c6281330254450882d11461cb403886dd005a229c44e867d114a0e7443887e90e2a)) (q (ReplayFast.packedGroup 6 0x2cec4538055058a0f8c05c892901f60ef42a48001001e1e1a07dc8a7017224a434080548173015445382c51ab1017e02a80b711310156016800b11460ae402a8b3b0a910156453805501720274016800b1146017c45088a711320ae4336866f0a921a8c2e187b7066902762ac8555113202f429c8401131e027429784f11516285a05cc02d114e015400584890541017e453805500be14e40af8899017a075c0c681f511b9017e44c800b114e00bc01680550a72122402f4055801600b445182b900aa2cec2a440558016228c4538899017a03ec450882d0e2a1cb40e48253023e01541f483b7152235543f9877d112e21cc21087930a6e02e460a4055914e00b407b811f0ab2155400587db114603ec450895b17b228a439588891622227423b89b515a216ac56f88fd14f62f144dd89c30cca2b0c4c68d4f034a330c3e88899167a0cb45e68d1901ce27240e48c3f017a2d0c51f8489199e328c32e8aaf0ed208846098c27186e125c29b80b900aa302c4c48a0909563604545411f805a002c44e88a7091210845fe40fb9132229c017803d07c602f4005802d113a122407d8555125215640e48253031a2d4c3b5805f0f0212ac38d899503fa07d45048b6f0a5a04541438c4f15d212f207dc899114e0f8c19a40c78e2a20b4438811f1869026e21b8439065d026645689c880a729f402940978872025a029c0d907be280437e81790027069c255400b914e002c00988a50392280a009c8a700a61fec21d88a50d9a00b444e88a7001602f444c88a30026014c33e80c50dde20641bd881f02fe0f1459a86df0dae1b6c12d87f5027210ec452834307be126c28c87f7025a151443b88170ce60abc448879308a62a52014cbcd0dd22f12005c0530876002c4cf802881130c0417e83ce8053229c452800b19aa014c3ff87fd087622740148c530cde14a4059817f12ae13442ac855510c20f7c1a084ab02b633fc27480888053227433e88a7114a002c26580530ffe1ff41a1889900521b745c5894b0a92056c26884988113131448b4029914e03dc452800b167a22645a18ad1147e28a444e8aa90b562b7c32c832d11fa2c140d28407178a303423b8b11111226d442a883f115a07dc26580530ff6333c61f83df194601840148ccd0cba2abc4be866515850186452851901b20d0c4c584cb05fa0bdc4398793090605540ad8b730931002e02987fb08762294453800b0d9a2272005c00b114200f445180530ffe1ff445388a507be00b40308c530dde177c05980890016026c4504089810a2c92030c00b1142026c44c400b80a61fec21d88a7114a1b34451872d0cfa014c3ff87fd005a002c62986ef0fea283404a88190dbe0dec3bd812d10ee205c3e786728017228c39680610cfa014c3ff87fd12ca002c5c58a210a9222840a685bf02b22272005c899168603dc59e8ad111461994561895b00a61fec6678c3f1946002c32e8aae80c3228c396867d00a61ffc3fe88a5005a00f40308c530dde177c3fa866f0a52283404a80b312ae206436f808913e60dec3bd812d10ee1f2443f4061914e014c3fe8899005e152426881c90355014e453805300c2227403a8099001e295a04cc665114a014c66a8061113a229c0d0817a80eb10dc3c2406984522022030c8a700d2018403a80531132229c01688a5156619bc265886106860f7c332817f0cda15e4129851f010a054c6ba4069914a0d0c1ef81c90cae0a3c52b4061981a19f402980751132229c01680f7114a32540588a3d16322cf4522806111fa2c146bd8713115a2c445598a29155e19bc5ed84cb187e0d0c1ef8ad11946199456181e71a9e0cb41258069178a05fc3368579199e00a43b482530cae147c042836b03622a3c22c893680f330443b485d105c60bd2034c053114e22941a1868080c3014c26588a710c203dc452834307be031c44e853900f200b407b88a7018e01d40298665114a0b0c162803d113a132c07d8861113a22941618a17058a057c29c88990fea132c1a183df105a1cb44d586ab02fe2534030826b04ce026406080c5149e295c5ca862b15c6232409e822706020be4181821d097a01a43948229083a049207dc0fb0182293c52b8af915c611cc17c830302ea073a03cc8a1105a1cb44d5896302fe253403c80c1149e06cc5ca8ae303be04f409a84bd06020be417e830304ce08a41e387290aaa0eac092407982be132c452834307be33542aa855902fa057c29c84cb10c222941a183df059e0bfc17e8a170e522b8c5048079011a0db4500417d879e0fdc18383010e3e1ca42418261092a04920bdc539099621841a184650e6205ec21081b312ce13dc046417583161ca207dc8a519aa15643358099914a0d0c1ef8cd50b5a155404c40c780ea014c07b802d11321fd445388a507be1bbc0638053005a229c452807511322acc5c182c3058a00f42ef86ef0fea132c1a183df01f6014c01680f7114e229403a8343105a1aac0c280c50d0103ee17786810182031452b8af90166242c250815b0ae2308a063c8a10cde2acc416872d13561aac3368759030a1444062870d0c6a00fc477409987ee0c1c394812519260cda03dc4b3126101d602984cb114e2184452834307be02f4201804f13160b3c372817f14fa01d445388a506860f7c17b887319f101d60e482530cae021403a81890d32) (ReplayFast.packedGroup 6 0x1dec5e48c7109ae301c18585bb046d025e36688a6811b0a3c57c408b88ca008c210851907be226405e834b14be09940bf8665117201540218afa80ab051c5ac849108c612aa014ca290e56229c0158b3d0aba328c2ac800b096e108464588a312b62f64452851906860f7c606802d113a19f402a86ef0cba1fd42ef866f016223f45228b05138635ec456808b0cda199401484f709d621f4046882302761abc35a80010e420a6452b8a670d860dbc0bb812880532abc5148ad115861a54014408b981a228c4ad8bd914521cac453802b167a227433e80550cba02c452289c3115a23f45828d7b155e00b42ef87f50dde157465188a50016008c5688c8b0e5a0f7c05e8a5f02fe1994561810f1a9e00a443e86af1752133403ac77b025900a64348c0d114a30fc4538c7d199e048402b802902062d6a02ac89d162228a439588a700562cf42ae8ca315a2002c4348c8b1146256c5ec88a5181a30fc63e8899147e16ac2b38b4315be270c47e8659115a2c140d2832d00ae01d444c88a7005602f42ac800b096e1084452851907be015203acaaf005234646088c271696273462085e917aa27546478c9b12e2136c2d38d4512da09f463f88ab0e6e06dc3328ac280ab23bc0a58d81031e119a015c02b0dba108445388a50a66228c3968519068600b415b805500562acc45388a507be0cd444c4055913a104c48486fb00aa17c436c87f50d1206d40c8866d0a961ddc3bc88230de9015645383df066a2262015c8a7114a0d0c0158345113900ae49f88a7114a0d0c1a28ca314521cac444865d155e147447e890d001610844528519005a229c1a188830a66008c56888a312b61cb45ec83df160a05fc33686650cde2b0c0878d4f034a17ac4e1802b104601d437787f50bbe1abc35a86c302ee015404687210532022c1b783cd14160342046c6ef0cde19b4332817f114a314c288808500a202cc0b2408b8e420a641bb836e8057229428c88a7068630fc45482f1035e00ac5e2815680eb229c45283df066a226202fc2b70351015601688a30fea22743778a651a26229c1ef80bd19b6040457d8003025a189c3d5402b8842229428c88a7068612cc14b802b11c62cdc23a828518dd00ae4528519114e0a5c16f80af0375002e01688a70016015403a802b1252022c59d8ab30be2023402f88a30996047c06386811141023601680750016022c0af8539011a228c26580970f2a273c2108722812f00b459d8548811b022c016819f0015022e0168899001601544538075012e228c0cd82b904ca057c29c866f0a921a0c0d1809f044500ae016800b01162cec015807500aa2acc2f8805f114604ac6ac405f805a0ae439c805e811700ac095807502be00b445380551132025c05e87f3114602344b588a101360d6c1ac81d28057022c01580b91141022e016800b11460ae4045802b114201d445380bd005e07240b1408b91322cec2a4405f8b9a1b744388683095e1b54323826b077500ae03a8055005a1ed4045802d056e002c067800b005a03dc02a88a70f6a0d0c1ef807500be057c438802b08761fec4e9402b99b61ec427f84cd0055033e44c866d073d022e451811f19a901d602a800b005a229c44e867d00ea24a4294819b1132228c0cb88a10e2a1ed415b89a90cda22843f4887114c20e7435187030f8101d601688a700aa1b7444e867d181e022c0468ab300e902360958c670f69022e44e805f00aa2acc03ac8a1114e0f8c19a889880bf015436e88a70cfa303c005802d0f6a017c3da8343105a1b7433e8c0f091203f454282cb058e060202fccd511450156016800b01ee229c02a88610996017c450808b02be01d450b80971676033c494811f011a340a067c02d00160154265805f1142022c45380971676057c29c80cf0ff61e5c2bd854908421c8a046c66d0cde1a8c29c866f0a92253440c810901f61c8c0468a08819f015404588a710c201d450b85390b35031e39a8cbd12ae191c063409780ea218444c80970379022e005805f11421c54416802d10e2229c44e867d02722cec377808b0cde255c14880cf0cda32f2067c66d0d4615da045c02d0272017c450800b1676022c3368cbc8117229c016813d113a017c4508139001619f43778b3b0cde255c1488929019e177c045882d00aa21842a4810900021c740e48a570f0e12ac2058a1100ee00fc0758a3b0c7e29cc18c413d8116356402a41398116017c450889902721cb455041398016017c4538899019e0fa404588a10e2a20b402a84cb0e960ab415840cf914e033c494805501163312067c055114e022c2018861078e0724382408b801600b444e84890cfa017c4508715105a0154453886110e204ac167866d0cde1a8c0458b3b0dde255c1488577019e24a46ad877e819f033c0608618819f0d3c537408b913a017c332802d001619b433786a302fe229c02a891f025619f4450882d0996226405e804f14fa033c1db813d006e00fc4638a3b02720c844f482a5061a0bec4b784d1011617742108aa50da614ec5d6413d817a003c5088aa4819f226445380bd00aa247c16784cb073204f41f383b3019d04f644c8334827322640888920824b0454265895f02aa245a067c00f05920f0c067411f914e01d42328a5681f719bc4ab857b0f2623fa05cc8a7058a356204bc0bd012d017e02f802d0016)))) (q (q (ReplayFast.packedGroup 6 0x309c61c4053984a272a025cc25187101264d889b4808726c44864041999e277201ccccf04e900be043862e805b15641cc40298cae2292011c2bb0579005e111889c801700a4450800b030e228c016801700462cec01785b70a9100be00582a1114d00a64538029001633dc232834f02be108429c8a67005a0f8c3c1803d09662ccc52b83cf06fe0fd455384a50cd60902014c00b114e0d3c1a240138dbe20c43a3400b8046227433e802d002e2cec4538029001602f460786d70dbe004c007822d14ad004e06288a1005a2274377867d1676228c3fa872d0cde0614336814118c2206403a867306f621dc40b400b8a6e229c01488a1084212dc0168023113a177c377867d00721564294800b09962184007854101be0584357812307ae1f2c3e280130d3e1a843dd400b913a229c01c8aa9167a19f40118c95016229140148bc511fa2c146bd883f00160d3c0168017005e020c5e689810dd6333c2ae8ca3114221a461f8c7d1146010444e88a70072008c0168017005e14a42ac8537084212dc1ef859d04a607240ee81f1131203a425581231515010668c895b12f5004e1ef8341002500e60118017114e10840168bfd113a2cec33787f0805f2cec0648bb8805332545034023804622844538899005e002c259803d07c602f421082530296072414680810c660a4c25580771269008e01188a70cba0122011c8a7113202f402185550ab2008c20184cb0786037c3c980410239008e01c8bc5114e010c59e8a3f1132227432e8aaf01f22b44014832d179a2c4458c888908ee26d442a88fd160a35ec41f855d1946002c43480bd002e30fc63e802d11462f64396895b19861f4468c80e708020f0c29b85a51402094c0a580231506333c3cb886702ba10546b3819918c61ef2020c32310e5008e12989290016108405e83df010a008c34e8064805300a46a74023810a002c01183df0a36052c1298421017a00b45dc84f700822d846588afb111e03a41238243095a045c2524043914e0d3c44c88a7017a197421084010a6e16941298ab703d205740bb8d668083017c016403b8996143a01cc65d140d00a612a8a871585005e00b88a1103a229a00bc017114e229467b88610a320d0c21084cb068200a429c8465142e23244fd81b3140605ec5dd81c502fe02ea014c017001622940148cf7114e0d0c210803b178a008c1a08aaf16822b4459e8c0d18fa00b444e867d0dde14a407c88fd160a35ec0bf86651586079c6a7832d179a26040218a3d0072280c0ed813a807322742948a290bbe229c1a084210692328c43084b7167a0d0c1ef8cd50ab200e4667887d09ee13ac357813b122e12ac09181a680732d0452288fd160a35ec41f88ad16222274265886915a2229c1ef8c3f00820dc45ed8769011200e2021c4cb10c2013c0294041968223f45828d7b1986291441f88ad1622227464582551a9e0cb40fb8bcd16b60dc45ef807880732a3c015c0b502ed00a600b88a7114a0d0c44c80bd0806013c66a83dd0ab200a42ad80a1085e045458b4029913a19f400588a7114a0d0c00b8899080600ac05b89a90a3231f421084cb004600a45438a0102f2012c2688bbb032a0a6c30086030e821d0c25a88e1007231c2014cad110d2108444c80b7178a229c45280bd19aa2cf444e8477147e2c644448b11136a21542ac83430656328c20183dd16860f7c6068c3f145203640308a5f0b562f6c35888fd0cb22c140d2832d107e07dc5e688ad17be00a45f58bed01960c94222814702aa09e2014c5d118222b8466784f709d604ec092802880730c84439402b913202f4452811100fe233c0378b6c8053069c02540179146002c45288a7005a008c015801700522acc33287f5113a05fc02084f700721a2405281350a921c841844041914e00ac59e88a50686002c28c8421002e00a432e8aaf168219942b088fd1566209c6bd8c0d1146256c5ec8b1f138622b444e8465005a1fd42f886dd0aba328c4348c8b0e5a0f7c61f8c7d199e140c002858900ae0bcc5ad819118221df468c8bcd178a00f4599807a8053229c0158029013a22644528029069609940058465002e229c015855d004610844518519068600b454382b700aa05fc02081a9015e280402c80f08083229c2818219008100a651f8b191132005c453802b167a157465188a50016008c56884211916228c4ad872d17b214641a183df181a31f4016889d150e0adc56180f51596270c56f88ad11fa2c146bd817f0cba19b455781e71a9e00a40d48823015e280407880430fee22e406e826b06ce1b9c14d8716805321a460688a5187e229c667812100ae2d6c6088d19179a20745e24017914e22940058421005a00a4232808b0cda19bc04b86871046005c52b80010a92176c2e289f2802f00b4337866d001622944538519084200ac2ae80290116199404a8097104613dc343817f0a720f7c05984cd00d2026c01b8016816714e42328023096e108428c83df119204d424888e7016609ac07581a704be01fc6298a011792000407987288167239c4f34095914e2294015855d0052002c2ac808b0a7210840af8a67096e228c28c8343005a19f464a866f02fe19b404b882301661fdc12d8251012a1c8414c88d68167002c4528343114600b4057817f0842146404d881901a902be45283df15a5026e45187f50e5a) (q (ReplayFast.packedGroup 6 0xbc69c820107ea0ffc1228a748047199444f401b80020292003c66b00360214424851f10fa0cf412980070a8a008c44d800b00b6008c44d801b010a21f419e8253000e212445383df105a133c020889f0172000c45189530be2234c604860f0c22041c38480290e99010644c8079191a010202dc8a707be26244168ad9099e0174685805b02960a9c0f582031545016e56c80e9097a016c60f82ab1ab5017600580e1026613ec04840418d3a27a2011c665113d006e00388a50e2a006c129889f0006228c4218849109621f42a288a7069e0104416814b0046001c00d882d0296229c129854515e60174452871507d235542538a050326199c44d405d905e28e45b540238cca0544336858d0cde226c3a987570e9e05fc0e480230af626fc26880a51246017444d800b09ee13cc27180cf041232e202ec8d100d202d41d08a7909ae10845a840419086006c003889f1096151441688a7114a1c5402088a50296229c12983f10fd2199444d817f137e01740c68c0105c201f40e083c9197101764528253147600fc63181d10b4a2802020ccd116ce1d2c384860d0319006e32e889e800f227c424887d0a8a001c45285190082197400d4041913e199444d4007913e010400388490a3221f444f85450cba006a020c6651135006e21088d90016021427c82530296012c00d8201072a2e44036807f168e00cc077401b8296094c500801b096a02340cc401b899e05fc5788acc800f10844348c7d167a227c00188a312b62f644218849109621f460e8c8b10f621d42a28c0b114e0174414865d0cca2abc2b0889b158612dc5a088fd00162b4446c8afd0a36094c0a58a07146603645e28d7b023603dc02084f70ab21a4c1048087187e30ec4ea800704a6108414d81490cd62b32003c90f0fd21f9c3f28a29000e043c07c8adb0036350c6208c21030603fc07d85a701fa32645638b8f0ee6022c22640419816000c451889f1092017432e8aaf168219942b088fd1136002c57e8a33167a036443e8c1d140e35ec08d80f7178a254c2108545114e2b0c414834f10d231f44ad8bd9191621ec43a8691118600145888adb0036350c2f48c2113aa30fc59e889f1882060c07f804119322b1c5c780250eaa043c12a8a29147e10ac04d405d914e1514579805d11361d7420f405d8cca227a025c51b1359009660e8b8f1502020c0e340138cd61fdc44d4003913e19740018613113d000e2a2887d055a229c1a783fd165a02cc129805d00060b4c167804b1ab600940d884bd006e108455b84b70026037a012c421114e000c16982cf1ab621f4424834f0a8a02cc129805d07fa0ab42438113006e00942928013156d012e2108b2080270edc2ac8012804b1b9433589bf1135004e129812301de350403b889b001e12aa001c87d1086229c1a785450166094c02e82ad07fa2cb442587d516060f2c27288a50aaa13dc27985590fd60f6444f8003114e21f41a78b03113e1514059894f00ba0ff43ea88a507961fac27984f709ca1a041568b2d109600fc01b80db004a2294450884310960a6c0d888bb0e8212f43ee846d06fa03843c883b50026034a012c0250199000e0018253055a0a6c45d8b67074a012c0a28b21041a090c25c404b839a19ac52340038cca226c0078861108621f415688a707fa0d3c59685450166253c129805d0faa1a04450884b114a0f2c3f5804b1606227c27984f713ca042c0128bf100ee226432486ef022620840018a710142131a02ec34f07fa0ab40608a4f113e19ac332889b001e132c448849f154a192469c805d148d02ce43e85450166229a005c00b113d03ae3f1851518da03aa065c0cb0035045e332889e822b227c00586651135006e56d8c1d0035017e256819c809722c4452401b80be0b7460e8c0b114a2a24025801b1a91042e58589e480bf302c0fb8adb18162294544804b00be23b2084c16b0011041660e83971a79015626e870f00a9040e080897681f304144d78af7119500e6620803880eb2b1c620823d187601d201cc92b0071039e5ec88a30fc6039a078c0f118f603e2040cac700eb32644ec80750101039e28a877501d5037606e877501cd020607e80fb0b4d010607d80fd066100e611e89d90082169c01c886901fd018639580610101040652d8b190aa501d664e807481ff326c03a40fd9946351a020cca3008103ee651897e80a71f4402940f9938a014a07bc8ad00a503d63e889c681e71f444e440f1938a2722075c8531429039e4298c1281bb1744609402d899200b202cc5eb00b103666bd860900b1035633781f281a3306c59a40cf9136055409b87b2818f226c56180c6819b192408940cb983a0e5c54440c98c7228fa063cad1160d02e642f8837171102d645288630afd02ce1a78a2e81631d7c27f40af98861522052c0ff1131028611c86c6813b006444e8021144a23ec26c409b8be22cd204bc11d1121025644c8401116a321c155899c811b023422f408b895a32ca026c8a30996013416985748113021c55c401b9842006c6a140679722042c03680670401020e57e8acf1a1a072c15f89b7175d0206395861c80ff12ac19f8ce480f7302c08d4079913210041e14075994625c2037c0cd15b901a61f18b6f07a500a614d802880cb146c558406195a2348a02fcc21029e350a02ccbd91146270c3ba883e80ab) (ReplayFast.packedGroup 6 0x146c29c886918fa201c402843b191600745ec80b51142011c4ad8bc5113e2cf461f8899147a045c629889b1586094c005810302022bf410286091466006c4e18d7b1986046c016822100962ae45688087009a00a40018807109e045c44d815f100a227c6298539109a196c4a485cf0a96005c04f8636809b2abc01d82550f2601344ff40498052075c04281171136094c0058c76805b229460580f100aa046403a40298a3600a4010801900061fec4028849109e229c44f804904a6052c03e82090d260b9c10084fd048a2bb40168665113d00b644d854900ca226405e88a7005a12dc34b808b009d019644e86ef0bb21ad2027c8a7005a1a5c4594049913e002c332889a8053227c014800b0cca226a014c89f0cba00a40ee84ef00061fec21d889f0092094c44f802b0076004c3c940498cca226a01dc89108d205a40b88af9159900ae129849102920704448816901662be455d402995fa2c4444e803100061fec4348c7d108a213421d8c8b003a2f6405a88a1008e256c5e2889f167a30fc01589b70292012414d88550cca270c56180290b060d745368d7b195e330c56d85150076197444f403b955e154456a8b67114a302c3f480f11a8628a461d8055018e3104666818304420464040402b913e00ac3328037113500a656180290ac100de29b85a48057094c25e889f0026197444f40138cca004a001c4210005006e00c807a800702d4450889f008e199444d872d000600ac44f86651136000c0eb865d003500ae4648065099d006e005823316ca123c01b4003914e0d3c44f86651136146c00d848f113a1a3c001803b02e605c40158bbc807714dc448402b814a11a200dc0b51142227c02386651136002c28d872d0cba012c44e868f0006094c01d88a7113e199444d800b0cba052c28d889d0d1e000c1298491006e01f4104820109fa13bc056801b014a2db200dc02b099a123424880b51142229c44f80470cca226c005872d0cba052c28d889d0d1e0724129866d0cde19ac40987f7159a135403e8b9104121a4c10084fd15da0874036824516da006c224804f113a000c44f80010a92286c0b7816d02c20e142ee85d4809f02cc52b8033019203bc31d83d9054600b444c89df07fe0e1a00dc00b0296146c02588a7096e072444f85e1004e346c01f8033078e28ec059840b07f21d5c00d403b956219bc33684cf0cd61fdc01d80b51142229c44f80470cca226c396800b0a362ac4267814b113a000c0e4825300fa082410084fd09de09340568891090a2db41578161122215ec2a785d50bba025201dc4bd140227a40bb8975148e2264124826b0066024201bc2530cd62b32015c48d092202d445088a7113e00c402386651136002c396865d0296146c02584b7113a1a3c00181c904a6301c6a6866b006e178401380bb159a00cc03e820901661c14349820109de00040b483c715da0874036854907f20e142ee8d5d1131007644f801d0cca226a00ec421003a267c44e401d8842013c44d802b0042007429b803a809f199444f402b913e01dc4538253069e01bc005851b114e052c015804f0016229c430889f010e021445289110cfe02cc0008548809f229c005804b0296146c27a8693154a2c0a015c8990806013c0338899009e229c201800b0096218421684b7099602cc0e482a9005a0b3c0dc802b062a13ac25e8323012d01de332889a80df002c28d88a7113e1a3c00180c5181e02f406180c104a61b3c44c842d0cba19b4337814b0cd6013403b809115da080403e806e809b25240bf87f6808f02e402588a7114601340238665113d011e44d81c9008e2a942f1404d913e0134332889a81932e442b4404d914e033421080b90096228c43081c9099602cc3828aa505520a24453889f0192227437780b90296012c28d82530d1e00ac25e820909de11f42b6804c819b02e445188a71132033444f8665113503364308015016501de430825303ae146c4aa804b08ca0fbc21680768193033427980c91136057c29c85411145033606488a31136229c43081c90c350326332889e8173227c0058665113502d644f80b50cba281a05acd41113500de01b85e08167012c0e484aa81231adc35a81610bb2337c54c40318062229c5798090814b218c3fd885a8123002c0a1804b0f1900c644f851b0122227444d8af3114e078c1a787891472228c01883c70816100444c86630b2e197c0524025971e1f6c01240a186b60752048cb8d114d0236077863d01c9020e1ef80c30066094c0428259131101fe1ef8253017a021434e8d5510ae2c043268a011aae12f203dc0210a2d01a649d806880a72284451895b17b22f1460e8cc301ea014c1cb807a80ef12ac552828880d3301431a40618bfe1814316405d8fd2270202dca3301b1009e2f0814b004e28d4564404d9146311c0ad815509960ff4156804d154a0c4a026c8a3055a01344604041914a0a3c290402f950204143dc402980c204040648a28804702f431940078556321a001c0231136227c00188a10cba281a001c00700061cb445140238cca227a003c0070cca227a003c89b113e19740038a071141001e003834f114d001e0038023113202f445340238046226c00589531096146c210889f000e031443e85451292229c37784b702fe095c0e4814b0fee295c00082ab1516152424887930bb2))) (q (q (ReplayFast.packedGroup 6 0x11c6ad82ab0012227c016804707be008c038800d1ab6076400b85550a3e000c29b801b113a007c1298019114202140188021000217dc2a440218092009c44d804502120082013c89f0dde000439680070092152444d85d9004e2a2c2eb805d026604c40974009913201140b580091642265a011c00d002e011c1e2833b1ab50086042851f07be14dc02280471ab605bc545816b01ae265a00fc65d113d0036006889f003e197444f401f804e019a008c031006a013a006c02d006200644508715105a007c44e80c30e5a02141ef889f0cca226c01080191142227c332889b00621c54416801f113a030c008800d0e5a0f7c01988ef15f21fa403f80d51919008644c86ef04a601a401988ef01062c9401a85f10bb2013c68181d90a6e1d4c3ab8080803f0d0c0eb80288033244c44f4015823200aa003c1171136001c32e8026800f0054450807d114e00f412983e30046226400380c50be20632003c015114200f408a8253114e0f8c03e8021002a2284453803d04a60f8c01188990032228c1a78665113601e400f8537149e072400b8a57077a001a010c0ef015201ac055802f027e199444d8015114200f412988a707c6008c44c80790dde0d3c0378b6f0032228c03e853700ea0e14155808b10b2019200fc015114200f412988a707c6008c03a88988033010c00a88a1022a229c430801900f20ff41a78253007a007c020831e803f01e437788a1058a0ff41a783e3004601f4010801f1862031418f84cb0aea177c02884a10c5a1f1c3e18a8d00ee245403080e28087199444d4041802a01d200cc01f003213e428f8d0b0516023c045402f8402241c1054015914e025400a843b0ffe1ff4629802f114601c4396807d04a6005c332889b039201e4377804303b2138433785490bb20104010801f081610041de8631151a0172020c041010e052c100404380e2094c03e8ab88083044409385d6805f00543fe8549005e01045be8900808300c41a783fd063e02542ed879909a2005415687ff0ffa314c38a882d03b2076c0eb8b7d10de2a944f2889d11361bbc4d984cb0d5e1f3425085e3062a1df4172810d0fd60114048402f869e00ea00ac0150152028c0388253098e241c0a58b90802b0054332889a802b005451e8b19105a19bc59e834f0a6e02545678021003200c40058ad1039201e457e86ef074601f412980bf0086024c11a8aed00da02b45888a7b1af6018c4518bd900b21cb44ad86650cba133c5618aaf0ac2095461f80f9008211ec02687e301e6021c04b825300fa322c00f801906fe0aac0448a57011600e40198cc9005d025e1c282b918360f5c02e8161149e11f2049c00b04a601f4263890702960802043c06d015a018c451872d069e14dc04a8031070e0e3415c82ab1836295c02e4063869e14dc15683fd071901760188715105a01740768d55009e03bc1f18034802b0d3c29b809500621c544168111080202f403180bd0222024c1a7853700621c544168c69014e02dc043800f10c2022c129801500ba02c2043c6651135018e45180710e5a199444d825300fa018c02e80ed1aaa03bc1f18857006a021c02782b903b20e1c26340959132024c0888401017a233c332889a8123094c03e8021003e242c0488021003e1cb448581850eb62a34675863481232a345f4408d815e00c2045c70500de12aa03ac03105722284045825300fa01d401e8021003e1bbc2ef8b25018a242c5468be90062310c2a4408b807a094c45383e30045022660e8d0f1511021e01885f1006a16140684079913a075c29e809c80cb295c3c3808d03590126332889e807f009c44d402b991600e2013c027005600fc44f8253002500fe01b84bc8057002c02584210a3614dc01540278016094c0a5851b00fa080403680ad00ca229c00e81c9084200c444f8537069e01240138a57077a0aac1c64027869e002c129814b0a3601f410080ad048a00640108aed041207641738b91113a012c50388a100ba01e437783d702c2150453388a3094a1cb41ec83f5083a03bc1e7877d007e20d401340658016146c4538253029614dc1a78049010e01f45c88201015a01b41c38385077a0ec415580ef00660192043c00b0a6e012c210851b005600dc129817f159900be60e88a304420374610802e80e3227c00586651135017e44e8b1308d5010657e8d0511ee01c2018c8a7113e00c40058665113500c60188559114a146425b834307be13e4025808504a6052c0208b6d0402295c2558281006603bc6a0826f02ce226c62788b315f2017a018c031114902062d7894111f101ee0878c43145101de546860b01c501d61f188a680df03042dc40678cca226a009c65d0025019600580b2809f026c44f40038a6a000c63c404d81d6039a01cc003007101260018894808f000c584403b80061dfa018c00316a900b60018c4c8053000c4c9401d80060a8200dc0030d99005e5fe8003913e2cf405a8bc5003a2f64001884d100a00a445f81d7002e227c00d889f0cba00a40af81d70a72099454f80030ff6146c0058205114e028421d889f04a600ec00987928037199444d4017913228f400b811715b6226c5618253195e002c0808afd14da2c4c2a480890cfd005e00b802903ae02d4450804712b6350c6058085022e226c129800b18ed005e0248c0b0052075c01880030ff6) (ReplayFast.packedGroup 3 0x1c08780111451006600b889f140e199444d4007947e2bf412a8d4b199a16f415f86e30c75000e00e889d1146227c018801505721f6c0388afd002e2abc588866511362b0c568866b0a9202340018a2900e6244c4518001181600240388afd167a005c5578b41017e016c00e835d1af6015c04c825317b2227c0168007006222845e2895b15b6350c02a800d199a00dc4db8acc802f197444f40098012227c3328560802b227c009c6650cba00fa006c8a30002302c0168c3f0062088400a40098cba227a001cb411a462cf444f805f00f603e2000c421113e000412980128003006c00f800d010a147c01883df0a6e)) (q (ReplayFast.packedGroup 2 0x227c332889b0002218400784cb0016012c06f8aa508a62792000c017113e00b44518071002a000c1a780191142199444d8ad11586322c0188715105a1cb44ad8b3d0012007457e8aaf168202fc1ae8d7b00b6014c0008c0b02362f1460e8b11113a2f6461f803b03b2001456d80cb1a8600e4610800d004a) (ReplayFast.packedGroup 0 0x114e0004009889e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040000000000080000000000000800a0008000000420200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040000000000080000000000000800a0008000000420200020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040000000000080000000000000800a0008000000420200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 58, 87, 101, 103, 115, 171, 218, 230, 235, 250] 0x4000840040000000000080000000000000800a0008000000420200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
