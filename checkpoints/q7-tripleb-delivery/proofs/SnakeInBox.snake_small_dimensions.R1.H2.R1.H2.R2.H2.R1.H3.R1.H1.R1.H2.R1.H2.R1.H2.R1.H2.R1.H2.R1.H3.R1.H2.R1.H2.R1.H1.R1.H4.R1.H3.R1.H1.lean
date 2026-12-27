import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x5a034)) (.fork (leaf 0x14227c4d897) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfbdf03de)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc4581300)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12c651278)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x111e1c436)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe05b9370)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x144e82502)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x132834)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123816)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1408d0)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11e635270)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0xecdd2254)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x152e9e28e)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xcbd9031e)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x133e604be)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba354668c5)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11762744c)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe65c5388)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x149e8c516)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613266)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12589a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x13ee76282)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xbcd722e2)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x125e44274)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf4de2258)) (leaf 0x1101c7)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x14a864)) (leaf 0x2023f47d8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x610a212422843084)) (.fork (leaf 0x1be27c4d81f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xff5f73ec)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc7d8830e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13065927a)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c578a7)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x114e2226a)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xe3dc024e)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1448d8)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10a60d418)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x124818)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13be70280)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0xb7d68236)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12263d272)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf0dda256)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1576a7290)) (leaf 0x2023e4748b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c22844f821) (leaf 0x150870))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x131832)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x122814)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x136e664ca)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3cc728e3)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11a62d26e)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1298a2)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14685c)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023c440871)) (.fork (leaf 0x1622a452889) (leaf 0x15787e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x141e7c4f6)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc0d7a2f2)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x128649276)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf8dea25a)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x15eeb656a)) (leaf 0x2023fc60881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x72064)) (.fork (leaf 0x1be2844f897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfe5f525e)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x13d84a)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762b45588b) (leaf 0x63e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x113e2026a)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x145e84506)) (leaf 0x1e638c69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10960b414)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd55a3246)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13ae6e280)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb5d64234)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x139842)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeedd63aa)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x148860)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1035ff260)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xcdd94242)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x134e624c2)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x118e2a26c)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0xe75c738c)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x14224447889) (leaf 0x14ce9228a)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xd219c32863)) (.fork (leaf 0x15229c52889) (leaf 0x15687c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10e615266)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xdc5b124a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x20220438841) (leaf 0x140e7a284)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x11d88a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x126e46274)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xbe15c23817) (leaf 0x12d8aa)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x15deb4566)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(prev h 49 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1005f93f0)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc9d8c240)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x132e5e27c)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1722dc5a8b3)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13683c)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x128820)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x148e8a512)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1338b6)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd8daa248)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x13d673282)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xb9d6c236)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13a8c4)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12c828)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x159eac292)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 40 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x14227c1081f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd1d9c244)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x137e684ce)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11c63126e)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0xeadce252)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x15069928c)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22c454889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x15224444809) (leaf 0x142e7e4fa)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc2d7e23c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12a64d276)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfadee25c)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb296)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x5d03a)) (.fork (leaf 0x1be2844f89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfcdf225c)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11f80e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x12d653278)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b45582b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1358ba)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12781e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x13623445883) (leaf 0x145683504)) (leaf 0x1f63cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x108e0a264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd45a1246)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13a66d280)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb4d62234)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11f637270)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0xeddd4254)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x153ea028e)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x102dfe260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x121892)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1346614c0)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x117e2844e)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc638a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14be9028a)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e2bc53827) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14266)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xdbdb024a)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x142854)) (leaf 0x1fe3bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xbdd742e6)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x126645274)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf5de4258)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x15d6b3294)) (leaf 0x2023fc7d8ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 29 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(inc h 49 4 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xffdf83ee)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x120810)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13165b27a)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1622bc568ab)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11562326a)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe45c124e)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x148689510)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ae0e41a)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd7da8248)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x104a07) (leaf 0x141852)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb8d6a236)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12363f272)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf1ddc256)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x149862)) (leaf 0x1fe3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15629c51883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x105603262)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd0d9a244)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1376674cc)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11b62f26e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe9dcc252)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14f69728c)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x110619430)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14267d4f8)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11e80c)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12964b276)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x14b8e6)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x79072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfedf63ea)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc758723e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12f65727a)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3945a8a5)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11462126a)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe35bf24e)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x146685508)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b452825) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x109e0c416)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd5da4346)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b66f280)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb6d66234)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12163b272)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b8a6)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1566a5290)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x103e00260)) (leaf 0x1de37c678cb))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xced96242)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x102175) (leaf 0x13666527e)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13783e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0xe7dc838e)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14d69328a)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xea1cc32863)) (.fork (leaf 0x1722a453889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x134838)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14167b4f4)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbfd782ee)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13b846)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf7de825a)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x15e6b5568)) (leaf 0x2023fc78881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x12620c09803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x108139) (leaf 0xcad8e240)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13365f4bc)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x116e2626c)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe5dc4250)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x14968b514)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2bc538a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ce12266)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd9dac248)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x13de744e6)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbbd702de)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643274)) (leaf 0x3c43a8730e41c630851062))) (.fork (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf3de0258)) (leaf 0x38c3986b0c818e30843046)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x15aeae292)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 3 (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(prev h 40 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩,(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 19 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 48 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x106e06262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd259d338)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1386694d0)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1388c0)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12a824)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x14785e)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x11161b434)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x15226444809) (leaf 0x144681286)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc357f2fc)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13c8c8)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef3dc)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x161ebc576)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x5b036)) (.fork (leaf 0x17e2844f89b) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfc5f13e0)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc4d82302)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x12ce52278)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2b45588b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x13583a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xe0dba24c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x145683286)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1328b4)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x123896)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x139e6c280)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb4561234)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11ee36270)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0xed5d3254)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x15369f28e)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1025fd3f8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x121812)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13466127c)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da394668c5)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x117e2826c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe6dc6250)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x1458da)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10d613424)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xdb5af24a)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x13f677282)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbd5732e4)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x125e44486)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xf55e3258)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x14a8e4)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 40 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 33 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2402803004003004)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xffdf825e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc8589310)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x130e5a27a)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xe3dc037e)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x148689288)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10ae0e264)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x124898)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x102a03) (leaf 0x13be704de)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb8569236)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x122e3e272)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf15db256)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x10e195) (leaf 0x157ea8290)) (leaf 0x1fa3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(bitC h 9 1 0 (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xba16c0e81b)) (.fork (leaf 0x14e29451883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1318b2)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x122894)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13766727e)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3cc738e3)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11ae2e26e)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0xe95cb252)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1468dc)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023e440879)) (.fork (leaf 0x1722a452889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x110619268)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdd5b3364)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14267d284)) (leaf 0x1f63d4798e3)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc157b2f4)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x128e4a276)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf95eb25a)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x14b866)) (leaf 0x2023e460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x73066)) (.fork (leaf 0x1be2844f81f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xfedf625e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc6d8623e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13d8ca)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da394568a5)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x113e2043e)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xe2dbe37a)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x146685286)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x109e0c264)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd5da4246)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13ae6e4da)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb6565234)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x1398c2)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12b826)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1488e0)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f891) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1035ff3fc)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13f84e)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x118e2a452)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe7dc8250)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x16224447889) (leaf 0x14ce92522)) (leaf 0x1ea3cc5a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xda1ac32863)) (.fork (leaf 0x1622a453889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10e615428)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xdc5b1360)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14167b284)) (leaf 0x2023c4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xbf57723a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x126e4648a)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf75e725a)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x15e6b5294)) (leaf 0x2023fc7e881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 29 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 4 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 33 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩,(up h 128 [127, 126, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x130830)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xca58d240)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13365f27c)) (leaf 0x1ce31c53867)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc5a8b3)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1368bc)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x14968b288)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10c611266)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xd95ab248)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x13de74282)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba56d236)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x124e42274)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12c8a8)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x15a6ad292)) (leaf 0x10f1fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 40 4 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 5 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xde19c17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106605262)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd1d9c336)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xb255d2b8)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x138840)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0xeb5cf252)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x150e9a28c)) (leaf 0x1f23dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22e454889) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11161b268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1438d6)) (leaf 0x1f63dc798d3)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc357f23c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13c848)) (leaf 0x1ee3a4738a7))) (.fork (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfb5ef25c)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc296)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x6a054)) (.fork (leaf 0x14227c4d81f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12f82e)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11f88e)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12de54278)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11361f26a)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe25bd24e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x15623445883) (leaf 0x145e84286)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152874))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10960b264)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd4da2246)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13a66d4d8)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb5563234)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11fe38270)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee5d53a8)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1546a128e)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15222414809)) (.fork (leaf 0x14227c4c821) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de39c678c7)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11862926c)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe75c7250)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x14c69128a)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc53827) (leaf 0x185703604))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10de14426)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdbdb035e)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x2022043c871) (leaf 0x1428d4)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x11d80a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x126645488)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12d82a)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x15deb4294)) (leaf 0x2023fc7d8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 33 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1005f925e)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x120890)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13e84c)) (leaf 0x1ee39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2ec568ab)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x115623444)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe45c1380)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x148e8a288)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x154878))) (.fork (.fork (leaf 0xce19431823) (leaf 0x133836)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd85a9248)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x1418d2)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb956b236)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a844)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf25dd256)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1498e2)) (leaf 0x3f43f87e0fb1d43685d07a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c629c51883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105e04262)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd159b244)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x137e6827e)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11be3026e)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0xea5cd252)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14fe9828c)) (leaf 0x1f23dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x110e1a268)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x13224444809) (leaf 0x142e7e284)) (leaf 0x1ea3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11e88c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x129e4c276)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e8ac)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x160eba296)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 4 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4781f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xff5f725e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12fe5827a)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2dc578a7)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x114621440)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x144858)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2d452825) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10a60d264)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd65a5348)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13b66f4dc)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x11b806)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x121e3c272)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf05d9256)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x156ea6290)) (leaf 0x2023e4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 47 5 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x103e003fe)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcf597242)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x136e6627e)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c728e3)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1378be)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x129822)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14d693524)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22a453889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x141e7c284)) (leaf 0x1f63dc7a8f3)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc05792f0)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13b8c6)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf85e925a)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x15eeb6294)) (leaf 0x2023fc70881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 7 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14620c11803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x101dfc260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xcb58f240)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x133e6027c)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63cc5d8b3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11762726c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe65c5250)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x149e8c288)) (leaf 0x1fa3d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ce12422)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x12581a)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e675282)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125643484)) (leaf 0x1111e3))) (.fork (.fork (.fork (leaf 0xae14c23817) (leaf 0xf45e1258)) (leaf 0x10d1c7)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x15b6af292)) (leaf 0x1121fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 33 4 (by decide))⟩,(bitC h 48 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩,(bitC h 60 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x107607262)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd2d9e33a)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x140850)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb355f2bc)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11de34270)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0x12a8a4)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x13625449883) (leaf 0x1478de)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de33c5788f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x19226444809) (leaf 0x144e82286)) (leaf 0x1ee3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xc3d802fe)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x12be50278)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfbdf025c)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x1626bd296)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39363d387ab0391392e36c86db1b19392632486431b21391e40280fb01c604ba722c3930c92188a721c253063139061328e3f86820c3a71bc6971c6d38f611982211c77070c0e28d8a9c73387c33f8e378d36364271ac4b91c62202c13282f505b538ce022850a9c6312fc44884b89c5f200c1a18051020d38b63da87a7062938ae1a1830e9c53195432c8d8c9c4f0c3c712c1c1037e362a711c803021e20f40854e2184be1b5c4044e1f900e19ec6b3867e9c3b06cc0d78d8a9c3706346ee4e1998f23222681cd0315a9385e6818ad29c2b340c5684e139a062b3a708cd031599373e6e789e49c1f373c4f14e0d9b9e2782705cdcf13bd38266e789dc9b7736ec4eb4e079b762752702cdbb13a5380e6dd89d09c0336ec4e74dbf9b7e26ea6ffcdbf137137f66df89b69bf736fc4da4df99b7e26ca6fbcdbd12b537d66de89589be736f44ab4df19b7a25526f7cdc91271370e6e189289bdb370c4934dc59b8a246a6dccdc5123134064858d011b7223f26f5cd0111f137a63fd85dc9bcf1fdc1e84de58ff2033a6f1c7f5004937860c482da9bbf1984123821e9bbb08bc1104ddb897e21fc25e4dd98376362a6ebc4590979375626184450949374e214842b1031374657685db15dd340e5648d99159536d64de844d137d36be11b82249b630f9402a88029b7f26bc6cb89b09b77272c4e68db788ca119c40180cd101536ce4f389e91b8312143ff4dcf93b2367c4ed4dc7812a26126e6cdcd132a26146e38dcd1b9636f44ca8dcf1296256c4b68dcd132e25d44bf4dc792be20dc4b04dcf930a250441689429b9b37346e78dbd12ba372c4a78dc7127e370c4978dc11b6636dc6dd8dbf1b6236bc6438c85117d36be6d788cc9b6336c446d4dbf9b7e23926ddcdbb11e536de6db89029b6736cc4894dc19b8224826e7cdbd1b9637246e18dc512e225cc4b0895b129625344a1893b1252246c6e78db91b6a23ec47e88f711d6340c4744dcf921610344834dcd92ea260a680cd0111ce364c4744d019b6a23aa6dec9511b3a254a6e5cdc91b8e24f26e4cdc91b9636f46dc8db5121a243c48388fb11fa23dc4758d0111d1372e6e2891c9b93370c4954dc79b8e37146e0891e9b8f370c4964dc5922a366c48b4dc3924636544924dc19b6636f44884db39b6e36cc4804db79b7636dc4784dbb9b7e36ec4714dbf9b7e37046428c83117937066d788ca9b7f36c446c4dbd9b6636e447f4db39b6e36cc4774db79b7636dc4704dbb9b7636f46418c81117536f66d788c89b7736c446b4db99b6636d44764db39b6e36cc46f4db79b6e36e46408c7f117136e66d788c69b6f36c446a4db59b6623746da8db718fa31ec45a4db79b5e230a6dacdb111a136ce6d98db518fe31f445b4db59b5e23126d9c8d31b631fe44674daf8fea23026d6c00910ee002a6d5c00910ea002a6d4c00910e6002a6d3c00910e2002a6d2c00910ce002a6d1c0091096002a6d0c0051052001a6cfc005104e001a6cec005104a001a6cdc0051046001a6ccc0011042000a6cbc001103e000a6cac001103a000a6c9c0011036000a6c8c7fb0fee20526c7c7f90fea204a6c6c7f70ff620426c5c7f50ff2203a6c4c00b0fe600226c3c00b0fe200226c2c00b0fde00226c1c00b0fda00226c0c00b0fd600226bfc7e7001535f63f2800a9af71f840054d798fa2002a6bbc7cf001535d63b5800a9ae71da40054d718d8e002a6b7c5f3000d35b62f880069ad717bc0034d698bda001a6b3c5eb000d35962f480069ac7179c0034d618bca001a6afc5e3000d35762d680029ab716ac0014d598b52000a6abc5a7000535562d1800a9aa711ec0034d5188f2001a6a7c477000d353623a80069a9711cc0034d4988e2001a6a3c46f000d351623680069a8711ac0034d4188d2001a69fc437000534f621a80029a7710cc0014d3987f2001a69bc3f7000d34d61fa80069a670fcc0034d3187e2001a697c3ef000d34b61f680069a570fac0034d2987d2001a693c3e7000d34961e180029a470f040014d21877e000a68fc3bd000534761dc80069a370edc0034d19876a001a68bc3b3000d34561d880069a270ebc0034d11875a001a687c3ab000d34361d480069a170e9c0034d098716000a683c389000534161c380029a070e140014d018706000a67fc0070702001267ec00706fe001267dc00706fa001267cc00706f6001267bc00706f2001267ac00706ee0012679c00306ea0002678c00306e60002677c00306e20002676c00306de0002675c00306da0002674c00306d60002673c00906d2002a672c00906ce002a671c363001133861b0800899bf0d740044cdd86b6002266dc359001133661ab800899af0d3c0044cd5860a0022669c303001133461278008999f09340044ccd830a0012665c183000933260b28000998f058c0004cc582be0022661c15d0011330606a8004997f034c0024cbd816a000265dc0b3000132e60588000996f02bc0004cb5815a0002659c0ab000132c602e8004995f016c0024cad80b20012655c057000932a601e8000994f00ec0004ca580720002651c0370009328601a8004993f00cc0024c9d8062001264dc01d00013266002801b000d325e0028019000d325600080170005324e00080150005324600080130005323e000801100053236000800f0005322e000800d0005) (ReplayFast.packedGroup 6 0x3736152880a9beb0bf47b44df79b260e326dfc58b0a6614aa6ddc8010a2622342874cc78886142a65eccbd198e362a6e7c80308b614d42944d01840a080440b4fc79f8e34046e78dbb1bfe27246df8df71bea37346e48dcb1b7a26ac4cc89ad12be25d46e3895f133224c403f87fc9b8f24e44a68dc712c2266c20089429b8f256c4a4895912de25fc6e389909beb37d44b4897512f937de4ba8df712fe264c6e689ac9a0336cc4f94fc793ea28126e2cdb313e137fe6ff8dc51b86264c7e38df7130137164d48dc3131a26144d3899b107226626e1cfc712ea25f27e4cdf312c93f1e6f98df512d537ce6f98fc71f92370c6e28fc51a013f267dc89369f8f3ebc4a34fc5920a0e944834fc39576368c55e4fc195f6368457e4fbf961217ec5854fbd977a1b145df4f6d9eda202460f875118393db660e82e5183d3af675e8c491eca311a75ec8091d7a31247b68c469d7b3af44064def98d236ac6354fbb98e236b46394df79bea25bc6fb8faf1b96252a6facdf51f763ee46f74fbb9f5e25227dcc931100224cc73587fc9ba32bbc6e8880b03022bb27dbc10710053ed640087a51f67112c2854fb19006118c2c7852c9f5f25046d889429f5b2ce45a68b4f167e2d04599885b16553eae0bc819302cd3ea622c84ba9f4f20246b28d5f0dc53e962de86269f47188431383931abe36427d0c6b70d6a20627cfcf6d0ee20c5a7cec5370a6a39227cbcd9903163e5a7cdcd6d1b213e66320863b1aca0e646c84f9782d6059a7cac801089620043d285850a213e4e28888009f23300c1608c049f07201c1e686b31f053e3e6db8db10a46041a7c6c80307ae105c69a852a9f1720043d3850c9f13300c15c8c049f0f20046a28d410a193e1625c8f791a3a36427c1c8071efa22ac3404f819a5a34dc20b4f7f9eee151474a4f7d8cf2201a7bdc50910013de625a8d4309713dde2a4854d1c913dd62cd845d09693dce5c78b911dfe1ac44034f71901a1e3c45587969bb306dc6ec4f6f821e200a6f0c2f11bc13db61918f6510113dae189880c9ed305fc1504f6789421ffa7b2c7b310013d8e40280ef01c605240974f618192041a7afc2b3056a363a7aec06500d2362a7adc27104de362a7acc6510ca63642694c4191a5210527abc67b100d3d56190825906313d4e37288089ea3300c3988c049e9f38dc0fa8f4d8d5a1acc6c84f4b8d5a1aa43598d9109a220627a4c32902e21b841494f4785b221641694f45901605dc1598f43855620ec1524f419c420b4a79fca6d023229ba79ec4dd09b6206278cc80b10063c6423187c31c961c7279dcc4f069a314275ecc4718923af43d488069e73313c1a48c509e6f12f443d84ba9e6b20142c884fb0add3cce35186a11b213cc63148d570c453cbe5108a369e5b00843fe4f2b87ae14aa794c80b08c23c4a793c805090215ca792c26505e20b42791c683100d3c863b18f089e3f175c3af8e849daf094c76b4f1d84ca3c6e17982d09e33200c2cd83dd09fe3aba753c7bb1d4d3c5e09888049e2b0b0c40b4f1390161f0c7258f118e42229c3924f0f85d6205a765cecb0ffd3a8669e8ea09e1b121c785c44108713c26168886b05a93b4e1788ed29e0f349c697841a9e0b30c46d38c329e0721140984f0184b20c5a77fcb8f04122e4277ecc03180a1cec39e8d909df736442de86829df3094c4044ef783560c4a77ac7bb1de71efc74a4ef18f26227c3cc4eef8446217c10f4eed96c62dda775cbc91b4a2f2a76fcc531dbd3ba60dc821e9dcf09941874ee590c20c52771c52f10053b8612c83109d6b3ad462e4edf9d6a316a762cec5100d3b7623f845f1cc13b6e3de87b710313b662cd85930b423a8c4014ed786420c5a76ac72310153b3e0b88ece9da709441684ed18faa1ef42cc87e89d9f171c4044d498ffe12846a4849e9d933b243ff4ecd90161c7c45987229d1334cc7444ecb9a9e352c24e4e899d123642757ceaf10053b266a88d4d09393a267448d6b0c393b1e627834b18a13b160e6884d039d3a266998e889d87131426488189d7f369c75f4ec198060adc6024ebf85be0abc17383069d7b311c1948c489d771d9c1684eb98c8221fc31f4eb78c3e22a430e4eb598ae36a462c4eb38c06184431d4eb18a0614046c64eaf8f86118c2924e9f8cca3a7a756c46110153aae2b6889f0ae53aa6323874b0c413a9e3df88189d4b218c1104ea3900a03cc73d4ea19a76127a74fc6631b193a76401852f113a149a74dc74f0eae202412c82d29d3334d46a58d909d2f12d444a84b69d2b191432388189d27176c4054e918ffe127c44a849c9d1f174c31b4e8d852a213414b4e8b8eae39bc43782d29d13359c6c84e8794da044c5374e858c7222a431b4e6f8e9e1d5c73788089d071ffc24e86211a9e3922740c1a7044d39fe2e187a30dc939f609988049c7338e44034e7b825e201273cc2a710a20aa273bcd5d1b1939d627d880c9ce736a41a84e718bee16dc30f4e6f84a20b5a736cd911c92172c31f4e6b80920f3c4034e6985e60bd425a4e33808638cc733c7a7100d39963ff8393098e129a731c8030f8a1492730cd9709e210fc21c4e5f81960a8272ec4611b19396e26a84db1c6d396622f84b49caf081c1018d8e9cab200432286470a16144c3d0879d10321514729c5431c9139462c085831031393e31d88a70c7d)) (q (ReplayFast.packedGroup 6 0x38666308e189bff317c70c4dfd98c23192703cc5f18c944068808a149c1f44045094dc5a2023f1c50c4e0b9c1627fa880d1011b8a383c7038dfd1bfe271a880ce0b140543fe7058a009c33318c70c4eb598aa3ad275ecc451d7943f66218ebca01f310480750fb987e403a782cc1b1e093ef660c8f049f8b305c7e24deb982a37aa6dccbbb1b7137b65dc8dec9dd72edc7758fbd17853bae7758bcea1f32df487bcb6921eb2d64879cb4321e32cb4877cfbf163137ee5748dfaa1db2bac6fd4e0395ce380a875cae51c0538165718e049ba32b847024fc195ba38327dfce111f7e3f0456d8dd115e13f067e08afe9f7f3efc5864d039552340a874caab1a05385e5538e169c2b2a9470a4ff9954638527e1ca9f1c2538468738e111f862a747fc8ab09f873f0c55f50e7950e439653890e394b6438652290df946a437650f8df9941238066d989f89c13267c7d74db39eda36cc7048e01138226746fc4db39b6627aa7b6c9871bdf258c4bb4df191ee37c27ddc8f51be1386670c8fbb1bde31ba7ddcfbb18ed386670c8f6d1bde31b27b6cfbb18e93c167828c2f1eda3092782cf0518713f167e28c2d1eda308a7e2cf05186d37ae6f58c2b1eda30826f5cf05186936e66dc8fbd178d36e67758bd29bdb37b47de8bc49bdb3bac5e84fb99f723ef45e04fb99dd62f326fdcdfb1f72374457c4fb99f822c1a6fdcfbf1629380e7018dfb1ba22bda6fdcfc11609380e7df8b129c0b38147018dd115e9380e7e08b029c0b3efc5884e0d9c1a38146e88af29c0b3f045804e0d9f7e2c3a681cd031c1a3fe455c4e0d9f862b1a70bce171c1a3fe455b4e0d9f862b1270ace151c1a3fe455a4e0d9f862b0a709ce131c1a3fe45594e0d9f862b02705ce0b1c1a37f44e28e049c1736cc4f74faf9f5e382c7018dfb13853ebe6d989ec9be337c47d78fb91bda36e46f58fc4a1b7113c40050d984d6202c12f86d110113e6e6138fe91851344636a844309e2416a7ccc6ef0de23e6431b8d111f353d2e3588f4a9c4f203419f8e26a1af365c06d80c5016d3fce5c78b911ee63fca802c2312009435611888070f464012869cd9507920f127d4c4c31f513f9e405833f1fcd434636282249f5736647d54f01901a0c8478050cf901a06ac19083169e17365c78550cd9b2a014401f50cb9b2a010c0d6803e9e63365c06c80c7016d35666ac8f309da31b147744dad9b5a3b426eacdd50ffd43267e681589c8339044064cb183f221440fd4cab995632c40fb50c7900a3c5c41f8134a18b200428988810a21430e2cf8dad0eca1b0c3f44ea19d421ffa746ce8d10113b7636d8edc9d573aac40250c1862a203285fc30f101942f618b880ca1770a8440550b98a5a200a85bc529100542d62878800a167143440050b18a262002857c52b100542b629388029b47368c2d250ab894e1ffa854c1c9100d429e6cc85aea14b369c3b650a38dce2022850c71f1015427e393880aa13b1c84405509b9b4217d284cc71d1015425e392880aa12b36ac1af5093811e1ff2848c56b1009423e6ce83faa11b1a04403508b8cfa201a6f2cdb71bc942266cc8166a10f19fc40350859b360eea6d2cda50d91420e1488808a103365c05b507f8396201a83ec1cd100d41ee0e88806a0f3073c40350779b3e11f283acd95007d41ce04987fca0e3022c3fe506f811a1ff2836c0910ff941ae6c9801ea0d30a544045067852e2022832c2a31015418e155880aa0c30aa4405505f854e202a82ecd9f01ad416e6cb8438a0b3042440150578216200a82acda302c1414e0868802a0a31ba4404504f89461ffa826c49d0ffd412e25287fea093127c3ff50478dd62022822cdab0fc5410e3c9880ca0831e5c406503f8f1e203281ec571100940ee2858800a0731b8c40450378f2a203281ac791101940ce188880ca06304d4402502f826e2012816c133100940ae6ca83c4a05315cc40250278ada2012812cdad06c9408e40185351d3940366cb84f301e610e422e88029f9320243a78f651ea5370e1ca87fe9bfb37f46e189a3134a266c4cc89750ffa02644c2898912f23f244af806f12c1370e6e18985201a1ff44ba89791f92257c03189609e672e3c7998b90a043202c1a3880b019637d280fc07500e6362a80ec2370445406e50d84cb143939fe73f8808a03309746c550179b5a0d9280acd930bf20e841c64dd78986375a809ce311ef2131c6c850118d4e1abc40c4fc59f8a24226e1cdc313193af675e8c4ca01f3af4625500d9b86263a7dccfb912693ebe7d78944a017201c2e186b90cf5402640083cd200f200429b850ea00b201c11b85c30d05400e536853b14dd40064008535088a144a7ffcb8f0d3a2e427fec3a30eb612d27fdc593072e12fa7fccaaf1f9a2ab27fbca7b14fa29b45378a61109229627facb3f0c962d027f9c6a910313fc66d880511fdf14944014fed843e20cc1144feb8b2615a27f4c76105ea202a7f3c17f05553f9606582a89fc738ec18c4fe185e63f4a7efce4f055221441534fdd879a1ae47d2ce491f4a36427edc07702713f663d0879d10313f5e0d382249fab0894429821e9fa70b6442a82d09fa31a6434a88189f9f195c32d8e3f9c7e2032731c80307c6398a7e6c597100a05342ce88029f9703f407d8d8a9b8f09241258dbd87c610526e5c4630969372610a869d100d) (ReplayFast.packedGroup 6 0x2034079880301fa03ec22b83a322a21ffc921c4c3097e12dc6e08eba99b7203440280fd01f601b466d86c522a2087a920c807079a34b48434cdb900a203440080f301fa03ec03680dd22a2471416882d31fda08848f48fe905f20bac66d823f0462202c40b8807066245c485e91811eca0c6c40487510b8611243979038a34b200c29a91a4a47f112c3ff523d8796363291dc33f0f92202a91cce6b20e148de7359070a46b200409f8f93088a1ffa919c99b1332027c0528d8ea463416c6c64d4d9a9a3e4a917c5831f2548b66c88e372457172c34952298a722062913cb87173548960209074a4472e6c5d451c3832a470a910cded17b9487e06e8e7aa43b454c10c8fa2a4370bc416d52199a26342c20b521780da08cc110818f03163f2a90ac1491d45484e7248d910b961902908c2310441483e2df8622a41b412468a904aa41717147ab520991123d9a903d12717ba4804902cbeb24072fec6054dc99b92363a900d12f1f8a3ad487d8e071dbe37fa8ffc2af102d47f629b8d90a3f736dc85d51dba3b6202a8fcc151102d47de10f819703223f2a8fac22510ae08828f9c8050ffe0e4c3a7844b098e413c7488dc1027e3c5a8f8c47f090636328f7ca4b14c13e8e3248cf519ee3ae41cd863b0ece0b6c3ff87571f4547b631088a10c4547ae1e5902aa3d30bcc8e451e784ee418a8f2c3a31e3d478e29b90aea3c3350486251df872236328eec5cb1b21476e15782ed20c1476629b83db215d475e36083e3074610528eac06d046208928e9cf531a9a411a8e8c80308ae14d485c51cf9aa6351c85c4efb8b86345e30f8d170c4d38e64038e391c6e0f3477d51cd900e170c3d88f56a3970f7c81551c981ba0b428e3cfc905be0c6c40b51c5900a04ec0a1902ca387037417d82d09f9320242e1844b1f914706402813b028240c27b2c7b51eca201a8dfd03b1a623e4a8bfc80922da45fa8dec8090ffe112c3a99050a30b393c8c25171a2e2200a8ddc8070f62402a8dcc57b1e4d46de85f8343100546d6033806b1b1546ce7f482d4a3633fa417d8636a35f346482651ad9b1a464c6fb51ab81f203dc8a851a9900642e4857845707ae39228d3c8030f8645c47ce8e49234b116c85c4e9da17607cc6db8db11d39468e0c0868f03e546862bd84810ae9467e403816f040641ea8cecfe905e218da8cdc0e301ca37628ccc5c12071465e05480a7102d46563af8dcaa32712342458d8ca323123c169518f8b6a1724853518d848e0184115518b8eb6132425c4f119e22202a7c2c6370c7635847c251898912121c6c65187872237da8c2c80b01960d1c810863f0c76060417f90ba9e17121c78551839fd20bec8c0cd911c921734320517f9012411c82885bf089236426b4d0511ad23d4a8becf9d1c9211248594de7900e3dbc6f3517b8d9a1b3c6c651798b72429a8bbc807079a42d469c9086a2eb03743ff857b1b8240a28b9c2e322d145c61eb853722df3b8c44990aea2db1cb43978d90a2d74364128826510121e9481a4f6f80921ff2829c80320a620bc7b75157831a01ac8ab516985a6210416d501984b640628b3c169211145960be90889daf3b5c4065163901a0d0c85f916181f203dc6c5515f82da42228aec077048e08aa8adc26322b30c8418c4f439e86202a7b2cf65065220227a0c6cb1e820b8c40451578046037c835515587fa40aa8a9c23d0d72201a8a8c19b033a362a8a7c6d30daa36328a6c4e51001452e36991498ba6429a8a3cb9b173a3bfc5c18b6516dd451640284810af640f26f0c2e304a237828a1c80b05620cd4831514190160d1c06490ba9c2b38348838a791c26340c5468e151f8244345328fc31642439c88a8a7b1c0a2d2c86f8eed15222d7c5b88e1721d62c8c59b8b4d16c22dcc88d8b8922422e6c8918ba9224e37b48978bdd1d6a2fac6fe8bfb1c32302c76f8fc521f544fe0239092a27b2f945fb4fb997b22ed47dc513b97262e9289ccb6b170944de5b58b7ea1bf2d145ad50e796362cba702cb1b16693f0e7e18e049f833f0c7e04e1394e62a22708ca73151d38365238a5ca1cb291c5314df99bf228da87ac9fb142136ce6d98a0aa1f327ec50550f7a1ee43e45ca50f7a1e643dc5c050f3a1e643d45b650f3a1e243cc5ae50f1a1de43c45a350ef9f7e43bc5984fbf9f7e43947068e1115bd3efe7df8b1ca1cb439470990e71541439687190e51515438e87090e314e9438686e90e114bd437686e90df149143766fc90dd147137e67008df9144538066d98e01141936ce7048db313f944d66ca8065008603c401f4f2999de33ac7944f0d9b2e1b542808f0c9b57160c6d586b70eaa1ebc3f151338f9a1b7a898c7dd0bc13af63ec83d29bdf0c040ba4f6d86aa056a7d7c3530659440e88189891f5e3db44d04e09a20638246f7898a9e0b3c1475e4fbd9f7a3af287ecf0521f944be7de90fca25b3004608512b97fe3042894cc01181d449e5ff8c0ea24b2f7c5f8512397be2fba890cbad1b71447e5c68ba0a23b2e2c5d0511b971a2e7a88ccb8b173d445e5b18b78a22b2cec5a85113967a2d42888cb3b16a5443e59e8b52a21b37ec59350eda1da2c9a681ca951a05442e54b8d02a1d32a5c874510994d629fa883ca6914fd44165358a809be728fc5294dc59b8a28ba7e3ca2d1f8e285a881d1031be6259a881c96312f5))) (q (q (ReplayFast.packedGroup 6 0xe8c970d2cf1c9149de3839042a41f39249078d90a51b0e8c96752a9a5ae06546df87ff100a20040c6880319b608c48a9880720164aac9249263088a14d49548f93251a4b5c40081951fd249dc8e8528da51a03746e092dea51b20140368e7d0b0608c4403880319b60b643ab82df251a4b4c11a822d100a05440a1881723fe0cd40759060a51b130c8e884571bb61efc3dd849325194b7e26184571bb549267249248a5b742ec8318cb71982454472b92daa4cf1b140f79266a34f469c72752dd96be481e5ba8b87240d4b6e65381f6a5b339246c885bf0c4d4b4e9698802a5af336c9258804a3071b2c8214f3998a23ce43e1880aa4972004401806d1fda088436282430462201c8a987ff25564874925880323d2472440592d32305492e1d192d51c9236449258eb8a5ab115c92152d38f86469290ec2330d8a4872968cdb71bb549169228626a53f3fa431d4ec79f36304c4058ec719a24a7a934c64924d1402e40388090e9e112c2e1900b1cfe187c1e58391229d33461a083189bab1ffc26184451baa21e48554ce390160e8c6718801027a04fc10c87ff00da111491a903b1a8a39ac25b876705b20b9416f904d1b8641b466891ff23ee0cdc83080c9020a41d48a852cfa5624b0c95152cd898648d46a28ddaa597041489a52c9a0a2453c6908d1f08294b1e16f8816a43f20140a3921ea58b10b484952c39a5634d420b528190160d1c94052c18f4e42d295fc4c31b214af626284b8a577075c0ea8f42a5732ff48969201256f302c6068ec117e62fe295ac5b3214d3dbe9559007100e3dbc76252b39b6e0d3438b880b2503060494052b19a5e349c20b52af9016030415a8e78a55b29b429f8a6ea557200429b83cd25454aa640085810a664312953c32721293d267a1906103aa32dc7a48ec4a54b2dbc5c18b96a5472004859888921693cae4018e491f3a3caa950c3dd1fdd4a7e61d9260a20725d4881529d9ebe418294dc28520c14a661cc9184a52f370c83852959b22366c72b5293a47e20026f8ce491d2a108c29e8da29f773eec6e18df0993f200491b8535088a327c8598e6b21254a4658f8b32a51f286c26c8a1ca443202c79c8b75170e488291bc8010a6a111491b90b29957424c8388cab193e363a946ce9523d94a2e601874518094a264038047040e3b12943cb8f04222e42942c8010ffe04fc91a84451a9e412a941cbe717f14a068ff8dcca45f201c2e287f502e53a767038dfe9e1f372c2318f0ea4ff290c52550239ebe418a920cd31248149de66d88030f86202c40292770432408c93f8803100214d481187c310160d241798e9d030221f435e863d0c8e48ba93fc80308ae21f425b84c30ffd49de8f484570746490c3ff502390061f0c40588012046200c40085350f86202c1a4880523d20bcc10c8e9d030219043238645245d408e22b90231b6249dc10c83a324861ffa917d22f0ffd49f61e5914ea45f49cc222922f1d4d49ee536854114dd49be6db871b030249ba93ccb8f1e9a2e42698cd391a62421a93bc34923460e8c31b5221a23e451c8909220a4eb42bc6a28feea4e7200422285811f2534ce7918d331ead49c60be90baa4af16dc8534dbf9006336c402806d0f8a36fc92b88009b7f089411086c503de07ac0cd819d1f96398c90583e3100236dc85785371b22484c2e58fe90d2642ec34f875d0eb21c14821879d10061e846df8818a4af08c440388030f8a1e9c8e89256a4df202c19a82b11b9948868918ba924c248845f5526d81de03c46c54f49994a362a726cfe91c9a0b62659c63b114a18f2726cd9b0f4e1e94403880904620b943ff8e451d9e3934652804722a232cc7a48f5f0ebe202a935c3990c7549a61c9875723d9499e1cc8e630c7e36dc2ec90baa4bb20044028e7d027e022491a87ff1a8a352c6a792432076376c1d283a1079611fc835925d1b19499675d84b6a4c7200429a9234a4c3202c5fa8ec1224e2fec6059200a4bf2b5c7678ad8a4bb36646c5525b9762454c5d9525995ae171456c51ff856247fa92bc23122a638e292ac5c30dd9494e536854b14dd47de09e813b102d485e21d905aa4171f141f18e631a8a42ba66dc80500da203466d920b101a20140369217048647da90bc805101a485c07e80fb19b601b48a88fed04421b1490e520ba17e482c1218195043d482e1a18803067e202c19e8331100a01b49278233031a0882787cd0f0979493e67a8cf7100a01b47248fdd044a08b411a91530ffe0e4c3108757249e201486380dd02763c3c16c524f8736118c3af84c7096d3f7636283991c9d481e88f914722422ea48918ded240d48a6299922899b720140368cdb0486065410f4cdb900a01b466d8233031a088266dc801101a336c85f834310060cfc40587c9206620140368f65234a3f743ff91a5100608c48a98807249e118c85c853724913f7611286c522e21d7c8c0523b8b7a189c6b58f22a49336447d285bd248b21e43124cdb901a201403680fb01fa03cc400880319b649148a88fed044208c48a992491eca42f419f923b10161d7c9285249900e03f407d9151100249243b3875f1d760b6c40580e50ffe3f2c3ab91651fba482a928c803249a3e748d4524f90063e747249241a48242ba926c6c5074618ea925c5bd1ac63c8a924c6c5048e0e8c31d8e49079a491e7c09086a48b) (ReplayFast.packedGroup 6 0x2f545ab8a85100a0b441698e7d1fd2334c172813f010a47dc54d917712ea266479f8fa51c0244249319235250a111492e8a271a0629647658d451aa6341481d91e9147644345328c051d9a0f2c4058bf31496445453d85d7233e392c7108f1b1015467e5308eed15222dec53b8e17151a43ac7fc8b231ba22cdc58f8b4d16662d845a48b5f233e481a96bd22119b6201496b8dbf101620043d3880723aa1b141d191a6a4e30d1c938519fa4aa2f8a6dfd2d72442336c4028dbf1b3648740c688010c921e9c3d28f65100e20248ea823125121b148cf8f5f1b1e0e6431d8fe91c9a3f7c1658cbf20cd36fe66d92d70ffe200c79c8a571f36304c7dd880500da257c5ea8a3317462d5c5428b2b1b7e2dec96a8127024232e406e8dc101ca2a6450389f520363f1c874819b031a0b2c16691511f962c5c6528c3b1002290492d8ff50f4e1e948018db51be6201c5b3880917c6383c7058eff23aa08c492f8ec1254e28a450786c5048e08fc1228ec5147a28944c281d703aa293c51d83a32206292c8d390f914c22fd483192db21763cbc8ff8db71c2a02846ed876f099636bc85c50e980da088411888070f4e200296ac7ff1006201496a88010f4e1e943d08f650f3a201c4048be323aa43a47f482f30746493492886470c8a1efc7538581098a12dc22b8df0a1d3295c4018805033606744009003148228cc6da8fbb00da257c40391d5048e261488190ff220237146f99107048a08fc362818d24be08c477f8b671fea496c7e58c3b162e2cac7cd8c1317aa2e8c54282d905c20b7c4fa90f5145628f45278a6514f62a44874910d222a3bb488c912122464b1409f813b23ee47fc68083351d8a39cc6528e6b0a7645448008cb720c21f0c8b890b90e2a4602962d25f1dfe3fd459588031e722a6470b90eb16462cdc5a68b6116e62e1c5cd8ba91bda2f745f592610746469a96ac80300da3fb411091e905a21b14123823304623fa440383a3249a3a2c8a9879f25aa191c3228fa507ae3e3420b84231d4d48760368fed243a0882910c1951aff090c7f64daf8a76415296bc80319b6201403692d7032a066c0ce818d1f9620043ff8daf0c920e4c6bf87ff25ae06346d78393032a1924402819b033a20046da88032006496c5208fcb18763fd458b8b2b14ae3e6c6098cdb00da2f545198ba316ae2a1491087ff25ae36bc1c981950c92336c402806d0d8a08647ee83990c7618fc7f49267258a06047f4818d072619246cd8cf9100a06740cd8fcb0eae49a43108d59100e37a496d913106921f6c81b8d7d1af61f5a962c2d9024232e48a88ca5098e4b148425221a3aa08944038b6522a649648f692690c4a402c3a787550b6e2f8c95482d9024203746e08a99140e27d480d839b098e383c7e38e0b145238c425f84b91be6283c51e845d0eca441c5128a4f1a0628ec532910d149629ec88a8a6115223bb453b8e17151a43ac7fc8b231ba22cdc58f8b4d16662d845a48b5f24422dec3e29043206e1b743eb91330fbd35fe4058fdd0f8647541129043206e201c8a991ed24d23aa43aa92e505b23fa41cd88031c9e18f46bf870d217214e429986bd10314b9606e8dc107364652954c8011fd20bcc1cd84c7096e12e422e8483092a12446c683cb207536be3ff880525ae066c0ce8801031a3f2c0ca880319b601b46d792d7032a36fc5bd88050336067440087ff1b6a200c801818d24b629047e58c3b1fea2c5c5958cdb1e72295c7cd8c131f7601b44af8bd514662e8c5ab8a85255208943628247130a440c87f91011b8a37cc88389f521ea28ac51e8a4f14ca29ec54890e925ca048465c80dd1b822a648a88a071c2e329480d83a321f243b494b8a251e5e4b3c8d39115147638345fa8a4b1c26298453b8a8d1ff2380c7e18b23163e3eb45998b611692445c5af8c9f1c92364475c8d651abe301431192070e9e2f8a972c80500da4aa411282470d8a1ffc96b819510064b9493192e3100a4b9409f880324c6336c96b81950ffe4aa40368225048a08fc362880105b21d5c92082df23ee48dc8b88f6f03aa450a91bc6c51c924a3c6c85241a4c620040ca88091f2a4a4c7ce85371b223e9c75c4daf90161f0c96990431f3247546d78807248249227ccc80b25a6200c3e186c522e2469c8c08f99073e1c149508f12993f130c22b84bea51f493475c875f0b9e450a972c80519b64b5c0ca818d033a066c7e587ff255201b41128247048a08fc3628dbf16f630ec5958ba316ae2a1473e92e51fea2c5c40188012006295c5208a331b6a3eec4af8985220643fc88089f521ea28ac51e8a4f14ca29ec6e28df3220e2a448748a991c2e43b488a925b1e723e6c6098bd5251e111429a92d3193e48dc512927325463e4c5fa8dc31bc628ec7358583004e292c8498f6d14c2331453b90c9151a0bcc7fc82d91c061d5c5918b37169a2d8488b928d05c20b7c40b91ff1b520cd48308f491b6e47b477990b8a51b20245f0928b240e2d7c5a48b33163e374456b85c715b14b969718247048a08fc362880300da0b643ab92e505c20b7c946818d033a066c7e5819500da39246c892e71b864a5c8378ca5198a454440b91ff196e0cd483087c324ee4602973c6231abe3ae2972c8011012112c9468809031a39246c885bf1ad240e431186cb0e864a5c6529151196e39e2971cfe9249a)) (q (ReplayFast.packedGroup 6 0x1d7c1d192cf1f0a460444a92469d53014489a4f8789863e1c25f52e58baa36328cfce4f0ebe3924921c4c3248f116425b525d8d8a3fa492e8f851c92225491a8d45096d4876402806d25ae492c90f91c10ffe48847f68221243a1b14123823f048a08cc1188235100e0e8c8a992472492130c9218db708b235046a28d4710160d1c91a8f171b823e147f482db217641843ab818123fe413c81c860d1d71492e40292d719b62d5c925919f25ca3aa4071915120fa475440387a710013aa60c688031d523ce440552e5a33e492c0c68803100a01b496b87ff19b62d5c972880b0f863e6406e80e31b82454496f84631d5e41f485c91d5044a34ac403915324913e6666d880316ae4b5c925919f25ca202c3e19221100a01b478b813d027620043d387a51eca4b4c403880923aa08c436282451f3245c48d39181073e18cc7f482d905be3404762907b008605c41469151214e365c8408d8d1b6e4a82972c8051e72038c8a8907d23aa201c3d38800a0fb01b410c88010f4e3d9440390cb0086076483e4f39a44206347fa925b162e200c79c8a57100a01b44fa87ff16563e6c6098fbb12be2f545198ba3150a3c5c09f813d02762a6c4008a411b6a400c3d387a51eca382c4038b6710122f8c8808eff23aa497c6e286c5048e09146f98985220e440c68190f5221a28ac88a8a3d1dda293c5328a7b1522385c8758b23166e2d345b08b732236448489192e5100e08c417982d905be3404762907b00860a347989150a5cb281c80d83a321f2289479791a7147629345308a77151a3fe46e88b1f16662d245af8b6f17122e6c5d48ded17ba2fac9308c3b067e0c628cfd24b031a200c40292d719b6467c972880500da1ffc0c68393244219246cd8803255206343248803100a01b43ff86c5048e08fc12282191fba497493383990c7618fc0c08d05031a192436283990c7e060492e8fdd0726366c036926923da0b643a780dd01c637044049151098e12fc6db8fdf21763d7c0f692249a0b201c68280dd01c637048a884c7219612fc0f691fa9a0b06041cc880500da1ffc1c98cf919ea3c5c16c813f1a0a1d5c4048d5925263ed46f4904d0bbe346475e841707ba379a954d1d5044a201c8a9926923da18943a785b710124aa406e80e31b820b348a8839b098e465425f8db725c64a3a954c7ff25520b62972c80b25ca3aa28cfd24b100620143ff8cdb233e03740718dc122a2365496f8f13100a01b43ff8803233e03746e092df249606349278805233e0374503806d25ae1ffc80d8fc72496038c8a882cd1b8248840c68ff524b62c5c66d88031e72295c4fa8b2b1f36304c7dd895f17aa28cc5d18b57150a1b14123823f048a08644c283a3232a327c5fa8e4d027e04f409d8a9b100229049678db5200637cc7248d911cda382c7079103220e3ae45bd8a0f145243e46818d651abe173c6b18a25147a3cbc6028ad9172228ec5278e0d221a29345328e13222a298453d8fc114ee2a448738a8d1c2e437c7fc90eb1ba22c8c58f8fad16662d845a4911716be44645ba8b7122422e1c5c18b9b172e2ea45d38ded1dd62f745ed912517da449c5fd8c0b240230ec19f906323fe20243a79293207139361d186c5140e295c40189f50ffe2a149678e4d24f2496454c8bf50746261480d8fc71fea496c58b8b2b1f76257c5ea8a3316ae200452092cf1b6a400c6f98e491b2239b47058e0f2206441c75c8da10b7a2dec5078a2921f2340c6b285cf1ac6289451e8f2f221a301451d8a4f1c1a44545258a651c26298453d8fc114ee2a448738a8d1c2e437c7fc90eb1ba22c8c58f8fad16662d845a4911716be44645ba8b7122422e1c5c18b9b172e2ea45d38ded1dd62f745ed912517da449c5fd8c0b240230ec19f9063217633046558043008a422a726ce491b2239b44038eb91b42432c02185cf03da418c85d8cc11955493e8ea8225100e454c95592489e27202c3e191950ebe118c75783a1217234ac7898e4b240e3642754c80500da1ffc1c992210c923f748ea880723da1d5411291531d5249a473d82d907363384727924f1b5236fe3618dd30d7a3cf4842528f9ebe39e2971c04b2449481e6b29098a33f492c0c68803100a01b496b87ff2442336c78b92631002467c362823f048a481c40292d700da3c5c40187ff24c648849258cdb0d8a091c9718245047e1b14931813f244206348048e491b22497416c875723da0e4493e82df251e47da971d2e30432091411f86c51002498c09f82d90eae341440492931f2a46fc7ce8eb91f4e3642903c80b1f321f0c8b8904323023fa416c875722fe0b7c8fb8e21866249c28cfd263027e01b48ea8225100e454c80492489a0b201c400813b027a47fc16f91f71a020cd41928ec51ce639ac29d92a2a4bb3fa4926527186360c6293ec801027e20249498fb524fa39fa925c80500da336c1108231100e492c3d38800a49720149258cda99a710942118818a48f4ac492352d7a4422cac66d880500da2e8c96b80f3108a03bc0788c3b100245447f682210d8a091c11f8245046608c44c2880722a61e9c3ff921d19a603746e080e524da0e8c9678f8524923fa43af9243101636dc9384cd3948228cc40087ff1b6a27d470591011f76257c88190f5145628f45278dc51be6454c40387a7201649647fa925b16ca2c5c79d8f9b1826) (q (ReplayFast.packedGroup 6 0x1ffc400857b09da3d263d3903aa51b366c6c850c98f4a1e6a662d1bf25953a466e18e90a3e720246c6914f23e53db67b688049bc7378c4004f6d8b1e45126f1c4ed1f6949ce7fa8b489edf08c40da91f4a46f189c68b8d6b1b213e667cc80f510054af62c692bca48320340798e2a9f87069c03682432539380e6db84631b9943b61d18418a5bb02f48404ccd999a363a7c3c59323413b8640683211dc138268818e091f0e261292fce1d2421461e1ff8489073e461a900c75f1cb24b947424cb5996a42ea95cd14f22f13e6e3ad864719653f7e7ef8f9b25713f7e4048f9b17fa44b47ef9200a4b73e6c92d925f169e2d845a492dca4c33e6c93051339f3648027decf9b1f79448692d91209f73497c92d8fb89bd73e6c6f54eeba4b63baa87fcdb521fd3f0692c8fc09f7f36d492c8fbb1f7e2cd26e8d2591ba1438e6da8fbb21c62a3a875d25921d5443692c910c9c1736d470551019b6a4402879cfbb24b236d48798b7ea1df36d492c8fbb21dd43866da8fbb21c143c67dd8db524b243c45ad4db39f7636d46d94d7d9f7636d48718a889bf336d47dd8df89c0336d47dd8e009c1336d47dd8e08a20736d47dd9102a1bb36d47dd90dd14c537ce6718df2a25f3e6c8974f059f363c1287ecf9b21f93f167cd8fc4a24b497c8925123a4be448a6f6d25b1bd936e692d8baf1b7144c692f8bdaa003497c5ee4ecf8b8a3b3c40352c5819242026f8cd8b1bb205f40f94feb9fd62012753c8071b1a32fc2db8f56a4a3038c0728d8a9b5f3fdc5208a4a9c2b153c2a58d90a5b7090c10f52a7901636448b685cd1da943a63b082d09d27060474952d58baa495a833d08b1142421a65fc65d0cbe3632726c7c323071e8c8c14c9f8ffe42ac4458f66a49f0bec06f82d09e270e8c3af8636a0af3f342cd9056a32b39ac4004de7901a13ec3e2903e9faf08c47eb4ebd90061f0c23190b89bd3201c1188ec4a54b201c5b38eff2549356640284fb100a3cd42c888970ad147ee2c984bea44b201406e8147205d3f7e6058c0d1ea22fd45fc4d0598064b2c6025267900a052402f9030a5533eec6da8e0120363cba93ec2d310de0b52813c805204e40f41ff8eb09d0308c474052b79f362ff495b912d21fa3f1475a90fb1dbe49f2856d0ad11323fba680c6c521a208a40339150a543164427c92a0a34f17dc2fc8d8c9f33139c4004f398e620afc405507d831a4b261198ea59d4a088a966c57b100137162dd8f5299c736d44fa8ce31b89497e5ea90d917ad36d63ff8db51001496692c925f100d496e92d87fca4fb319c70c4ce39c164402670c80b2176373467091fea46b202c0bf919f85e242ea92ec13f252640ea805c06d242137d66fa880a9daf203419f8ed6a5971d143a18d909a7b200440185371a7a4a8a803c801100614dc8038d3d9a4e42ba72ec80307ae3e347f7839f1cb93e1e4cd80991331481e9039096a53b08c411551f38b723d4a91dd23b100d47668ec88029d531f143e590bc9d8f343c68c84169c1f10fc82451e390060f5c8f14f2d9e5a00a48354e6784861b147248fdd23013f1e400853508923e4a923c751249548763ff874f08963a42925c2e510114b5e0b692d69a9740ec6a590b4a5af05ec8444cdb96ae20140368cdb25ae492c90e92471f8e038c8a890cd0086399c4004fc7a44206347fa925b162e2014036921f140e1ffc80d8fc7238227d45958fbb12be2f545198ba3150a39ec78b814b029204fc09e89851536200452083a31b6a1e9c3d28f651be6382c7079103100e2d9c4048be3141e28a487c8eff23aa497c5128a3d1e5e1b1451d8a4f149a299c7fb91051522442c70b910d21d644545918eed166e2d345b08b73223644848918ec70ebe393c9218e4925864ac4858844d1d2e36dc8408ea922a13b1e8ea823f1dfe496c5ea8ba310163b1c1a391ff17d62f746f68ba917362e1c5bd81eb03e2373489a80c922a1491e402806d044208c440387a710014876402806d25ae492c90f87ff243a063492380e31b820b348a890cd25c6010c022880723e6366c32483930736131c8f68e31097e1d3c4058db710120d1c94e51f3900a01b43ff92a3031a487c91091f325461b1412383a325863e1c40392491c9236444508eb91ac6422a8f9c22522a6387c69883a31f0e3642923d21d031a201403692d72496487c8e087ff2442336c73d8f17029604f440092470c9247cc2639221074619241c9908524d247b416c874f1fd22024926863b0c7a12dc25c8225080a10246db8d3d090608b48f592e5250147ce40391d50d8a08fc7ee924d23e63ae44058fe910120d1c8ff818120c5491e91081490746200409f818d0ffe01b4923922102920e8c3ff834725960d1c91083a3100204f409f814b031a1ffc036900b068e05241d187ff0d8a08fc967925d233e1ffc0a483a30d8a4b3c09e814b031a0b643ab92350ffe130c9428ce3090649f291ace491b223ae48f685cf0722418c8ff927ca0174754112822d22a6021c8059177219a47fc9249151098648d40648d45096e3fa43af9060a597201c8ea86c5259e49748cf87ff05b21d5c0a483a30d8a4b3c96586c502920e8c400813f0ffe130c9669235088a338c2418d5320764b2440452cb9c92364475c85cf228242ec9659150a48f202c3af92470d8a4754112915322ee490c9248806a48f) (ReplayFast.packedGroup 6 0x44047e053e7a202385a885d10122154f968808d02a1df440487750f1a20243c29f1c17f1d714f8640387a71ead414e7b080ef100538568ca902b09ea200294fc2f1253d4f7e9ef8e150a6a414a9efcd911c2a14dc82953dd97e6202c6fd8bfb1fbe44b45f3913317c63d4460553db900a051c73d53d980ea00b48354cc1901605fc7f38cc121754f5e401859b08c60f5c85653d588ba3442656c1fd195a07ca9e9c80d0f4e195c82153d1832a0bec78453cf9ffe2dea93fca7b1fee400c93f53cd90023e748624ead86860cfc7568802a7974a1c93c8d9b1ebd4f2640684fb0faa1efc81b4f399c923e941c991eca5df4bbc79c8d8ea65f0e6c99753c79c2a2002912c805244a20c490f5253a4a620027bcc3a30b263de29e2cb3f0c9e2d029e1ca7914823832850cbe117cd49de79c9276a63b483498e904aa3af166c8eb50999016426445790a0a78344045f9880b21ca29dc5468ff9163e2ccc5a48b5f16de2e0c5cb91311bf62fec8968e0d1c263f0487390df226e44ec5f48bf9181a3f147828eb51d3a3b7c8078deb180e30247a88be322794a366018c050e7a4a329dfd26310053e8e7d19248a77b42ac9ddc87920954bee97d8800a77320041e584f520754ede2bc857f10314ed61cd84c709713e9e4048e371b224b2c2e08fa7213549de9779276a767330483153b187be10529bac39d26e9467e8cf880aa75f130c82753ad99d633bc23f844108ba4e7a9d5c80b01964bca9d4c4f109ea36327accb3f1eb22d029d3c4450a6a130c83b53a588c2416a880ca9b196a2a62892d12522024e8c5075101a20228a29d1ca1b143a210c50353a196ae06f45aa528d98064a34602539fa29e48c29cec1b124214e6e404844b0b864e6681c88af1ea5466640487b10a6e14d48b691991b214e5e213842d1b214e560368eeea72708ac11a822d102d4e4626f84ed09de200c406834103623b9a72fc80b0682397a90dc2652435428e40490a3114641429c7c4ef10014e361fe83ff1b194e2e2fd8220a713037409c538790021e9c27292a29beb202c6fa82fd02fe21a4832538596e6302c5c38bfb27072e6c99e92f4a7033f341d184b89e0720147818e7ca42b4854402537f87464dd29becfcd028e42ba9bdd13126f32e5c5cc8fff16f644da9bbc7ff0986111c82553758b36372a882c06d20f94426884910514da29bc5328a591092295a9b9cf5b217d4dc640487a51ea54dbe40087a5237d4db607992669ba301b49929090a00306dc96d4e0f8ffe364c8358d8d1b86383a8e3ccd9238d36fe1cc8dbea2fb45f44005121a24240026dccdb92001448e6dc91229ff33fe46e85125a20228aa800d001224937ee8008beca1d743ac92c8dfb16514dae8758b24a6d343ac5914ded975637b299ac07926694d9e77f880724f2134c2688ff2996b1ffc2c28800a57333c495c5177a2ee200296bc191035e4b5a99fc2df267d32ee65d82cd19694d9609f929320954b562fb92d4a6c704fc9499048a307460c4064e4d9c9a2032905d20b10054936121924c9fbb090c7ee51a38692468a8dec2e3237946e68dc8804a36f13b440684ef09be46da8a5c66322954d8627583cb22a94d7e12a817d22bd45ce0c691729fcb202c1a08fe4a5ff3d941955015872240527c4cc03180a3e2497f528d858e4a327d5c25b035205b47d5502fa05e2012833d067100d4d76078807903764332950d2a110053e5e12a81b702fa3e5a9adc4e9087e121c82d535989d60f541e39154a1eb43fc87a53579f9a1644816513fa27e1ff2711ce23100542b68568802a6ab0524401535380ee08929a8c7a7206d4d3e3e29036a69b099c1348d8aa69713b481a4cdd85a60b4466e82e7102d4d267ad9088a68f10fc81d5345a29e410a9a1c80d0cae1f048c1534185c60b4a99fc8090ffe112c3a98e7ea67b2ea46f6533b874612d299cc02f20d54cde22e9330a66b01ec6c553338cae2032998c44320b54cbe26384ba9c470524711532d88a2485a995cfcd1cf94ca60798cd0a2b745648ad82611b154c36400930d20754c9e400858508964c3492e532580de1ff2991d12122454c867a8880a9dd72e5c898d131174e3baa98fc1e516f54afe26392bea63b35446c8531b970e488e9118deca6333b0477e880aa62f2cfc3258b40a62b2cfc42d8b40a27744ec7dc531383ba2dea988c80d20662194860530f874618ea85bd0af111e42da7b2cf6510014c3644c8f7aa61747fc04e80a31ebd4c264018a5720064c1e5308a769d0f202c179905f10a24bc2704c7fd12ea3822902cfc52002481279fcf3f1d0e205a665d0bb19964182982c809088e3d4a963c2e1258d3fde53e8ff714ae2982981c1ab06863d52817d02f106239ea81fc0f301ea40fa980c26722c949ee6c58f5d20d54ab6956927b1b214bfe15d8816a02b120c80a4f6190060d1c7b04f1580e24be27c8cc03180a3e4478a52fd94da385453752fb889a1ffa97cc04f20e94a3615b82c51016363c39d928ca5ef2e6c6058ba917f637b497ad00117d54bce40582f321754bc640582f320c14bbe15e873110154bb62bd903aa1b7202486d9038a5d707e442781f6a0ff201c83d882b20fd4ba62c88feea08f411c404509d9016427c448909ca32b46543fe5277a596366c6c7506f8af646248485047a146222c82352e79b3608346c74ef38176))))) (q (q (q (ReplayFast.packedGroup 6 0x29046be500fa5ea2f9c5fd8bf91816301c7e2900ea9a717442e0909aa9a3200c3e383e30b36533e23190aca86f2d2ca1b54cd9c9218ea70cd2f528713b7e0a291fe9bfb32f453b545b9002387c6da8d4b28b53a766c5926d25893c168988c0b17ce3f145fc8f05180e3ad474e500f9e0a37ac75a900f1bfa3b7c70c54cb9eca0c847ab536187ba4d82a64c5bd0c86189274ccf6506423a62a63d171234a3642a62c7a71019530e4418dcea92b3fd4a4a53f9901a06e49fc4cbda0062962709ce131f8136866d093969adb202c2e68d6d213d512608a9448a2c720340dc941b22c603e465e54c1901a03cc9fc52a799fe33e467e92a6a7fb091c9fe54bf9bf62fea709d4a11c253bde0798ef6a663138499854bd8baa3c4a939d273286d52ee59994aea94f091ca535441971e2e44105820f102d524e5958ff5292535b66b69440a97302849854ccd85360a6415a8ccca03f407c87854b797362dbc99e8b831b723bac7ef54b595224f9aa59ca25286552c60e094a6a7f707049fd54af969250da964c1872591367e4cd899924661ab46cf9396a95b374c8b654aba1f23cbaa54c1b91afd529e02781f2a0ef116c39784490a6a41da97cd01f25f152465a6911928624c8c5b99127170e5242a52cf2f1499528e2c9933aa9433cbc7064fd5848e01dc7ea4e9d9d3a37aca4fd00f1dbd52765908b32a9373834a0954999706525e5a4943716dd510e3d19442a7432e1c91193a0a92b2dec532927f15224f9c9b48a6114ee444c59b8a8d169a3fe4a188b1f222e524e599925aa9234bdc899548f97063baaa46ca8d1ff1522e7978a4d14c133360fe8cad199952260bc9088a90f449c97a9203a40644caa42ce372426364472488a50b7a426aa41c58f25bd52062e187a31a6551fe030907ca8fb130c223904ea8f706fc9804f7f873612e2850cb7117064de48508b96a66311849984df7a71a36341cf8df69a9311142bd8d4920960e446a793f721893dde7bb8f7ea8f30f2c70f54778af62002a3ac7af0f5a2062a39cd8d28e30f7c9b0546fa71a34a286fd0e721bd51b60dc8cdaa8d7358c6af8f22a8d320041e68d312545519e27084e31b19519634d9066a8c73f3466d54618b821bb29f6c23f27d94d2e40687a7269548ee91d8d90a8bf3bbc833545d901a06c4a004fb390021ec47d9542194da50845374cc39cf6330c78b5355900a3e6427293551cf5516e8bb8d90a8af45dca2b5459829201dc73d52b58b924ad2a2bce1f1b2146360dc82332319416e22e905aa027375c6c883972025515603b90f09c5706e471554538ffe130c22290aaa8a3170c7be544f9f9a40ba986c8010f62112c986521580ee4852a1fc893287d331e3d88cc6a89b203419f916528973f2c85f51498b764522a24d4211b1d511e5c7820d172150fe67c8cfd287d51166998e48a5cf2e3c5c8928725ce49e2a21c5c31ead51066b2941ea87f202c8b6909f1e22173422d8d909a1b343468c84b8a87b376410f52db837a4b6a87bce1f1a623642a17d42f1b2136d627884f51d4d3eee1999270a4b32e3c1058b909f731cd439c8818a2030e8c7ba541f8c7a21f432053c1828639f29c7d13b271e428677f8b64a1f743ec76f526186360c7c40b53dd8372488279dcf3b27b93f7e79d8dfb1fbe498485053a19e764e849e0538fa7424e3ca0f91011f7249647dd8db521ee2e92681d3a11e76340aa1dcf3b1fbd4ade79d92b6a4b74e8479d925aa553507c9c792a8a8733cec93051339e7644ca86fd3a121bd3efea0f938f22023efa871d38f283e438a88bd3a1222d3bb69d08eeca1e74e849c7941f220243ca870d38f283e43826d9d38f1b6535f69c7941f1af937e69c7941f1bf138069c78e00a2074e3c8814f2fa83e3cba86ed41f271e43726f9d41f1be5338ea0f8ce3147e295275acf3b1d693b7e79d8edea86f4e845af5435a83e28f2a19d41f147550c69d08b60a85f17348c0887d0c79394e406831b066242f27bfcf7f1ca63a52819c80d217a211c8194e999c3e3a62a16c221106a08a28fec53523f943c61238ee8a1df507c9d0938f21de437c98a90f0a5df4bbc6ce92caa8574fdc8dc4c9d993a068aa14c3472755509e22193709e8b0d147a24e119c223fe2a12cdb70969508e40687a526953536145828f21514c5698a8b2a9e773cec6a6880b189e1f246284f3b9e76200a6a6cc4f069231427fbca671fed354e6a98d4ca84314ec08b88029d3340ec74c90b4a83f28c47cc8a329b5f200c52c8a651b5d507603682330441506e40681b906864fe2a0cc80d03623b82a0bc6c51fd94fe640693f9217d42761d1909ca82b4bd45fd54139c263f02a08c051035a44d2a07cd8b1eba3894866540d8b9a18f2a05ca6d022a29ba84ec80b0d8a090c3af85cd213a35b431c540993362664218842f1031501e92382d4a80b09648b94e099c124e3e4af932512c14f0e5268a6127853e667cc938f10093bde1a18ef6a8074da459b540186420964770884721794ffe11893fd80c208929fdc05103e54fe64368f6aa7ef13a42758d8ca7eb201c111821f0d7206f479153f39b2a36329f8c0db01be38ea9f7c24127db08b411153eb9ff229dc54653e9a2622f9a70bcf5f1c053fe68808ff89a0744048848a671a0629ec8868a91222a385c776936922322cdc9918b4d224e2d849c291329f83) (ReplayFast.packedGroup 6 0x202c7f2834104ee43029d2ce4b2749564622295069fb7053c7ed558f8d96202aa44c1b7291156367769118aabf15fcaaf558ba36a0882ac4c3cb1f65561e2bd844b209547e60a191f8a73746249065577879a541aac2d2bf0981560695f8f6699931ff466495812b0a55dc9cd93d104ba037c6ec4e6f9c12553a9cdc80d10121e8c9cd880099935604ac28cc9032a202c12882691012170c7375585ab02065417d924f05a2036c6ec5583898e413aac0c7fd032a35fa982c7a71c7148de2e187a31d7a48dc1c8914f260955fe9db90aa9e7b1a6479e4d499a922002abed24705b555ee7dd92c6aaf31ec49cd5577837248843fe5575a3ee04e2ab9c801088a412c6a790c4aae31114a87556f901255b63a7844b1cfd4e6e404874f273539be17d91b51afe4b2475281bb1bb208dc6d2802f20d639bc6e18eb6aad7203427687a7278955a620e8887082d559e404874f08821b5473f534f901a13ec9a7556590164bc606592f0aac7037416e555f8d6e557aab0c2bb0572205a79ec6951c6e0e4c79e5351901a13b49a8555f8fa61e7c82254f196ca53c2953d0c520964834953534789d24d1aaaed24705b5423671c8e372119556e13f9062a8e738a4a39555989be16448144da581be3692aabc4d71fa1555605f81109983202c19f8cc0aaa7304c7e24f3d9e7a3d9a82ec0ed20b9554619e8816a95b1ca439594aca60f292c983948caa9f43d480d94b29b7b16446de554d8ea60b6a90bc455242d403e6e082d09bdb0bec9278da505a142865bd90a1228e44c46f6900eaa97202467d8cff088e4c7481c4da581b6362a68ec2430455346626e8f3d1a3234747e88da4aa9313b42bd9090aa8f06f46bf4fdd8c923f72872ca411496439440052ad8db24b529e2d037116640d2848d091110e40f2888cb2b222a444459f8b41278a2cdc3269369255a551653b93e69dab427c4498ed4aa871924a0f54e190061f1ca7054f9a6d253e2aa0c28b17c5524e59b9492aa7f114c21e939ea9272deca49516fa2de200aa9ec3e3215d54ee116823f044954e65259494a12f2d34a184f0f8cda199c5b28b91296d4e3ea099003100143ce879938ea9272c5c7fa8b1f169a50c4a4954959656295c4018b1729293af62e1861ea9130644a4450df96563fd486f53a196563fd488a8b37169a50c488c932327413abe401880b0f86118c7578ebd1e1e34ac84b5537831a4632a9ad15128a954ce11691fea613292c984538397c6202488d8b89270554c671b84d31fa1473e3428e84a7074c8c9c15207848e01841125097a12e481c8e78d90a937295ca4d8802a8731f4c2be903ca7074e0ca1c4e258686389418c52f7a24e2dbc8998b8925ed3c1697a8b8317f62e5c78250a59a324292a8ace492a2954be7b287a7206554b62fd82d2a74350d49d0552b8c9232cc6858624aa5345448da90ccaa4f07ac774552587ba10528f2c6c123c9438e3d89464997b175c3608f129c23384465e90e2aa473924a174f8ba32a3e2aa32c3cd28c954867c092b120cd547e69992371e4554760cd92f922a1546e72491810732393aa8ccb971bd9545e9b58b36aa2b0e6c31e55139c92484c1cd8cb29ae335c420a55119a9e3642918d19324613b8e4428ee2a90f3bb4a1a9486aa1f137c8fe90c4a1cb43946fe5509a32654246c6550d81ee3902a85c0f91c8154261d0858f1b95541e26f91fd0a294a9e6a78e369bff118c9034eb59d6a37fa84cc80b08c64262a1fc80b287e4a9aa82c80509be163c8145503a66a3b429fdc34327f534366868d90aa034c24a4654ff93364e5c4cc54fd899a133c40c54fba20643e2a7ccb3729ef2d34a1a54f1a91a53c2a7ac1b1285b08bca1654ef837253baa79ce3b1c7d53c658f94b7966e2d34a189119296d3f6e7e58fdaa32f266c8cb8998a9df0cfc85f54eda95e50dc9e290e725fa504aa5bcb33286a52bc5c394b69fbf44c47ef549b90022904801949aa133202c3e385d7213153ae5c48b9aa9d33a4c7a14da59f423692a73ce051fea52ba846c8812119539660192771809445e1218ee8a1d70e5c25c53ad99e613f49d6510ba21643aa9f2d3e521d54436885910c9c0f4f948864eb59d6a381aa18d431222d538ea188b74a86b50c45b95125a24a50d29f3ca9327cd50ce5139432a5830d2440587c9069a200a735c80120ea432c73592c1100d4fd677793f49c6b491c71a540fa4da503a6dac89b1b6951a6a348806a6e74dcc4065443a886201a9aac4ed26a951f6a3e87fea903520440351498caa4522a14d42910155006a00880ca6db4db44024fc1840e0d1c0d38243009a05fc0ff5381828e4e0295ccced25714cc63679330a65b11fc99652d784aa4b5a73cce791015461e2fc91869e1713dc36784611e154d7e0d4935ea143428495254d5a9aa3f028ddc23123754ffe0d893fea9c311849744da1933626646d09232a3eb06c411891f4a3c335148f04fb99f723012974c80307c64ba2663ccc71001537e1f091ea9afb35f47e054dd95065232a67c8030f8e163ca6754db83724ff27fcca771c21488e5c492229bfb37f49e154d39c6e45b4a698d90a70b449c5a6913328624e126eec1b11bb9438e8718ff8a9b348a486254d786424c4270ec2311c3a47d2a43d119170e4c8c5cd933d17e6202c4048be11ea2521a901d12724053cbe79790e4a9ab)) (q (ReplayFast.packedGroup 6 0x3914aca87fd07223f5c65f914f2752365c6c5804f19623e0c99692d8ab93197c32e91890af613b4ae490910fa61f540de87fd244259b4405844b0f4a59ac3a785c3230e39fc376939f04a20adc6db8d471cf23a1c7f485930746462c9da92bd1b221d046b288190d7a3a12ae4c1bd0ffa4884b36865f0cba4624276880b08961e94036941d0e9e170c8c38e7f0dda32fc9cf8251056e36dc6a38e791d0e3fa42c9933707464ed440183472b923a4c74290bf21a23fb42fd966b25b159b632f9187229d59ae225857b0f4a13b48df4d759aea3e82a11c80d0d96508a6c7d00325fa200c6cd940b1b1d59a667c8cf50ffe4afc1c98f669c630e5c2638e30accf5734a2790acaccb45c48d28f2b285d598e1d186c10b360f8c20b56619f960c6276aced51015597e0799309900229049845095827a4252b2ecf9909da38fa6e4cf331b363722b2dcfcd0b1e39f2b2cd2471fd20b62b2bc19b036e37f2b2ad15124bd592eb25880caca7453ca115651a3b23922b27d2c10f8a3b9281ac1ab2069593640681b1101a3f2c770564ba29e1e94b065213a3b2484ab24cf9d2171591e0c69562a83b0634a0e5637ac6e43c2b22c5fb1e39590e3a79370ac8358dc406563fa64a3a9411887fcac7b0bac17c8816ac771924727558588c65612b1cc195222d58de132819b033a3f2ca775635837a069c7268806a4d719249355633836257629f1ce9327c54a3e4058251251d58c63608eb8a0e3422c8ca9070a2671ff4849906d1b864d8a92bd1a724ad577e5b78b89223e4c8c89395df22654dc69b88808a9db52bca76864d167d58be8988eff172d58b6402926d24494a760d3929cac570e8478f56299b6e032c7f756278ffe462482456258b1e3c9a927c199249d588e179826505b1588666487feac3f09a4168561da7e23c72b0dc3a30ebe39626d6c75d1b595866a9d87fc9b5b1b0c6d65025848a4092aa8c3312aa14d2e4068cbf2695585e405817f22814aa695487feac1705fcb05561599fa33eca7f56138df21bcc74256119c92393ab07c25904ca202c3ff9579100146b66c6839d235942fe362819f1d094e9689289f51c154376435957a9e7b3cf43ff5237a46e2022860d0c1101956062fe85bd0bfe560268cc4db1a31384670888009a9335243ff508da11a201aa5cc4fd297157c6af888049bf337e486e4ceb99d64e929eccda527b157566fc95d4aae755cc3ff554baa961ffaa8accf72a29543ea8788009bc717ec10f52cda59a378aaf1d5e3101145e63669178aa93552440254df8cb2537aa85d50b10195436a86880ca8cb519440354efa9de2032a1cd4391009438e87188069dcb203477290beac1b203482088ad206942de85b88029de33bc44064ee390063b8c85c555f8eaa557a848d09110094ab632e92aca8e31964a3850d1ab5243426e4cdc9171d553eaa787fea9eb0634a7a560b868e07d2b04c80b04ca3f92b03cd29258615442ae90b4ac0b14ec0884e1990122f8c70c521f900a49b490f55d1887e57426a9c801101211249d4914f1aa6428ab01c2d92c0309ec73c55ffa26a201a78dc8090d961e948bf4f9fa5823e7a9e2c80d278a40d440590d91e3557f66d28f1cabf7494416855f9a78a203282fc80b20c620f482f55f7a2a24e72afac649210937265c892871b9157ce27687a5208152e640087a51a22110c28b8f92a6174c2ca5c809b1ebd35863ff88010896139465a8f95241a47f26afcd5f1ac2188aaf8c14924da39eaaf7cecf20f1379e6f3880c9e2b010c78a55ed9012112c3d28d689bcf4d3c4588de6abd7453c40655e989da579e3d29042abcb20042768801089615ec9b75349a692362a6f1d1951bc5578e22587a520a1530640681b9298135ae6b18d6b0c715786401922909be45baaefcc0b17f64bd499e8eff17355626ac48800abbb201c0d4816920f1492e3a9924aabb7491c16955d99eca1e9481955d7a966406c3ff54ab940e1ffc4fa901b29554ece9d990baa1433a4c2eb81f6a28b20142769144a25b2dec8a3933d17ea202c5f192f517f620248968ec12141575686e948caba72004ae8c57b1e91573e5cc9130a0774654966903aa19313b48644f499e9220027dacfb510014dc622593709f6b13b42bd8fb4ab9b200c2c890acab973ec440555c99b9a36dc91855c7996a15ec94b8f5d100957168df8d531b21570e40087b12772453a93fca4b1b5e299c93f4fb79b6e118c7db509990161d7c84c4dfd9fda1ff2a9fcceb2a7d437670490ff141e52cc52690dd1bfa2002ae0c26904ce46d2adfc80b02fa099ca14559b837a0184119959aa76f302c7e293b6ab7b1ffc2408dd4ab77123c16855b9900616449054d2da32a010c8334d279a4e34b483355b785e6099416c54ada2da52b41cc8418ab6b469c8a4549396564daca4955b3834e4ff2708d0e11c2156c652c8d7c9f733ee460155af8d820f6434955ada1b2096482153d99b1645449ec55ab84a20bcc16c53bb962e437a9dbd0fd21f63ad2abfc7ff1d861204abf93b7277555fe3ff84811d8655faad4c2370ff945e62ea9178ab4f406c3ff55a5a36a08c40d38220a29b3e649ed914d1005568e0fc86c50c6d56862eb86c10c6d567e3e183d70a61567640087a52165566e1238224ab334c940368eaaab2f0e4c64f5579aaf22022acac74f1d79564e8c49548a183) (ReplayFast.packedGroup 6 0x553c52087ff05e652ac872948d163e202c17782e728820944b448ff51656382c8928a4f1c12553c93f94b526d22cdc5a69435166652bc5b78b891736338c8848e07222a3bb488d8f3f102e0bcc7f48c13068e3b642fd819b033a45445d1926d019249c49408c3b0c6e52dc3608b7a9db3202cb448c13140e3fa480d880b1746087c99e8247217e36e44c2926f21c23a5ca098ed921be30ec89c93791fbd580616c9671033606748a8926d019258049624ebda32227d4705912519c62014b4c8dc11e062904527910910160944b448b2b182604f409d834729822a140dc81a7037a30ec5b28ebd0466086c58b8ba305a247a475d8ff51c0e0b9c1778e09222a5104aa794ab1dda49fc87294b5291a4da458f8fad166652dca1a94af16f62dbc1d193830d82473c86a4ebd90160d1c8c8880529825a646e08f031002069c40387a7036e06ec4fa8e0b224a338c5208a4f221209443ff9689165604f409d8cb5090611fc80d8a851d7a06747524ebda43e362c93695f1140e0324962902f130a283c97d814b0746440ca5993b9295649fc6c68ebd21ca52d4a46910b26d62cdc8879603034e2d940dc8c3b10160944b448b2b18263fa417394411d1e0b247524e8f85a6063458b8ba31fea2c7ca5b8b7b0d823a3a8c8c4810ffd455674f86910ba645546c65699ad32200299dcfe926755a66035806d100a5a648c88593264a13b48dc87fea323164c405834704a22034b4a81b9033605f49809033050e09fc8c8905f1b9a3fa46db933aad3301b4402932500d6202c12895bf2d2a200427687ff0af65a5e40285931e4d5a5640691611c55485690a8804a19f203419f8253219d42b62cd83e321595a4e5328a7aa5ff16342cf8818a74f115c9d354bb96563fd4a5d4ed7901a06ac76b4faf9f5e4bfab48c06d0ff95a3e8c4939ea90f2c5c9b48be116563fd459b9115290d427e86c8fe9053a427a76ad16d1da95a367b08df09dcf3b9c4064ee5901a49044328ee4ad174b041a190409a3738ac406563b873258ea67cccf90732346c31c568985e2065416856879b2247f41ed8530a4eb200c2c883e324e95a1640683411dc95a0e40084ed1f2553cea79880cad0316fc6c8567f889612a2708ca411c21521e5a69486acfb502c6d054d7a9ae2032b3dc6130c224122b3cc3211c854b7605c92dca39719948e55677864206ac1a18318aceb200c27d92e8aaaf01b43fe5347a68e200272dce5b2aad59ce3a790389a8b1ffc2bd921c9a1b20042bd95889ef33de46864d419a823512b38cdc105a159be39890a29a8b35147c94dff9bfe202aa74c63f1c9e53a268dcd290832346c6c8566b9b6e3a1a82dd1f120b559b62259626ab2b5084a0954ed966652bca768b409b1f523453b9421a842363aac9d593100942ce12882d8a76f2fec89493b6a2fb225c8265285868e37c29b1c80b05ce0abc82f4ebd8bf63a9299bc6c5044939767c092b11ef936f63608dbc9e1f34cc79186ab1b213f9e40582f104ca3f9a721c33f1c853b9e19f8ee69a5742e46958fee9d2b0e8c7c04cc781ba4f42acec5fb05a545660d89158a78701b43fe4fd5818e39e2ae4c7fd0e9e572436587a50896170c3768fd52b521974119823127863df475b839107264ea48b68d392b393f56ae486cb037a112c3d28fd50e9e170c37687290e56331c65a857b0b06160440287fd00da48849fe8ea5044a17ec0ce819b0d8a39148b68e95037a4884402806d0cba197c35a8fa11db63c3c06e921f229a39f47e68e5c9d2b3adc922839109263a5465f93311e1e487c4014cc7998e0e4490e4cc79faa57243a786cb0f4a112c2e186ed2786197465f93a9198d3c3e3ae83a31e26167c37f8e96a787170c3a783cd0cd645b41c98eb69fab19740de865f031a08847ea880509da15ec8c493250b2640a27c1d01922e53f5688287fcab9357244028fd5220a1ff27eacfd5130a440c87f912519c65724542865716f62e8c32e81bd162e1d3c2e187fd24423e0c5958f990f1a13949d48ff51876200c52c839113ea489475b954f295629449e191091b5e304c9f3948d1c0e4da458f91151e1d3e0e2e1874f2b922014405865d037a197c225806d1f06066c0be826726023a94ad48eb7072232fc8a79567050647c499b939f100636dc1a38dcc9f0757244028f8324a21d3c32e865f08961e941d18ebd100a01b43d283cd24ba3c0c95588029d7b3af432f865d23e206f4402806d0b861d3c7818cb526ca49749b192851cca4afc335839125b232fc8a7939f0bf6559c37684ad1fda3c246b290be9d7b200c9d68d8d234e0e4475e91ed0cd645f27c1c1bd2b92201403685c30e9e3f54405865d0cbe112c3d28c8b1f060e7c1c885f91d6e47b472290d10cd6190c8f8947d241e4aac401834724da014485992cf278e415a7c1c1bd2b92201403685c30e9e202c32e865f08961e9465f914f2ace1bb412882b71f061ae4335822124ba56527c1c5c30e9e1e94225865f229e1bb44058cbf2ace0adc12881bd0cba3e0c7f691f1266e0e8c73088031b6e0d1c73c8dcd1fd23a4c85f4f838f4a202cae4880500da32fc32f914f2ace094499685c30e9e112c37682b70cba17ec79c83cd24ba56568f893371cc2200c6db8f03059a39e27ead5c9100a202c32b865d037a197c1238fd500ee087c11285fb033a066cad4874f0b86))) (q (q (ReplayFast.packedGroup 6 0x3f349b48eaf276a372c0a4927914b226146b6910325fa52ac9d0524b90020b64925933f258e47b4aa88245202e39247e6814b1a795b4e0de8cbf0cbe469cb64807d2a76583c68387ff0722364c3c087890f1a197406e96d3027604f440095c910125b140cd8fcb1c4258f416c933f258e47e4aa89024ad8b0374a9d91051fda3a6c8b491c91d4a09149638fe9217e56a47108e930c3e03f407d96c4ada703748828d071a1201f41c891a71b265b4cb2b819b07fe1b1478e8e9b22d24724781902d2362202c93488011f9a357ca6356d39f9637dc86356c9a02a1ffab63d6c70ff941be3c687870ce2197c32e81bd100241bcb3c880b2da25b22837d64310115b2640296c920dd5b46455878d0ce64a8c400866d0ce206f43fe92110bf6507498192451f3a200a70ccbe322364c8c98d8e18ad9f06e499453bda77a1ffab66d1ab19a13bce24087fea8ef51dc97d8ef32d06200428290c4ab631d7c9da8dd71b214e3e9c795b0a15720043ff857b088a43146a790aa9c7b063471e56cb8ffa5b1cb6056c98ffa5b04b63c1b924415b167679348ad8706e49ce91ab2d3d5b0699287fd2d7e4e3422f83fd07fe392c3ff935b10015afe2fb92ad297a201c3628fd6ad7b56a411256bb9c924912b5cd63d258e0b62b5bc2471fad5ad635c94db0ff956163af858f2b0954263af9508ab6708c4ad956b3a55a36327aac8071eaa2022ae8d5d110015ac606e80e726fd51463d89450ad5f461c3ff56ad901a195c3e28ef0ad57090c7eb56a9aaae4c9475550838ffe4afc240857b1baa36441c98e651ece4bec9239082a5ab2dec952567d90121ec46e25685ad0a20327b4c33f1ed1390e0dc8e42a897512c406564990063ae42c79648a4a7465402193e1100135f6a098d7d24a659f273bcd231ced452636691491aba4b52856d0ad1005556eaad9088a61b20041e6930cad4f200c26f859122e15a9640681b921795a8e960833f208542ce17990b2a0b7363421f905aad43203427295c91c99325664a8c8d192220347ad9694a1cf099418c5437a95e50dc98a90e69e4b03947924e639006166c22e8e629bcf20343328de6ad3f066c8a891b500864332b4ed5a91a021ff2b4dc7c12bd13a3e2fd81952301580e3ff92fb28ee42aa86acf6506423bc28bed17d209d473e2df909b0d5a082440351819c92393c3af839b23014e0e5f08be728753eb6b488d1ca58b3a4c2ea9428a5f3324c64892f8a6bf066c9af4fdf9dba40546c653798bf6065465e532fa76a223c99750df8ffe33b4674874f0722589aa5bc45d1cc14f1e67f93c69db32e3c3548b909ce7203432b9350ad0b0994b4253b7a5ea4edaa9ec7c52a79550612381b7043d4676503901b2a9d487e93f94b4a0d3290493f522f8af61ffa76aced5101556be34d95ae9bdf0e940d08e849c7f458471f505785ce0bbc40b4fd985e64d340be82ac9d7b0e3c3104e27992a323c406826d1c4d509ea138808a47f2024abe923f2731432636590c8a22708c4ac54f158356362c7e58f14a21f443c8899315166d3afe520927ea6ff1d7c9bf4e698d8a06e498450f99c1243e2a78c3e30d8210827bac48b1ee944d66468c9529b9513e7cf8fc6abff066c0ce94dcac2317ecb085491a6d2445459b8eed29214c1e4018a5901e629045419306acbf2014542965f29194c268a88feca9bb3f2ca6e91612611553e50794b29b534e34a928d8cabaf52d49f3965f1505458e7f49670a5bb095c96e5071900e3c8c35c90709e23010c83a4d439a86354478852f19fd20bcc24084b8a7334e644044dc590121b346e24ce589021ffaa99c2352a65369eab2905f1b9a36dc99d51ff87461b0c3b28e84ac035a64405834704a258049fe8225048a47fc6d38ce528824bc44c29103074606740cd91632bae1ffc2c98da9032a0e8c36285fb2322202c1a382512a9e3fa43b2906120be36dc06481e927c647ec8a886451d861f4caaf88012bfe5522aa7d54f0c6d575e87f912519c6281c50795d714a244243628195031a3fd45958b17033a066c2fd919110160d1c1288805150a49b470394ab24e244545268c3b1fee52d49b4944f032a06347fa8b2b17462c5c40583471fd2418482f8c13019207a40f5915116f644d487294f0a89f18dc749905f059a49bca278e689b4f202c12291ff032a0e8c362818d033a066c8b185fb23225a641a38251102e4b1c6d3936305ce3a4c0bb81e927c6418431b864b0c8a19243218db70196032406187651d7e45444008ebd1bb647ec7e6858d100a3f64936935d226a1ffc9719057206246549e3811b196a04747bd8def25f6112c9179068ac035a647524ebd89961ffa8c8d699101646444028dc11e0604ec09e8ebd2c02487c17382ef2a76205cb0096991d4a202c8c888051b821ffc75e9601243e0bcc7f482512d3217ec0cd819d044a49b4362902f074646747e6954fa4de3a5a90fc9f51c16449467188052d323c0c5208a4f2212202c12896891656304c09e813b150a0d1c7608bf51fa60b64b388b17033606747fa8e07174654ec9fe8225243e49b488a8985048a40bc88192c723fe4374aa794ab2286418461d927f21ca07540f58101296a5234a4995411ce5580675e9191100a5a646e08f03027a04ec542880b04a208cc118822d010a021c58b880716ca25d44cc935d2c02202c1d189f51c12) (ReplayFast.packedGroup 6 0x52826c3c3912cd93fbe36590d929de1c3c388870b1f323fbc4028d870d96203407b80f9101a06e485f93090ff942fe1d190be9fdf3e64365880d0e221c2c07988030b363fba6c3c8030b1e3fba6c0ca612a8937d66fa880a9dbf055c76f4d83a5820d04af455b5ab6a36326c2c7d51b0a360c6c08d871db64322881d103296650cc9d194faa0ab337c5079433233a27dca7d521f9be6487a756ce0d1c2244247108eac9c67383470891091b5e3ab2a1acb4f2869538e5a794e2a8632d3ca18510f969a538a9b5d36b221d5aee9b58b38a6d34da488753e794f24f9aa46ca7929194e969d28a4ea0b74e945284ce3a74a338a892d125149d38468928a509c1b449467152a9a552383287ad2a91499382670490f4a1ff382487f5103a20643d27ecd2471fd20b6a830c74f20c156162409584ad3f069cb4f4c9399263f626fccdf91c21581e9589606ab0356043ff4e3f9c7e2032a33d46720b533e667b8cf89e1f3c3c403525799e6495aa15d42b100946b69c691acaa7f13f4a9f55d18a025742a28d451100d3da67b4880aa96f11fca5b4fc3832a3f0a711c80300a6388a715ce2b10194cee179933aabe757cc4065679835659e2b1ac1b92c69590eb218808ac334c94b0c55e9abd22032a8accf52a2937be7f48deea5f306ec97c50bf9fd242fa8bcc5f722f1537e27194dea78f33dc9e34f799a523de2a99c61b0c324122830c44b22da170c3d886ec9c5f120495f967eacdb1ffc2bd966ca43f442490f4eada96a4f9290fd21f27c9337e88190fe9beb032c6fa4e219006295c801969299d7137c6778487087e33aa683d12519c62944884517da2fa1ffaac7ccc90ffd5a2eb4583472b1d369e7498da69bef122c2c9961aad8f530cb3256c9ad925b1c03687fcad8f5b1cb648df71b2e1ffc3c481bd1a0e089410f956704b206740cd91511f96388423f8cdf059a200473094b71dba1ff46db8ead100638bc40590612382052ca994cdf998639ec78b8cdf2d76052c40194b710015aeeb5d822d0ff95aee12c92c7102e0b64173880b1dba2002b5cce212d71341e6fb87ff08fe091411f86c52d8e5b246fb8d970ffe1e043c4878d0f0e06f46838c8b01fa2004ae4843f1cc21ff44048db71d5a117c12c8fe310165aec18f8dab1c663e2c82a8cb50bf63c5c16690c321763ddc9f14d078f121ffc6fb8d07037a1e243ff8df72d925b1c6cb91510442091411f8ead1a762004ae487fd1012583c11a845f201a4152683ce611001415640583191c4252dc40191c1238e478682b82daad8f5b240de87fd283a1ffc6fb81bd0f1a1e24b6396c90cbe19748c487fd1002398475688ab0af610fcb4195c910125744335806d23c2583c9de85fb1bc654ec1108ed1048a08d4a5b845f100636dc40585930746132c2568e851d264a046d3813b0282044c9859054ad7703f4866845d10055b263ff87870cbe1974b6451e18cbe19743ff91890f121e3440095d11cc215ec1e6866f23c25aeab64d593100137de65f87ff0cbe19748d383911bee1ff465f865f2d8e469cb648d071a1201f43ff83911fea364c59589f51c16449467187810f121e343c38ba30cae2dec455865d037a4414b07953b162e5b4c8ce8a512212492c07194c9220a03cc07e880110064c248a892ab0d8a3a942cd95a923a23e8aa64d4c9100229048378cb5024a57246d5927f16ca514c542880917c64434a5a8e21222a4da47768b37169a50d45c3911f2646595c4048125150a1ffc4008dab196a290480d89f51c1646745038b171fea304c59586c5048e09144c291f72186440c4ba94ab21ca523458f8b33295e5334896965b1002039c3ff8dd50746166c970565bad623ae47499362a25b29647068d7d277644b48c08e4f079a596aa66cc132999595e112821f2cae4c24043951d27f5532692580e30ffe5b4c32b9105037a32fc32f96c7234e5b2403e953b2c1e341c68483911fea364c3c087890f1a1e1c5d188ab0cba200483795c91b562d94a648b2b162e27d4705912519c61ffc8ce8a512212290493f910d222a3bb45f1880918262dec3628247048a26149c69103150a40c4a5594b51f9a43949b492cf291a2cdc7c28b1f169a3fa43af8b33286a202ca578b87067e439c8a3911f063e448c89693bb2936470486e960104320b6aa64c225043e5af4b2b930929924feca8e919525465b44b57936c9bef20148c48df6a1c343849c7565b9eee4a8ab68c80110064aac7ce91fd257e101c84253fb9fea2cac58b89f51c16449467187ff233a29448848a4124fe443488a8eed17c6038c5038c1316f626149c690c3220625d454294ab296a43949b4948d166e2c7c5a68b33286a52bc5c39147223e448ca668a411002406c9fd940f1d26465404092a313323ddc870941f271e1d7cb6854cd9006526cb5896d1a77644b2925d6d3037a32fc32f96c7234e5b2403e960f1a0e34243ff83910f1a22ac32e924b037a01f4a9d960f220a5b1c3ff878d115632d409d813d1002514cb6880f301fa03ec401930922a24aac3628ebb2999492e92580f301fa03ec401930922a24aacb2d86c51d763e12925cdf71e2d5b4658b89f51c16449467187ff233a29448848a4124fe443440095c917c62024525807d18265b1c3c087890f1a2e8c32b8b7b115606f4b688e2116ca492c7f4905710165b045428e7b296a)) (q (ReplayFast.packedGroup 6 0x3c0c79084811bae38c410f8dd91b2620043d38ce51b6a515a93dc19504b6097499a82430ffa021c09c919b043d3bce7d58243032a3bcc12e93351ddd3bce7d590010486065416980e3266a3bba800d00100da1ff2800c243032a3bbc4039621032a090c7778807043e466c0dd81bd044656a480087ff248e21aca6096171e423bcc7cc80ef24da20046c987a70ffa51a493d87ff100e585ca608edd07964ab46c6527b9c3e330c7818cb50112516c93d9669034259c2661c5930902404a779c243032a087c8cd96171e4206ec0de82232b523bbc80087ff10d653044008ce51de61ffc4fa8e0b233a406c503897521f252943fe8a411e5e06541218eef100e2004706905b22120b8c58b8ff7221a4fb45b2821f2336088c5d182e105be0f341e58cc3100206541218eef100e0f34a6087a7043e466cb0b8f21037606f411195a92002445c3ff82e3248e21ac2c984812abe55acade8e3120261f542de946b20be3c3c7918d6f1d121a947668dc31d8636dc25c93bd074a4bec840927a99872a147818e7b198652d4a4680850292052ca208f9126d22c7c4cc89851dda5aec87094e71c0a538c5b7911b17122e6c99e8db9291206541218eef16ca2dbc5c48b9b22362e8c99e8db90ffe585ca608807222e30ec1c983911c9641845f192f51be9522690e8be325ea5222779cef3100e20043d38cf528d234c4a2d84ed1ef6364c1ce84831cf64bec6c58fcd284a4202779c1950ffa4fb44ba8243043e466c91a96171e423bbc40381bd222e30ec11195a9174627d43ff82e3162e0b8416f886b298220043d38e1f20263bccb388f031826417c17b8cb517e62d947058e0d233a281c82d9109203643e4a528ff7221a29047978f3f2a8a4da477694c1037a510c5f1880710021e9c70f8f210486404c2418ef328b642d480e8db4a16b2a147818e7b198633dc1cb90b5291a47dc0a48f911eb253fc74b851f02322c7c19c89851b6e296482c96bb1f7e4c7c92d4ce5996a15ec78b52359f9a164c73d5489832a445c61d8df59826417c5f99202a98320341a194c0996356a46588edd100e1e9c753505f832a3b4c8cd8243032a087ab0bc80b02fe0bc4128961720be37d40ca824305b63b4c13c919b29124cd410f4df5832a202c1a38df5101a09440bf905f2d4a09dc90d4df58ffe202c1a38df504a248d46db88050b2605fc0ca82f119ca090c6ed84c3194232d464e87fd264a3a0440383ff07fa417c6578f5f294618d4315862f0746366cb0b8de11afe0b6c96d8fd904464fb46ec82e123da1ae4042802b092e492492285b7204e3ac491887732a42014c76f80969943090c0ca8805193a1ff49928e81100e0ffc1fe880b02fe0bc4128905f195e3d7c65083471bea339491a8db7294618ac2c98ffd0c5e1d946ed8d9b2c2e1ffc26184c51bc235fc96d8fd9044637648f686b92abe00ac7e084972492491480881a30b6e328c8138eb1246241cc3b9919528bd32763ff88050b263394755857b100132866508c9c9f8300ac3ff81a3093612640d291eca74703cc9814caf8486202c0ca83471bea0e8c12892351b6e0bc465793a3100a33948fd8fc1100e01346ce817f20be0b6c13b87ff2d4a4afc26384c30ffa16f47a796992a8e407479187a710014e8e0ca880b02fe094482f82f126ba0b6cb44827929124942657c243009a202c128817f068e32bc0ff93a310160654128804d048605fc1a38caf03fe1ffc0dc880d1f82201cb05865b232a37d41d18d9d246a36dc4028ce523f61ff495f96990d2e20043d3945ea747466cb445433a6ba49429eac48b27a952ce8a88f1c9d7b392475e8fa49c133824a599433274643e2864c6c504455236520948d1001581e2c983a32c0d347e749863ea91b4faca46900314b25282692cf650f4a3daab58c4df1ed95186ab991bf1b2245b4a30523f93ea440a658c2310ff9473e4fa92a89f63054c0298061012d3fbe2e18be2aa73200c4008a41200654e282fc80b05e2417a92ac74f24a932f640387b1211559b68b491e9248e59b440255318d3253f4a9853758d964dd465e9641100932f69ba819d0d9643640cd8cbd2d2a200c40694ef1f3220040dc81950bf63fbc6d8870f0e221c2c38388af2a2a59247d886c523fa3e748e78cb09b0f1ffc3a78d86997b4dd40ca85fb19794dd69ba917b247e2014b588800a6eb1b2c406937510060d0491f88051fde43646928d1f03721ffc976d0bd10023d9422592eca6eb3fbc9ba83dd22f54dd691f880510025ac63ff844b0af6437a91fcfef0e0e43648f4923f10060f748bd96b105e259c49ba56b19fde48fc40183dd22f6364cb5890d90d962034168829f247e200c7f78db10e1e432407d80fd1be20f84360962b22f537c685f8df0a1931b2c86c94eea47f1b2c40690d901e638aaac3d5870ffd500680892bea2cb38446d74fef9fde1b2c86c91652802201c7f786cb101a1c44385870721b220043d895cd247e1b2c388870b1002573486c90c8a47f59c416d82d12946037c9f890331c7e0a2c91f5165900a20340dc964124820b44b588802a47f48fc7679164a8031b2c40687110e1606c440095cd1c8246ac3ff90d90d961c2c3888801101a06c4ae6844b280257647f787072ce20b44aa694a301be38fc9cc8ecf28f543260ce819b101a458468d563780ee58dc4064edba1f2) (q (ReplayFast.packedGroup 6 0x4efc78b4e439e32202c19f81b904ca36647218f992d9e200cadd819d2cc22004661877d1eda1ffa661ccc3048e5b3c40181b91e32202c19f8d9904ca56ec0ce9661100a163c72188011f3217dca5887ff228a34f43c287872106429a69ec803100a163c40091450eea34f2a58c80110063e6440582651d26174c2e494b103e645446d88cb7216e42ec6e691fd1b363332661d6cf100606e478c880b067e366413295bb033a5984402858f1c8620047cc92db0bee330c40396c90b6e32e46538f191016390cadd88012d9e200c0dc833f1b3209940ce96611f321df47b687fe994f478c8e88e49194e172498786c10d8a200c74985c903e632b46c88db11b36385cae6530f9b224c3cb2c8e450ffd329e85387851eda1ffa65ccf191016390cadd88011986201cb6492db0ffa5b3c40181b9067e3664132819d2cc220142c78f991d9a17dc6788dc1059a32e4a1c9151236a329c6528f850efe495c74991a320c64ecc362821905665afa7c2c8070f4e16dc401858f0bee478c8e88e491f0a5a7492287fe9f0b200c2c791d123c6201c2db83a30bee202c7c293e31d721d6c3b290bb0ba617246db81f71b2247ec85c8f4b09a214e47d08f2299870e8cb67880303723c64405833f1b320994add819d2cc220142c78e4310023e642fb8cc31b820b3465c91510ffa329c6528ca904623f5c99b964905660ad4b5f8f8d23a239249f18eb90ba6172494a81f6ac9306e478c880b067e366413295bb033a59844028e4310025b3c7cc85f719e2418c73c8e9303aa36dc76296492d921dfc92b4cc3ad9e06e478c880b067e366413295bb033a59847218f9925b6200c402858f100217dc3ff905f228a456c3ba87850efa1e1c99287fd1a7a3cac7eb9083249a429cb2c85c919855afe402833f0f8a5afc65a8ef527c632aa77ac57d0aee3bd2661ce451b2156eeb6788031e32202c7218f991d9a17dc1328d992b76330c07d88011d76540ca2a95baaa070e8c2cd9503261e3e748d487710ffe3a5c96784571c9156ee0dc95bb048e3fb43fe55bb90025b3c40188050b1e56ec992915b0ffd56eeb678f191016390c7cc92db1da20e8c40188050b1e17dc13287ff20be12042bd96bf1d4a3e3479595a921064912b67cf191016390c0dc82651b325b3cb66916101f203dc40288011d9a17dc6cc95bb1fd21ffc2409549100a1dd480f83a30b261ff473496071f0956ee4028801037217dc78c880b04ca3664add8f0905b61ffc82f8c9b248e15ecaa48775043e407c36296692c0e0e8c6c88e4919a14bceb038e4899a3172431f4ecd83723c6440582651b320bcc7668f1910160bcc13292db0ffe0cfc0dc85f719e2334418583210636200440387fd09ca5b242db92f31d26495c3c28e8901ba4f0cad582df04ee3a1c0759025271240bc8fb858f2c324682979c80b25e63d0c07482772b55334640581b91b32334440582650ffe36640dc833f2bfa2014240858f1c863e642fb88012d6215ec82f87750f0a1df43c390072d52392484190a7248a3a4c2e496bd25e6364492680e92cb23912766c8031fca3b34401880104ca4b143ff8cf106160c8413b88070ffa588cb649257244a03742c9878522893b3672196cd1d99420e76785b90b62420aafec26523d20674b304e8990160bcc13287ff0642201c4008f65100a3a24afe87ff03724aac72492451ab24c9486883a30c7d57f64018fe504ee55246e0962299a30994b668cd101f257f2a73d1512bf93b3607c95fc9d131ffc40084450af65a0c6a784812779417e82f87fea9071204a4154598ffe03cc92894591002417e2bd95bc9963491cad552dba5b606e4a0e87fca5b71ffc96d87fd100a32c483e5117a64a0882658c58f00da4c948ad8800998703f492852db831a200c6cc87fd04664b6c18680f72b154b6e3fe82331e32063440192db06125a6411052db9e32390c4054f5581e64ca48e092609abb32348b090d69c0b2c8470256bf8efa1e0c84851799f9a164473d4f199e3220142c996cb1002456c3ff4f199b323c648bc80fb01fa4cd48a88ed12d7d45e62ea91792d9235740de88071e261b148ea87fca2f306e495691791ea93c6619f8f18ad7f0e8c3af85d51d093c663af85d519da3c64b5f880925b61b140dc87fd1fda46ac98192ad100d4b6e3af83a30baa3a128adc80509da46e2b5fc5d50ebe0e8c6768f190db216e495691791d0a201c0e387870eee1e34362968b10021ff47f696bf00d646ac033915b2c861ffaa2bc3212cc136d666487fea29716e48a54ef3a36a41f27bcc3a31ef243b280cc06724bd415650390549e8f2e6c5c39435a9ee50d498ad315166549ee6db80cb257e12fa800c7ff200249ec7a393c32336090c0ca821ea4f7585c12d825d266a065493d935d20323bcc40392511b6a3324a2b8f2129824b6c86c88012b52364c40387a71dba330c9ac83cd1961330e661946b1c3e0f2c92b8d8ca8af096c12e933524f64d7492890191b6a3c0c0ca90010ffa022483581a105a936d612d825d266a0654752527b832a096c12e93351d4a4654a608ef3100e065412d825d266a4b6c80096172b5249ec7cc884501e2200492887a71c3e51a46da80870ff936d673e8cc919863fa416a527ba4f6051c7e695a9232a53047798807032a096c12e933525b6090cb0b87fd010e36d48cd821e9b6b) (ReplayFast.packedGroup 6 0x2a0c52b8e0d220e381c7fa9115230e5a9c2bd91232c4944d658f91352bfe468cad281e722bd407e3a7917b1c8a4182891d32517462034405957904b22c5c5f98c3d29ae58fc7eb95ff1fba2c7c652931917c6448a8d4cb1f2975540e40691ab28354a2e6018c0525160afc6d04cab80c25ada780c80d03563c02891cff529762dec84b910f228e2e1c99e911d22453bd60ea9348a52b20243a78487091247cab24c2e3216532a6724941e9e97202c9918d711fea52ba8a3cb7b228d42e614582732179451e8a39315170d53f65bd911d22322e1c77f8b652d754c56887931529c53b667b98ed929f9363eabc8806a92329645958ff5162e383489291091c0e44545bd927f14965244a5a8a61171e2e44a4986ad1b1d3cbe7008f2ea9db29645958b7b2b2e528458f94ed1666538c5c39146aa4729b453793c70a9e548aacad59527755036724940d1b2135c65f98b7b16de451c5c1933d25ea3cec9019131180630145cb873d058e4b9aa7ed4fd26cd4d4e1239352aae315ec67b8cff2ae145be595951722dd568e0dc81bd2ad5428685095a2a53709d494d4fd59016095c7ea55e1abc235c420f5035836a40d29f4c65f26c149ce5908b3324e54ade99e92f5256e4a949f453c794de4f1c53656bf83b6468a9d9c80704624b346f495eea3473f5c03393089f0b201c11887ff259a21046a6825105b657947c98d4f1d1d327e3a7880b24aa39fc15b82512ac9342e4058dc10ffe15ec685839f29630d1c3ff844b0af637043d284ed2b7e36946ca914f1c2e57947c9874f277a09446a795651b220adca58569b901a1b2cb4d568f8d961d3c7da95e51a4645b4b4752e5901656ac128827d2ac957be96695ef2c85592e40686652c953b56944928ea2df3fd4a7b51999a9a56aab3ec7a509da4d842e1914f2c865a8c12895ab04fa3a1c7a18db71d263c3492b8d8c9fa73f4cae0907cad5b453cb565507aa8a3fe4a494de7901a13b46f3964aaca7201cb50880b05e6170c40695c9089615ec3d284ed278a45acb29819b033a0b646ca83cb1b1632f4a8380c71ade3a1c13e9672abe720343e195f2994b1ec42bd844b1a1a46fc6524ccdab1e45d46668806abaf200c8018a57294a29847fc8a4129414e0e7cc81b9048e5ad46f193cd0c4d4b5661e880725aa44c46fd8f3b1dae4e0a75fce111d7e575a97bceed2d76446c99192f6a42749d490951578ffe112c2bd818d074a455ca0282330f62137c7858399073e1644752932500ce45d47ad95db2cfa46646c683cb0a2950fea1f91fd0b22137cb53916f1daa0f749724d7d92ea43e43fe94a11af9427e84f91689a17343c6858c9e994b45ec83055cda0fa4eea70bc57b0e9e112c6b4567f8af61d3cb3f4cad9eca4e647e391bf2d014c3e19983189b4715dc2c385331b45329e724909a9973570c73f4ccda64a47d26e6c3cb1b9a1a5ca834dcd879619648334d69a14635a4ae2559199ee33fcac84cb7831a562a6d8cdb11fc23e6426f84ed27e23904401532984a64ca26d8d1751fc1420e40687c127a534f659993e69a6b34d428a4cc3901a1b2c661568f8dda16fc2dc8d412d1d52c62df86ec99873a7cb4d542d831a50b2777c2431ddd4e1640187c32cc93bbe0ca8eee9a3b08c48da81951a393cbe797948ca51b2fcc4058f59251a4e12addd43716dd469640187c7234955569148ee2a89313b4406559794b2565aa48d1651c6652d4a48509fa13e0b526a0cd41237e364272bc2031cae5124aaa56cfa322400caa25191a94a4642a79c80d04ca53ca994c1b106424ca29f3d4af29c54c1640386572609464652c8a6123224f9a7c5d5a729195aee58f96baab2f5294acb51d1a94a3cba826cd0f1a16413265dd1911ff150d619f825321795aeeb5d9434a5c72dec98d502390121d3caf28f1a9e2f203465f956aacef46acb3b54599482292aa16c1a7285949ee32f956aa3232904a5055df900e2d9caef4f47963e4cf4b5d8f469fc309947f04eb3901a0cfc13290bc9bd7112485155f3901a1b2caf9549fa93e304c6f550a78bee452a699c1b9045143b62c990ecac033dc4b64879aa76f131c7fd559794c252329bbc7ff0e9e4ddc95f95971b21448e89193b6a4a73ffc5bd8b82a60b4c144035653aca620329e1c80b05e64a3aa19ce21148649fa6ccc32120654ba697496751f3250628bec7ff257e36441c9917cace759cc40452db8af6461ca65d3471b193c9eaab93251e4d390e78c81b91c863d941858321063e200440387fd2d9216dca6583a30ffe4b6c40385b71b323f342c9859b205e2014401943324a24f0c8e092532b5254ecb0052dba5b654841e68d332116434469c9699270e200a96dc7ff0ffa200496d806d264a456a96dc7ff07464b6c7218321100e16dcb6487fd10020c2c7b28ecd1e32202c19f81b90bee09946cc90a70ffe16dc2fb8d991d26172475992bf1016464493d945909713ace40184e51d661ffc82f880525be498c6e08f169d6739246c892451c8a56a48688eb30442408cb2c819d25c632ec6c550a7a14e47fc3bf878b0f0a36ac8a293bf1c923ddc22291d1218a3e2ca198ce4a77f49148688eb8a8b33fa485d5023901639246c8929f1b36408aa65d2db1c860c8440385b72d921ff4400830b1eca17dc6cc96b5299634cc8ca92f900c21ffc9228e4920be2014928945926aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5aacb248ecd2a0253e458b8c3b26d62e1c58f8eed223a2e6ca5d9323256d53e658b8b2b1fea53e27a0c7ff0af6347c179880322461ff42c88f4120fa3f4c07095989e83448c40193e90ffe1e9c68f84ed2a16461c7a0844b2b921d3c8a7967d24aa39fcb5180e1056e09447438f431b6e3a4c92b939e9e833d043ff8cc9230e448c401950b1f064fa43d38d1f09da1e1413296c92a72112c3a7967d24aa39fc07082b71d9a59ac9cf5539a246200c7c187ff0f0a33248c393e910123b34a334f419876448c40187ff2a162fd46648b171746304c68f82f32006295c3fe8a8310122f8c1288ec1255e27d47058e0d220e381c7a08cab130a440c70895389e8315ec5d18c1315062d947fa8b2b162e200c8018a5713ea382c70691071c0e44547768b7b1c12384471094b5280653dc70c95bd25cd3e0e40196b10ffd347e401912309da1ff440587c30b225a9c3ff857b19d6347c83e947f031a4c9403580672b3235648ba8f8309121f543e98f4110121e94b1a8fed0d8a52b41d191bd208e427c6ab8da89a3f448c40187ff101633acb5385910ffa542c4038d1f195636b48c395e12246200c40587ff2a16201c77f8b7b16ce15ec3fe81a724422cacb5384ed0b224b4c7ac8a83162e400c52b8cab130a337c70691071c0e445477691190462347c61d8ba318261f0c94489f52206384471094b5280653dc5c38b9b267a36e49468be30d9612043af8dff26ed578640487a50d96112c3a795f321463c6c8f987d30e520e641fe83dd2bc1347e891880310161ffc2bd84ed2d965892a85cceb27d2461cb5951238ffe448ca8588071dae2024225880d03563acc7b28d1f2a1a0cfc3fe96c3236a324e40480cb191e56fc64993752cdd542e3ff8d1f101a448c0dc950d2a1636c440691231a3e06e4a85950d1d66032c19f950329ce323c649827f260136c6abc95bf29cd347e68f8803224620343fe859120fa4c946d84d1f901a06e458b880309be400c52b880d22461ffc2bd87fd15062dec7598f65148237cc8838e071a3e201c5b38eff1dae20245f0844b1f8e46fc7ac8ba327ba32ac5958985222a337c77691252232388499194b5280653dc5c38b9b267a304c96a94bb163e540452589f52205347e5418b171006400c52b880d224629046f991071c0e3acc7b28ee709be1ffc2bd8c3d0ffa33248048d1f0ffe33245958a83162e200c8018a57101a448c19f8265148237cc8838e072ae23acc7b2857b09be40247ac91151c920bcc61e87fd16f63b0476b8b651dda16445d194a7130a337c8928e21296a500ca7b8b87223a304c4fa91031496540458f94bb228e2dbc99e8b83292a2f8c85c82811e020e8c16d82d90bf6036cb4e94e8a92b440c5258cdf224a2c5c52b8df3220e381c4019323292a2fd497a943b17ce44c45cb8b8f172249e435683992b09347e4048be12af2112c3a785c317ea43fc8928c131746347c03093829a3f2614240920d13ea34148819538a94f3324724833f2d6a091c0308fed1bc6066c79c924919620e646d29175294e104468f4f01a1721d3c16d85fb1e71448e3ff880d0ffa448c780880922ae0d0ca7a8807035608e40c68c95196e3fb41379167236e4bb40ea91952bb953d63ff8f012af2202a8abcf011012448c40587ff0af620343fe880309be16447859157100e06ac9ee907d29ea0634992806b00ce3fb48ba90291eb61b141d1848921d236a436685d519f250fa8abc7ff10163c044048f0b0b22137c22591230af620343fe87b120fa06e4a9b818d264a01ac0338fed22ea40a47ad91570d8a576c2448dc51b513c06891880d04b245ca891c80b0ffe20343fe91231e022024abc844b0e9e201c0d58c950462468cb61806b00ce08747ad91b72bb24e6481d8ecf1dea41e2780c80d22460d0c58b8bf30ffe30f43fe8a8316f609647808a41100e2d946f98cc916563fd45d181b92836540cb528e531fda0c7c1238245047e261466f91252212381c88a8c1322d20b7c85c827705124b1c4fa8f3f17c6300c8818ebf2926292c9838d032ae2040c07f905d25cd448e58b8c3d0ffa2a0c5bd880314ae400c4fa8e0b1c1a441c7039123100e2d9c77f8f3b1826521c89188071dfe2dec5b38a83162e200c8018a5713ea382c70691071c0e3cec7fa8b2b222a3bb488c87fd101a06ac60982591e02535c5d18cab130a440c75f940329ee2e1c5cd933d1b724b5489a94baa90f2e8c6559487130a52d48818e111c413cee40693dd0ff9448e4fa8e0915062c5c401900314ae27d47058e0d220e381c3ff8cc91fea2cac88a912316ca3bb43fe880b101a55e412c81b91826394c5d19187187a2dec7088e21296a500ca7b8b87223a3cec2fd85f722d23fb416f82e10d8a091c1229197130a326c5f193231ae252ec58f950112ea43d279dca8313ea382c7088e21296a448c5b287ff1016200c6648c131746461cb538b172006295c70691071c0e30f479d95011482292a79dcb7b1fea2cac88a8eed162e500ca7b8b87223a202cabc857b163e52ec599914716de3d2c99e8b8317c636e479d874f0f62170c898901f1c8a2e5c1e5959124f1326e2c88f0b074636a2891c80d0ffe200c26f85910ffa08c40dc857b22463c9c9c55123962e1ffc6648b2b13ea382c40688032006202cabc825909be535c3fe8cab130a440c75f94031826) (ReplayFast.packedGroup 6 0x3f48a88ea51d36454ca25880b19ce295c7a088091482200c3fe8fdb130a27d48818a4b14c2400c4068cdf1d7e555c07d80fd22a23a9411a81b92612091472982df232e41f4afb8b6527ba37cc8838b17224a38848868ba3187a2f8c6098f4b1ff225d49544ce7ad4e54b479c53f9a7f24c4419e831f2aea339cb5c564d900e402c0cd819d2c993566a608f40aaeb47e4aba544b901a59147598f391eca4aaa7edcf412aae20340dc953b01ba5154903819b033a08d47ed944b1f9604ec19e96b899973cac7274f418ffa3d0466588071ab24084ae08fd704a243643ff9123034e3c9c065834705e657bc0ea90651012579493b55ef900e202411895eea0433d043fe8ccb100e08c40d387ff0af63c9cadf9123204241fc40487a508964eac06d80e1236a552499b87d50fa64e2c68594592d054eae3ff91231996201c3fe8231034e15ec27693ab266e4c94b4b53ab8ffe448c7a08d5905e63c9c83f88092d9a1f4c3ea857b0f4a112cb418f7705a217ec1a393e3275551667bb9184a4ef202422587a5100e069c9d990a3040e49da83fcf271e8235641a3956527561ff466588070462069cadf969920fe36940219459044941fe4038231034e56ac13c827720fe075411256cd89025522665c7ff1e823c9c6ac834722461e9c66590d904a220242258c9e9997448c3ff8ccb08963c9c7a08d59068e1e9c2bd90df2b86327a665cf271e82356406582f3068e332cab289f50ffe3324adf87fd15062024609917317465b3406d80df22c23d0479395bf2d9a369440487fd01be036c6ec87ff224635641a395652d323294aa48cc922e62e8c60980cb05e6332c9d58e9313ea1e9c2bd8a830bf652446ca87fd1e4e3d04b4c87ff1992448c3d391ab1d9a4332a48cc3b292208c465593371d7256f49795161a2d2569413b9491187645847f154919c162d947049490ad9b1ffc66487fd1e82356479383472aca20248b98ba31fea2c5c60980cb05e6332c95792331d822f8c4fa8e0b1c1a2cac5fa8a8321663c2413b8a41224a4424703911512ea382493f8a4b296a5b3461d949329222d94655898520363cba652c4810ffd5b360dc96cca9232904892927f296a53e47fa8b2b162e38348848e07222a3bb44048ec117c62fd45bd94911c3255c49e5515f9c923ae2812c15520494146aea8b1e9e4f3c9c3ff844b0af6448c36587a51ab213b486f905122461ffc793874f089615ec36587a51e82356427687fd034e457c65280db01c2468c825920d0d8a3e1470b4ca58ffa448c7a08d591e4e1ffc8af8231034e4b34652857b0896437c36587a52332590c85185b90dfa1c0438186f71e1a363469196452a86408a691d5e91a463ed2828c807255a49543818f0d2b1236328afc44b0d961e94abc95c924aa457c8284ca58ffe1ff46648ca5100d414637e95e89e4f448c27687fd10121ffc2bd8f27224641446ac88090ffe15ec17984ed0f4e332495691871d560ff42b0938d1c9610fc9ad87150e36507c8918d3309da1e9c3ff90511ab2202412892ad230e3aac1fe8e4b271a4d6c38c90430e361c0c21f85610af60bcc654957d241a350496d85bd0c8619a484d541f9e1232c42fd920d283e190c6a04f27900e3eac0d382310b263b74b4b8f271a3d3aae89187ff0af613b4b4b4ca981c2036c3ff8cc92246356495691870f4e13b42fd91511b2a392c6c692db26b6485c1e687150e3632a2699d1230ffe15ec27696cb2d2d457e9af8231034e0944b3b967901ee562a828c7ff0af6448c2768481212135666ac9051100e448c3ff880b0ffa457c992963f1fae17ec3628edd1a65457e3ff857b224613b4b4b4d33a97a4e32981c8070462069c12c8321260659dc07b8d332b4a457c0b681d520fd356682888070ffa32960d392209f573eac0d393d101b634729cdd58927363292828d12310161ffc95690511dba4e32828d1230ffe15ec27696969ac33654866d0cd232a4b6aa1dcce3221229049d24d1fa71a4cdc9c594bcab3f47f4acf4ead9c1638248b24f4b96562c5c58f8b331fea44547768b7b29f253f45c38f4aa63753e498d4f418ffe448c7a088070ffa3ab422587a51006069c68f82f30e9e461ca1d87ff1e82201c89188030af6069c3fe8d1f04623ab49669221230e1d3c22587a50b220bcc276825126be46646a680db01c245d416d91a3236a41241fe83a30bf61b1494b914f2bca3f1c6b08e490b7e359431f543ba8764c941fe8fd7229e47cc9d990511e1a33ac10381d703aa36dc83295e524ed50ee401857b09da58926b2cd650dd93ab67a088070ffa08c40d39207130a337c5d18c131dfe2d9c68f8a8316f620245f1825113ea440c7088ead1c4252d48b99221162e53e49b48b871dda44745cd9323267a4bd4a1d8f41100e448c40187ff034e1ff46ac922110121e147668eab271a11749ad4eab9012448c7a0880710061ffc2bd81a70ffa35649108ecd06421e1c3be8d1f04a245cc9af82310b220bcc2768eab22ea462480782d9196259146ca83dd254238540ce8d8b21523b3c13c8e45270a3f52a1dcc3b28762f9c89892a529762c7ca808a41149551660ea8de8a70b1c549c24d599506448c40187ff1e82201c3fe8231034e481c4c28cdf1a3e20244fa91031c223884a5a8ead17c62e8c6098eff16ce2dec6ac9549264a0ff46e0918928b2)) (q (ReplayFast.packedGroup 6 0x75c98e8d9b1fba584c72b8565090e39dc81f4ceb99d636346558fd70d8a4e342c895249ccf3d04733964123d1399e7a087fd0ffe3c2c4059579100e49ec1d1874f00da20340dc9241100646dc225857b01ba402c7eb85fb1fba399c6569310accb3f24403554183365502733d63910061644b5381b9236e04b407d80fd22a2087c8748ed11fba399c31b966522da11247cf8709214558e6b4896389e1749ec7a080dd1e16202cab1834725c9558e401956309be3c2c40594d7100e1ff47a0955724f603742e193c50aca155483e95ab23d21ffc686924704fa17ec22595c91c8a3a1c86f950f1b6e453c8c7939ea78b3d04a6b88072ac649ec2e184df0f6203743ff857b089657243a793c524f6535cab1880707461d3c225857b1e8258842e184df1e16202c3fe955701ba0cfcb22907d03723914af29571279a3e94ad590d104fa53a29e2d3c5031a17ec72290df2ca5558e7a0927b1e16202c406833f05e659040dc90b92ac53c2e93d94d7100e1ec47a08f0b0aca157c2aa93311ab21b2c3ff844b0e9e5182998c80329ae201c7a08f0b0abe155493d87b120121ff42b293312aae170c83e87ff1a1a407aa30d20d28c13c2e785927b29ae201c3d88d5909da1b2cb0087ff0af6112c92a90df0df63c348584f0b9e8249eca6b88071006137c3d887fd2aae170c83e87ff1e163434955901fa30e469c80f54d7a4f63d0406e94d72746203427687a52d1649ec7a094d7274620343d284ed20021ff4aab87d50fa615547eb81a704621b143ff938b08960e8ca2c8f92ad175a2c972927b1e82535c9d1880d0d961e9427687fd2aae508c81a8fd724221ffc8c385fb0af6112c7ee968ea9af200c3fe8f410462069ca6b880b219e49ec06e87ff259a461c8cc95c92cf9535e40184df0ffa3d04aab83a329ae1f0c6f98fd7034e1b1490885910bf64b4c6654df38ffa3d04aab96aaa9af3d043fe9557101a535c07d80fd2bed473e16f82eb05b149ee7a0927b1016473c0ce91e8a39f3d0440491cf1be61ff493d880b068e0bcc81280cb23b655941588f71100e555ca1495bf0ffe159c0a3964d24da4e248fb823f2c3206f40dd81b91bb2077c9a8968d21ae1484a3b4f71aaae0374a088fd7212a58fc8a8823f01de55d293dcf411012555c3fe91cf01ba051c6f987ff0aa6158c2b3964d09da5b2c1fe83ff1c9649ec4048f41239e4004aab8df30ffa50447eb963f22a21b142fd8d97297a4e3293dc8070f4e4ab493d95a32ad63dc47838f1725b63ec46b093892a764c2421f935b242e0f3433786692bb604ec09e8245241a350495986fb194d37ce7a08df3101658140ce91e8ac0b3d0440491cf1be6202cadf87fd0ffe0d1cab282b10196476c17990252852051cb26955724da4e248fb823f2a763f5c0dd8dd903be201cb4690d72c0a51da6f9cf41174620248e790011656051cb26955717c603745bd87fd20fa2c5c5208ff51be639544038b650f4e4ab43ff857b230e542c6098a5913ea382c89291091d5a443488a8eed24061ff48e78f411012555c83e90012c9a395440387ff13ea542c06e8ead1f0e159452c92ad17462f8c07980f101de30ec8a88ea527da45a4aed91e91e12454c11a82df1a920be479f8f4b130a091caa093d924d93e1eb2687ff09da3e1a901d3891e0e04ec09e8fb127da45a48f48f0905be2fcc17c8f3f28823e44704911914964c8c530954529f22e1c5cd933d25ea480c61d81b92d713ec60ce91511bb235829ecd3d9005a020c7d84f4b948237cc705912522122c5c8868c13230e201c9568b652206292c53095451e963fe4ade83cb1fbd56f640387a71482574465f8e1f12ea53fc9544f079b2e435c97d90b0a4f7461c2bd92ad0f4e13b407980f101de55ac93d8f1722a24b6c8c48e4b087e4d6c90b95db079a19bc3348f710e2e1bec724920d2136350272acf411012555c3fe91cf028e4004b2684ed28223f5cad981a70ffe1b14805857b1b5a17ec0ce819b22a23f7493680c521ae4bec72a8f870ab63c1cade50b18f4e4ab49dc8d8c9cab3954858918527be12cc67f8cfd2a3556f6ade9180a12b0b84193823b2129473e7a091cf1d9a2d9c403955716f61ff4404880b26be069c805819d2cf230ec52b880320065adc4c28cdf1c1a441c1799647162e3bbc5d18eff182627d48818a411c22292c93f8a61221a55148888e18a39f3b3440388032c9a13b47a095570ffa3f5c0d3900b0b225a9c2fd92d30ebe399a80bc345202d59e67e596789d9b200c8018a571e822024aab8be317463b3461d87ff19922cac3fe907d162e3fd48e7964d0ffe542c40151cf90162fd41798ec1255e304c4fa8e0b1c1a441c8e78a571006400c7058e0d220e33247a0955720fa3fd458b8b2b17462dec6558b65148255c489292e71c123884525910d14c24454aa28e18a39f26148818e111c42443488a8975148255c45258da114c2473ca834e199dda53e470c4ecd9e8259343d384ed1012555c06e963903723b343ff87fd20fa54ec9f4964d2a161ffa9f4c80b067e5914658957125563ce472495a923da3a941128dc30336067412293e91f96598496d831f247204ecb5c564785c6591ab26c8091ab220344048f410ffa06e4b2688090ffa3d04aab880d037254ec72980dd27f23d0440187fd0ffe55c4406955720fa06e426f80dd01f6) (ReplayFast.packedGroup 6 0x4764b4d95e9037a371c11454f184623d0440192f70f8e137c73392752d4e1b040d383a31b7a4c949c594f0a34b201c1d190999b7a45249c651d9846206c49ce8229264a371a733ce671b6a476440190991e8147667a092f71cce200c26f934307460184a9b91d90b1e200a8ecd0f11006137c3e391d9234a5944a6985c30bf6333465986bf0d761d6438a95550e9a1adc68b4e679956201ab28c8030f8e4694b284ccd90061f1c8d291d91d1d4bde401880b25ee45d44038cc90ffd45d62c8819505e6137c7a091750b22137c1328ccd2d1145d640687c50f4a57a48ba82d12b8243647b79042abd3203499283fd07fe3dbcaf452f79016200c26f8f4125ee399c40192f71e82577c2fc8ec70bf608c499283fd273a385c9c54ec7874636f2aefd2f7100616447a083e30d82137c1d18dbd0ac215441ff95df0f8a56e48a591e31b5239b42218ec72779577e7a086c11016203413281b12bbd399e40394711cce15842a883ff074647cc119818d1e8251c43d8932507fe0884b56818d2c395ab6b56880ca3e747cc8a78e632b6947ce4038f410d82200c1f194710f62164440582f309be203413291f30bf617dc8d3957d2cda110cac392192aee3f1c6c885cb095e3a128f9c8070f62200c7a086c109be3f1c8f94e679e820e8c6de4e17836a20343e295e9a29e57a297bc80b05e6200c26f8f4100c24bdc70b880d0f8a1e9473393d321b21b549ff8f410bf6469cabe82d12ce2537c3ff80df01b61544225925f241a37329ffc6d50da63d043d293ff1005399e6558806a7ff170c3ff857b08961d3c72290df1b1a32ac6e64e1780c2202c70b86c527fe17ecb0e8de2a7ff200c3ff857b0896385c36293ff100e1ec497b874f0b863914abb8f410d761afc4528e671c6e49246c88e491af6426c39f87412afd385e0308e1719563bbc2fd90f09ddf3d0497b8eef21c61ffc3a785c3074639147338e6c9c2f32ac40351f38b861ec43ff874f089615ec722957729e13f1e7e38802abbf200c2c887ff089615ec26f8f41289e53c4aef91e2a9e31ffc3a7844b0af63d041d185911cda48348d7856129e13bbe7a088030ffe1d3c1d187b10af6112c86f80611c52121c90695771cce39b42fd90f09ccf1ffc3d888030af6137c7e3557799fa55da97bc06120f9513e401944f24e9555640184df2aa9577e7cf91bea09b1924826863ea35f1ffc1c991aeac9f593c8f192751cd936064018a572006360298acff51656500c84b8bf510123b045f18c3d163e52ec98a95df1ffe4bdc76b8b649b3320340d88d989e833d047338eef0ffe1ff4ad2c06d04a22024225857b04ca203427687a504ce09a486c96430e9e170c2dc8807259a3f5c11881a727661b1412395a503b2461c8a890cb1b2a5044091918923e64e7c4018e172d064a5ca5c851d1d8e59fa777c80b1dde201cb1c95790ffd58e6b1c8e670ffa3bbc4038f412c1e01b43d384ed1016436406e886b04b609749e892ad0ffe15eca8588031f6246ccab585670ac64e3482095a32bf237f4ae8935b087e485c36283cd0cd219bc37d8717277a3924742909b1a1e3502ab5d63910163bbc40387ff255a55ac1e58fdeaad71ff4733825b04ba58e44058eef100e1ffc7a091052a16200c03687a727a24ab406e8fb11d4a296478482eb05f255ac9ec8985148243fc89293ed046a3cfcb4991530af6583c61d8ba309da352c7d98be313ea3d2a9eccdd910c606ec9ec556b80da201c3d3910504b6097440592ad1f623a9411a915310d646cc520918721fe4494b078c3b174613b486c953b1fda091c79f89852d2655acae4865f197e2f8c8c4921713ea3d2aab5ca41230e43fc8929693048e26144058dad100e557c2bd92ad2c1e30ec3d384ed21b256b4ab585650ab6584c1e58d8d26b610fc90b86fb24aa2f8c4fa8f4aac271edc12386c528b63d5c1cc86491fba1064b0985fd214a374a7d8c19d24da3ec29e8cf4101ba4f42777d63909da202c73390d91e821ffc77788090f4a069c3fe900b23aa17ec7ee8e169ddf399c7a0825b04ba1ff4777941122a25692777cf410ffa399c12e825b2aae58e4276880b21b2200c3e18eef2b4a3f5c2fd86c52c76164484e94c6ad235a4470d4eefad223bbab1cc80b1cce3d04406827104b209bcb1c88030ffa3d743ff96c31b1d58e67a08e67101a202c12c83a304de09c486c87ff2c7206e499a87fd2af2201c80596c31fae17ec36296a71012202c727963b20ee45b407e87b12bee201a83bc809101639248b690771a4a4b046a1516d901245b46f58e489ccf399c93d87ff089615ec785874f21be32e43ff8e6724f61ff47a08e7f100613b42bd844b0f4a3e4c67580cb068e051c0368f0b1f863f5c3628c9323d20e8c2fd819d230a49b4321864927bd32e665c88069cff49ec3ff857b0896437c3a78e671e1639fc93d87ff0af6112c86f8f410ffa01b43a78e670f4a13b47858231259a44cc2b1920d20924a5c92e8d691a42453a899d27b0746399c3fe87ff259a08c42bd844b21be3d04036874f0f4a3c2c6558fd70d8a164420a841907ba4a548f9914f226633cca9f95ed272d39fe40395c31cfd33ae7a087fd00da49ec3ff874f1cce1e94276844b0af63c2c40583a30d964e64abc95ed2bc616e440381a71f864ecc86f8ceb1006051c7eb95e51f6a3e4c70b86c503b2))) (q (q (ReplayFast.packedGroup 6 0x397c276880b05e6200c3e2859107c658a476ac231034e3b52746d2471d19397e97b88091016094472f964123d1397e7a0880d25ee2024405825105e6484c72f880d2a065a64a93521395063d04404880b04a245cc4fa8e0b182638245958ff5162e3834401900314ae441c70391151c222c5c71094b524255066406880b25ee202411881b128ba4e44a0c911701ba52ca88bc8030b223d04404880b13ea382c706900314ae441c12891731fea2c5c59587ff18262e8c5418e07222a445c8dc54b381fa03eca595117901a382c4059117033a066c7048ebf29ba4c52b23c25105e6591a74fce9f269d4d0e95592489e3f06e40f78224a427202c5d193152a022904525526ba4d6484a86fceed223536d62e990c8aad30f8cab451a9962e46a297bd2f71b6a437c97b8f1f1e822034276934321b2399c64f87fe9e3f3d0436090df04ca202c1d18f1ea5ef3d0497b95c1032a5a6c86f826f04e2201c0d88d1d2b815a6eb4d81bd1afd570697b91e51e814bde403823121be436497b8f4110160bcc132826904a257049c8880d0f4a5834851819524be088c06f86c52672501c3ff8dc3245e112cb219049074616e49d89188a1473d0497b86c121be202c132880d21b2201c9c887a52c1a1f4c3ea95c104a209a41338e6701960bcc3ff857b0896590c3a79187214616e42df8f2d0ffe1d3c225857b0f4a45446ca9627252a4e7c1c98d409e5b444c92f81b501be3cb46c18ef10f720e8c6b985ff20924ec4b134d739ae616e43ff874f089615ec324860f1eee183428a96271d920f1c90753b18ac2155c9d84d738d8243246598e930d1a35cc83295691ba64bba9d9d14f284d45668d591589a9f1b0474250df9cce3d043ff857b0896437c6a787b128e2332436093b322f6175c92a95b526b60e8c37a8e84a7673d04a3887ff0af6112c86f93b310160bcc7a094710f621ffc2bd844b21be58247a98281056e09f492a914f2c6640ca7a9c80b05e6397c7498f410ffe332436085c328e21ec42bd844b21be1d3c7a9914f07463a14b2e93f12c3a3f847e7565d901659748b18e40a76720348a78c9e9a9f1ffc2bd844b21be1d3c7338f41100e08c46a793b31b321e9436592cd1986399c98193b29987330cb4d8cef19e6121c73081bd2c4e0e8c6a691690bf60654ad086f50e261bb430690c8ac674fc4ad55163a356458a9d9cd4f100e1ffc2bd844b21be3d049d98d4f100e1ffc2bd844b21be1d3c7338f412c660e8c9cc85b90b7e4fdc7c991bf2ce217ec0ca86c12c763b2c7275671aa22458cb3882fb1bd14ece4068cc32d361b2c6cb81bd2d7e4eca6f4d5a10d82175c4548638aa234ef490695109a9f399c6a788071b32069c7a088070ffe4b3440582311bd2466406d96be9a9f201c40582f30ffe15ec22590df25ee1d3c7338d4f101a403c4038d4f10164e442fd8195101a3d048a586c10ffe552c8c483df07fa0e8c20a85570ab25b32aa5cf410d821e943ff844b0af60e8caa583d92ad234bc69a554b8ffe15ec3a7844b209248347a086c10f4a39b4aa5860d2309403e80782d1241a52c26a7c80b27220bcc3ff874f089615ecb198f93237e353c40582f31cbe3a4cb1987ff089615ec9c891bf1f261d3c7a085fb032a1b048268cc507463b2c8644d4fa01e4ef49068d4f2d023312765ce6d0c1a3b2a662c80b05e6112cb198fe5198a59ca864c6c10c7d4bde97b90c9101a1ffc225857b21be399c7a084ed2686570c64fc80b1e82195c22587b11b06327a864c7ff0e9e4bdc2e1844b0f62432486c82591ea5432697b8f41219245249cd50c9a1921ffc225857b21be4bdc7338f4110163f3c240961d2cb94e6e3ff844b0af6437c9fb874f273559763ff874f0af6112c906880b05e6397c74987b12c12170c7a0965d237e55cc95395372596329a7e7c7b110160bccb04834101961d3c2e185fb235606740cd8e451f9e59140d88e3b21c63574965929b21b5591622587b110160d0472095c3193d432697b87ff21925014abc50c99016099403092f70ffe3324119818d21921d3c225857b1cce202c17984811cbe41241d18e930c2a182c31f5537a41a46fcab98d90a5ef56cc403558fabca39b294bd2972439399e733958f1e82200c97b8e671ce6137ca9b96450746538484c564590163d0440192f71cce39cca9b86c10b220f8c3d884df0ffe15ec22583a3082e1d3c8d795772c8a200c3d884df1f8d591673696450902037481e4e73901a1f14739553780c254dc2fd90f0aa6f200c73395371e820e8c97b87ff1b561d3c2e1844b0af61ec426f8e452aee476479c8e6d1c9238dc6c886b5114a1afc659909b1ae648a486251d99006399cab887fe9ccf4bdc4018f41100e399c0ca859123b2200c40391751ccd476640583a323b257ca733c80725ee200c26f8f411cce1f1caf983a30d8236f465588069b7b36f4b539275264a58449ce4e67a5ee200c7a08e671bce399c405944f100d379e6f3839f07fe36f2a27c2651e821b04401859107c60bcc97b84df0ffe15ec2258dd10bf606740cd874f289e0ff41d18417235e3e748c4903d1f96593aa27cf41074636f27cec1b10d82200c2c884df0ba618fc7ce944f1b764ac47244dd18af6137c8078dd12739399e6558806a5ef200c26f8f4125ee399ca7091a5100616447a092f70f8e08c4a7881950746) (ReplayFast.packedGroup 6 0x6ac80588070bf6578c77095b72182201406e902f1f9a4bdc40184e522e2050c0a881ab23aa01b47ee823f218e04f47678f1a9dc356dc40381ab2bc643044028ee110123d447738bf317c20374817814f130a4c9c7fa8cd925ee295c40190031c1a2a1458b8e07165644545b38eed18262e8c8ea806d0462067452089f51daa440c7108a4b296a5404a7e8f1f03e2432c9b94f1b90121d3c78d4ecf84b25ae2af1c8072182201407d80fd2bc54c9e860910510095b1eb638802abc701b4afb5179a92e53aa9c9c2df258e08fc9c94dd39ba6364266cc9f51c1556de405833f2182201403681b901ba54ec97b8265238a56dc78e8803248e17ecb20819d03361394b308fcb1eca33648638e7b22f2054466d96b92d921e2440488072c86578c993823123aa3b3cab09195257641e26e7c80308b6373c7cc9666a5ef20140799224a40b436466d51479e5632ca77dc39921914c36986874f1df64b62a7ed517163e53f45999323295e449c8a39204a21f3fd488751739b0e3ad272dc7ff1cb61d2c7e8547193ea440a860c7ff1e824304a38917325ee20242eb94d1231213b48c38e4b255a420c9f89472a31353440dc880ca8e7461c0e181c50d8215eca3894732312365c71d9151236a3c2474d8def1c1d53468b98f412182175c2bd947129a24bdc404940509da1f0432b87a71b5a56bcad691871c964ab4aaf908328e646246cb843f242e392496d9683232a45a411890d52d7e59dc7d5958aa2d354a48b49247277a3cf490695371aaa4c142de909b0e6e35d2a02d1731e82430466485d70af651c4a6892f71012203412c94052066346c64a950301f23fb48b481eb248e0a1c84493492b161d7c8da8da50d72353c1d28e7120d554a60cd91ab2a513eae0b681d29ce3370c73891891c1d430686092f710123eac40350c1a2e647947a04e5b8ffe3cf42228e5b27793f961cc8d4ea9a33d04a689172a40b445c99e8eb5240a361a848d0fb1d6942be89592f51d822fcaa6ecbe729b945ce97b8809101609448b98f41215e201c8488fe50f4e195ca3287ff05e643047848cb10bf650a4b4c81eb03c2428482f8f38a1834bdc40490af2122202c1288f4101be036c86092f71012202c857909104a23f943ff8dc101b6037c7a088070f4e195ca3284ed19921b042bd85fb033646d4a148dd903d655cc8508e49253238e2860d4291bb207ac7f64fe590160bcc1288fe5101a202c128819b033a4304b198e3e9fcb3f9416d50919e82200c1f184df1012202c3ff88070d820bcc1289173212242cc78485fb24d2484c32b87a72b721f14a32922ca427202440587ff199242441798f092c82484a848c809101609448b988030b22137c3ff8cc90af63d0406e8dc124264244a1c87d51a3158765958ff52229430640582f304a220348d590c09fcb202c1798251101a3f94b0e8277206542be97b8809101642bc12892d7032a493c80c8deca15f4bdc4048f41215e397ca0c880b27224bdc40487ff0af60bcc1288f41100639cc190940503623aa4360859107c6374493a918723c617ec0cd819d25d21ffc2438dc11c5242cc934922ca5d359e48484e5fa5ee20247a08e5f215f202c12894292d3207ac7eb4e5f90164e447a0880307c6397c3e28591215e478c97b880925d256e436094190ffe15ec12891871d3e08c497b88090ffe0bcc12883210362390c6e8819b033a564c06e9557212a59848ea8fcb2b56473c19d832f2aea333c762907b00860a3479895f69d3f3a7c7b688030b223d04adc87c51e561b043ff82511e6a47a42fd84b124d53cd62bd8f352b26103c2e985f721913db67b680dd23d232c42fd926b1d421b041cc91af2ad13a862598e6c9edb3db43ff4e9f887e141c74f55938af63cd41fe95929cbf200ca0c880b27224bdc40487ff05e609447a0880d064206c475486c125d216446e885fb096249aaa0cc80b25ee20247a094190faa1f4c72f8ea11e824bdc404825122e6346272fd2f710123d047508f411cbe366c97b8809101609448b99419272227d43ff82f318262f8c40195b90b221f141f18f3323c658a46c88a571c16200c8018e0d07c61f145b38ff5162e2cac405939104623b045fa8ba314824494710910d222a3bb465589852206292c6c094f922364c8c8938fc5034e1b0440582511c861dd43c3833f245642ec10481eb1d8a08948ca932523964b6a7e2d12f1d6a43ec7e28c0b282a4cf4a758b6f29762c7ca808a830ace475a72fd2f71012202c128917328321f4c3ea8f411cbe3a8468c55738ffe55cc43c90aaa27b44f46044dfb9bf644a298acdfb17f94bd697a9128a9bb4bd45fe4ebf97122e7288ecb872239441e5c38b9c9c1b38348834ce399c6441a884ce0d221152ce6719108a25f30ec89750fd987643f287dcc3b21f5445e61e912eaa4f30f487e4d87987a43ea850d5a904494b6e96d8800a5d74bac85056bf90ba5afa717c57b1c5d55de67a9576acef0964b3b55318d2a54c280ccc912031405e1779016ac4b58944025435a86a2032674cce91b0d55c6ab88800ad635ac44024ea190160944b4c942903d63f5a68cd4710d82195c27687ff0af6200cadc87c50b220f8c795967523c642bc29c922d07320e4c68c90851ba61d2c8f68ea1234d3b567058a412249397e97b880910160bcc72f80cb1da9397e7a092f71012)) (q (ReplayFast.packedGroup 6 0x1d3c80195b7101a1e9403680dd229a08c45d193d710160bcc5fa8a4124fe52d49b492af21823dbcadb880d0f8a01b406e914d0462069c752938b03360674b1690aca55f2decb558eff1d4a2cac7fa85fb03360674a0191192c5a295c8f793eb25224f9c78e96c716ce4cf42e192ab1b724e4c72289751dd634145c192f5295e2f849dd909504a2473ca0992af2551591e4048cc716564f5c4059647162e43045428cd9130a337c4fa91031c2203741798f0903360674b169433296a500c40190031a0e4f0c52b8ff50bf61ffc8598ec117c656dc406806d229a2e8c5fa8a4123de4fac94893e722e63b3c9918b6725ea1e9c9559269267a5b1c3e283e30d82195c916920b24c64caa9b7c7ff00da03748a68e7d196a3e54931936f1d054abe957880b24663d140bb9142a3f347e473e4f45901648cc7a29196a7af037486093d7046201b491293db01e245447524d7d930a569c6be53d7ab6e203440194c30f8608c403696ab1d4a3f5c2fd86c527ad4df69be8e7ca7af4f5c8c04f6f80da56dc7b78cc72386202486c95e699b308c466c52739656545c8b792731dda508476a4e838ffe1d3c741839325b142b640190ad0746166c2588457228d53f61c99084abcf20343e295e6aa03563476ad32328b7489ca2d4d699012112c90e874f072635a2767d1732646525c72992f4a4e72cac939949d1cd245cc7674f1b8e5e4e9a709cb2b1f164a447094ecfa646516aa93cdfb2a4d43f61328e4105e246a2782d1171e0a3ad297ad41525ea43f278eceff16f64f9cb63933d1b72525c78e50c78cbe1974a844ee1a67a525c770545ba24e516aa8cceed1706489c9918eeb2a3245c6a6e9090a8b744bc99e945b1d693c765c18eeb2725384e7fa9496a1fb402c87e8e12a1234e4c8488bf31d823c72770cb831dd636e49c950919bf642429c9d4bf225644bc75a90fb2016554c9909282a8b74d5c87d5091a25e402c848513d980e4c8489e4dcfa67a4d5ea0a900aa8e34a0ca385321a6422f8aa59d3a529653d0682d94b29bf348fc82d4e2da522375e8e8948c9f6f29048844f29965652747945317a62e4462addce052b75567eacf94969fef3fdc9e79430a4e72cac939538187464e047db84ba9f533ea443d8dd69df31ec477c8e2ca8e3301ca4f55319c6e1344a984e019c0251c4acb8df9150a3d045034f299fea4f9a8b9ceff1fed47f68fe8d9108ae14c28e2d33d1b72449c88b91c51d69549e805952722e53c166c394c7a506554a8e2d4152016361a7f6c1ab1d6533f667a8cfcaaa73034aa950fd981643f2a93cc0b2a4d402e6059552a23b2fa45fc51179826445a897cc13225d3ef66098fbca12f425c88e5431a8624472776ceed2239446684b9118a9c750c488c511ba12e446a7fbd43122355296a528ff6a86f50dca71564ba86e2dc2a57d4af16e13d268ca80431e92201aa94c1b92a5145ae132916a99d333b467453c3a216587290fd21f2c394cb69d4932cabcf203427295e6a06f20343d384e5206d500626284c92801326664c8c97101603049e14d3d963e34f28b5c80d04a245acb258808a8ab390c3c29466ad8f2dec77f9226a31f36348d3918e9d374b9c91352d3837a410aa1ec2432879567eacb929099fb33f4272959ea10f201c7e89086a16f200c1ed8537216d530e40184e50f86530c9695087a8ea421aacfc4630b36567a78ecf511011394e734933ca61f0c749875321a6422f82b17d1392c5d39a677f94eaaa7b54f44014e0d8bf647a2afac3992be951b62fd821ead672e0c7fa9496a21344948845065a0ca21a485d51a9832a07140e195faa85b504c76dca071db54be609592f924a13b6e3ff89f520363b6a939d27316dd443e595951722de443c5b2942d235139663af8e592d65490e3af9242a02f091480b561f81c6587ab48c1a72d21430e3df90c2a62b2fa498a5311971e2e44109821720ad463e8a7918ead734bd48958f5117e933660d39352a6433b0499052f7895632ca6eec18d1bb940be231875f0746166c74b535fa6be494281bc80d0f8a40da6d7d05b1b5d40de32b9036a64f2d94a7c4e13a1f63ad2a10cb8f1722085435095a728414f0609d93c0a7b7201407793daa843508470955b7ab6e1ffa828d0511665578e3628fd6ab6f4f74adb5179a2f24cf2adbd0c1100a0374adb95e32af20964993902f02a2050c97b952d19b20b840dc96b8a5ef430440280dd264e40bc7e695b72bc655e412c92f710064c4427296c928d94c46860880501ba4c9c817814302a256dcaf1957904b2473c988926119b301b40dc953aa64f56dc99395e32af20964860880501ba473c7fa8cd925ee295c40190031c1a2a1458b8e07165644546098f9901f603f47348a41224a3884a5a9403212e394c3e1830d0f4e4aac8a88f1d1d363c2416990e917e60be44fa82e12d8e22a45d1945520163fb4036898516ca08fc75291c5220653e47c886b92882597c88d91a916de53ac99e8db9224e531c1c983990c3a18e42e185d717c62dec78254c790065b24a6387a70b7a3ca470f54c78f86531c2fc87a72d92200c3e1888326ae373c65a8d9128b616f47944e53a182201407e80fb2b6e578cabc825901ba454478482d305f2394a794c3cb1e46469c6b78f28ad8f58ecb63951a9ca7096440280dd00da06e48e28e532725578e8608805100e) (q (ReplayFast.packedGroup 6 0x560e9489498abf738344fa8e0b233a36bca5a940329324a3c948549996ca53dca4c8806a6f72d9440391391d7e4cf4890937b27253bf69918efca9333fdca4b949925ea3ffc91153c790123b045f18b65100e2dec85d8eed27d64f1c67b513d8f76334a916c3e30f8a48b285dcb2b28064a4485d4ef78da63bdaaa9ceeb226e44ec88ed315223a44acaa98fbd1d6a44f4a4f4e2797ea33da720c80d01e6099472082f11c4e0704afd50eb898e43aa7c5ca59140e27d49ed94fb1f154f2e52b948aad672dec5b296b3220d4a3e70689f51c16467480d8a0721f2565a973ca5925cd325e6c3900b2aa63d445fa9282a5cf29048f753af8ffe11149d7528790164a1c973927926ce325c1cd8ddb25e236dc9475571aae24aac9e552098ffe0e4c26392092b053726a7d8dd69e6720243ff84811e6637241c984c72c063d9c15a8e8c9e57200c2cd83a31e5636d2ac1d5830ffd36ae6d58b66a9c72f8477f8b7b2b1a2cac58b94f929c65b1c99e92f52b4e4a2caea54e396f6500c77f929129c63fd478e4cf790122f8c76092f4a7974f2c9a14cfb962e2cac7fa8cfa9ff720340799684a38b202c5f98f5123893b6693c8ed91ff533ee948949899ff33fc67d8cf70b3647f2702ce052b7645cc729547d8e9e51f49964ef78e9e453ca3ed1f1072251f2996d32d1b19560e1c995829dcb2034079874f1dca3bdcb4293a321b209bc1388f65101645fc7ae8393098e1d3c225921d209e370467252df8b364b7a85dcff52931394e72992f4a4d30e8c40586490726131c934908527c64a7c16c84032176370496850ef9fea4f9aa1bc80b17ea585c760949916564a429e5cf392cb24cbaa4ccb7b27ce425c97a933d2d8e441c5b29498a74f0adc9d393ca99c7200c8018a5719c6382caa78e1128664434a5a936929c64c8c89394fb2942504ca1b9227267a50548058fbd1d6a527c60392831dd643bc5c15229a4524e1a877d64b12ea43baa47cb7b1dfe523a78ac0e501c63c529edd055140e1ffc4fa901b29f6522a706c06d20fa383440190c101ba01b49ed922501e245440a38e7d196a1ffcadb880d229a591c40387a7198e57249498ea52b131d3c2e1958922a6401475b83930722453c92a8d6f2b89331eadb8cc72c8e383440190c101ba01b49ed922501e245444048f0905e62fcc17582f917c62cac4fa8e0b1f6e2a1458b8e071fea445452081471cfa4f0452c8b65224b2e8c7fa8b171656382c892813d27da51047c88f3f2d263824a5a91ef29f24fac86f929122f24bd28e1ce131705331e3ff95b7101a591c4038cc72386202486c956ca78f4f1ca058e9b26794bd699192f49c1b441470695b72c8e201cb509647100e38342e1806d2b6e203406e82f31c9a17ec78491c9280e4364a138ea50bf2469c8a98cbf0796510a726d647100e3834adb880d1c9a57243ff4e4d8ffe56dc40684e52c8e201c7068e4d2b56170c03687a701ba430422592ab2ada59cc3a790d91c8a47a4965819d1d0e031c8a88dd91b2a336c8a78fcd072239f4931920ead43202cb5087feab570bcc58b8e0d148256dc40684e52006591c40387a716ca03748608a8504a2331cad58f09165609f417087ff13ea066c0ce92691fea5a8422595c91c1658b4892910914ae388470491ef296a4f0c9f594f928064a447fb949717ea1ffc95580dd1e1206748e78ba300da203464c8fd524b23764a758cdb267a3f346dc93931cfa4dbc7758f9524c656a46808b830a3614649168b7a9c1b3834036907c9c1b1ffc03688092b6e203470684e52c8e201c3d3825110161f0cad681bd2a76197c86c92ad10d6096c8608ba314824aacb1d962d1b26519ab1dc9f52182037403693c11012331c5f1963b0bf64e2ca368f09236608d412282eb28823e449be4e0d8ffe38345f9880b01ba20248e790c100da4f045d18cc71fea2cac58b8be3148256dc40684e52c8e201c3d38b65150a4aac77d85fb2a5a4fb478490e905c20be44fa94411f22382c89291091c0e44547048fe524fe2deca5a95009df727d45d1806d2b6e20342729647100e1e9c06e90c12c76489478193db01e2498c8a88ea52bb6454c79c537d96563fd458b90c1150a382c8848e07222a44945f9880b2c8e2d94adb8e21296a53e486f932325ea4cf49138b7b1fcb175c7f2937cac7720246638b2b1fea2c5c8608a851c1644247039115224a01b45f1964716ca3884a5a94f92c75494ea7592531d7d58ee5f9880b2c8e2d9440395b7101a530c724963b0bae3bec9be563b96f63bb49918efd072658ec8f686c30d7a1d2c3aa8dbf1b123dcc7dc945a9dfb2fcc4058efd24f2516a706c0dd1012473c5d18cc700da2f8c52095b7101a1394b2388070f4e2d948608a851d8256ac8f48e0d0ffe27d41709269033606749558e0b2c5a44948848e21296a4f0ca7c91f92c8e43048f4819b033a58b4adb88071c1a01b440687c30f4e139495594c31c924d0c747942f2b524cdc38392d2a3f32fd464c925921be4c8c97a933d244e4df45bd5259971e2e449739259041e498c8fc537dab6e20342729647100e1e9c06e90c10f8a195c36083e3245a14d4931937caa0353e4a80564781ba4304118806d2c8e341c0c68cd8ac8f200c91293db01e245447524d0780da08c47524cd9962e43045428cd9130a337c4fa91031a0e381c70896470ffe) (ReplayFast.packedGroup 6 0x200c03689f51c16383450387ff2036553c719961d251e3c0c520813b14b23a2c93e90a710122f8c78482e305be0bbc89250a7900e195c3d39465196a1ffc22590a7243a4ee41c9839123e251f498293a926ca4e7c7248605095a4bda98bc80b150a200c03689f51c16383450387ff2036553c7198daf296a5874595928f1e06290409d813d174608c498b880b00da200c9478f03196a1ffc9ca80f3273a48547519329036209941a090e70bf63f3440486c11eca0e8c22590a7243a3dec1c983911cda4ea46a9866519b54e56405880300da4a3c781813b027a32d49ca8b67210217ec0c6819b033a57c49368e7b246a48dc4048251068e3f5cb4f823f03d603246705081846201b4752531796f644146558fd7034e504477f8ea52a762c5c4c2824522a2500ca7d8f8b262e03bc064826929da420499e8f89261e415c8fb82d919aa39e27c4c24510163e241a38bf519f6389c5f0929b250242fa91bc6c107461e9c3ff844b0e9e170c85393b91ef63914a3e8e6ca72b2fd4542880300da27d47058e0d140e1ffc80d954f1c6636bca5a961d16564a3c5208ba325ce29649ca818d0336067458b94f92be2500c4c294fb1f16384c9488e6922e64cf46dc9393246e58ba9cacbf510162a14401806d13ea382c7068a070ffe406caa78e331b5e52d4b0e928f1e0604ec09e8ba325ce48449ca927d2626523478482e326222c5ca7c90df244e4cf46dc93931dd63ea48e1548d97ea2a14401806d13ea382c7068a070ffe406caa78e331b5e52d4b0e928f1e06290465a8ba325ce29644048be10f4a112c853921d07260e447d493a9291a49cc8df8d049f5327d47068a0721f14a3e03680e301ca4a3c0ca943ca51f3fd4542880313ea382c7068a070ffe406caa78e331b5e52d4b0e8b2b01c603946e08ba325ce2964947875f23ca3ea45bd91052336595458b880716ca1e9ca7c8eed24e217ec0cd915124da4d7452090f9220e384c99e8b831b724244028875f1f520e8c1a196c927024bac69684c71e99424684891372776499c6be5091ab9e1ffc8b8909117c64c543a7913b241249e2938c8031c1a4a3c8f2965516ca2a1403689f51c16281c3ff901b2a9e38cc6d794b52c3a2dec88294f91dda201cabc919b2a762c5c3af83a31fea2cac07180e51b822e8c752821f046a454c3628245048e3a144c285cd29f63e2c8839291267a525c6dc8b8324e2201c3ff86cb0e9e5724a408f62a4e32f8c938875f0ffe3ea41d18f7324f2131c1c986491c624824842859f0e961d5466952719dd645c4a6e80f304b20d0c9388e25215e47049308f91258e402c16d8fbd05ce3ad45f994709ec74824830528f81c603946e08803233659549478f630bf6066c8a8926d1b2a4d748ca8ef724ce202c760880314824d746ca8b65150a27d47058e0d140e1ffc80d954f1c6636bca5a961d220a53e45bd8eed100e1e9c58b8bf51fea2cac5d192e714b22614a7d91072942384c99e8b831b72449c9b18e432d9234b49fe88030ffe383450389f51c16406caa792e714b22c5c542898529f6384c5c18ba30e9e51f46be920924f24eecaa953fd97c650548058fbd1d6a527c60392831dd6573caca8b8e9def201c3d3910507461ffc03688092ada559c225874f0b8657248e68cbd229e3bdc9fe9337241259cc35a86b7072235dc827920f25fe54827b1c8032caa2d94542806d13ea382c7068a070ffe406caa78e331b5e52d4b0e910529f24a3c5bd8eed233654ec58b880b068e3fd45958ba31d4a087c7b18235048a2614a7d8f8b220e4a4499e94971b722e0cab38251288e03cc93891c123c1511e5b28ff51656441458b8e0d150a3e2c9489497140e27d470587ff2036553c6d794b529f2201c3d38bf517462964713939326f657248028eeb277625d45c794471b3e5352933d267240d5656a2391370d5a56529b1c8030ffe383450389f51c16406caa792e714b22c5c5428b65130a53ec7098daf296a53e45fa937b246f35f49dd5567a2a6201c3d388092ace1d3cae491bb200a52041e591a7246d4a3e5428e0d140e200c4fa8e0b0ffe406caa78daf296a4414b2a8b6529f2201c3d3919b074638ccb0e8b2b01c637047ff865728ca437c94793630bf645447cd935d1a5a1a5434c868523fe43247288dd51c914d8e4058251100e3ffc5b2806d2a76441458b8ff51746200c5428e0d1d4a087c122824703d626149b18f8b2522525ca75933d211a3d54713528f900659545b28a8513ea382c7068a070ffe406caa78e331b5e52d4b0e88071ffe4414a7c90df0cae1e9ca3286c1162e2fd41d18ff51656038c6e08ba310122f84947874f214e4c8c9489209292e3414a7595fb224e4cf4a0a900b1f7a3ad4a4f8c0725063bac89c93bb250a17ec8a88e6d1b2a51f2942c80300da38344fa8a8514b2281c8788a411af942368a988070cae1ffc3a790a70b8646ec904908d079651f2b2ac0e301ca01b4a089654a3c34b1c8f04dd3a8d64afaa3ecef728f93d8e029824700da3d8c0728dd3250a03c49ae9267810e499a9afd41126bd374e8cd915c9e6f20243d2806d0ffe3c0c1688cb521b2590c6b485b927513dee95892c31ef5404e95f90131e6e3f347c74cd399a6374a9e5d3cb27d5441e5bd91071706569cacf513f808e44fc8368cb51d21413e3ff87490992413a713ce271015))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6c94392790eca4ed28bbc80300a6052482992e70ffe15ec40387a7230e45dc0ce91511bb236549ae9207232a454c9a38ea6a2ef383497387ff090201b412383a30b26462c12888072abe15ec82f87a709da407410f8ddf23363c24aed917725e248246c885bd28d64fd475b8f0f23fe1a9424b957ea14f01b483e4cf7a3ca56cc4068cf7100e195c3d394651006202c1a392e709da01b470687ff20be15ecaaf90a71c9220241288dc30bf6066c0ce926d24d2052412380531c46414c1d191511bb232cc7cd935d1cd608943b291951a5a151c8a98695210d370e3ff848120be01b42c983a31d4a454c98284c724124bc4aae52699c92164c1d186c12c6239b43489269082933de036907ca63736bc80d8bf510162614a7d8ba323224c6c67b5427a29e509c6c650a78e9e15ec24088070b86195c3d3946500da35149bb90a71b861a5c838534da5864ac428a55b3a5ce01b47068fd72b661b142c983a3269a1d7c6fb8e850baa17349c68f7909021ffa9a6cb2b1c1a281c401934d2b66261482a8daf28764b9c406880b2d222c5c8868ff5222a50441188a5900da1ffc4fa905f27b6406cad294fb2d9e2e8cb2a8ea52806066c0ce915124da57944048be3286e4b746d089751c014a7e40593e3253d5796118806d10061ffc752819b033a49b4a0891510bf615ec82f880b07463f5c36292cd023e57947b08e4903d24a7e94f9140a69b08c4036934d26f23a929a6d2e7101a202c401806d1fae07bc0f881eb047e504411887ff1d4a17ec0cd819d22a2563c936934d1ec203244048141212a33829d9c5f92766469aac7c6c10746417c2bd848108963994ac752cd8ffe08c403692cd252d4b9e40187ff25ce20340798cb521fa202ca608fc31b1d32d6973880d150a3834503880313ea382c3ff901b2a9e36bca5a8e331656587465a9215130a2904a7d8f8b2a2e3a8c0c68b17252243bca7693792c82202aa76cb7b29da5304b20943110122f845d191c49d474b9c4068803196a48541d1806d1d463f3407987ff19ca3b44a608e2b03720d0c40490d91ed634942258f7b1dca5992a93d52722564c847824cb5996a201c072880325ce203407980e329e6202c3ff94c12af132d6072880325ce4a3e40680f31c5650447ad52e79c1a200c0368a0713ea382c3ff901b2a9e4b9c542928f1e0632d409e813b262e06549f78e1d1b26201c5b295791da63c245f982e905ee3cfc7c893eb27ba090ca20936b203a52045f1536b90060bdc781813d27de0ba479f936b20fa2c5a9b5ca8513ea382caa78e331b5e52d49b58a4117462964b5d90df25ea4cf4a7595bb282643e4a5050618ffe1b2c830921c9b273f0c98b4e1da62e0654401928f0ffe202c76996891012436470e956d100d38760ca82f100da3b4cb0f8e1d1b263cda98bc06d10064a3c7818a4102762e8c5428e0d140e27d470587ff2036553c6d794b525ce38cc52c8b2b2c3a4c5c3af8ff5224a201c5b292ad2af24fb42fd818d0336067458b94f92be249b4a0189851cf648d48f283a329f6052c9218e9716f65284a768e13212e4cf46dc8b832b9e45c412c96c903720d0c18c8cdb2a763eec93084f5258e47c416c90eb12ea0b9ca06952317e65854879911ca2e31e9c8b8939317c62fcc365844b0e0649529f6d317100601b43ff9125100e55e45b28ff5150a27d47058e0d140e406caa78e331b5e52d4b0e8b2b251e3c0c520813b196a2e8c9738a5927da479498b53ed96f6441475293ed162e53e48a99403212e43e476d94ed1c264cf46dc8b8329022f8cae7917101e63a8c12c81b9029655ec16955cf9dd6573c5c795951721520640387ff0d964874ae4948120c30e4c83051259fea383498b875f100601b43ff8a8513ea382c503901b2a9e38cc6d794b52c3a2cac9478a411746296489285fb031a066c0ce8b172be249b4a01898523ca0e8c91a94fb1f162dec9218e97294253b49488fd71fba578c8c0933d21de45cca918f132c2a4484a09871b277625d45f9964b21e6523c88e5125846201b47525317950a200c03689f51c16383450387ff2036553c7198daf296a5874595928f1e06290409d8ba310163fd498b880716ca44945bd9105068e2c5ca7c9403212e4f1c2fd819b033a57c49368e7b246a052c9b182652d9206e4873953b19b61e2c8e38fc905b20b9c93053c79006202c1a39105262e01b49478f0302761ffc75293ed278e03cc75182650372052c8739567063633729e3cba3224a441458b806d10064a3c7818a411c1a281c4fa8e0b0ffe406caa78a851b5e52d459594031d4a2dec7fa8e332c3a4c5c5b294f9212e201c3d38bf5101632d49739363278e4d546ef844b2b11449698b880716ca2fd44058a85100601b44fa8e0b1c1a281c3ff901b2a9e38cc6d794b52c3a4a3c7818a41196a2e8c9738a591ffe449490a8ea3130a3f34a7d8f8b22de437c74585fb031a2c5c91b8e1310122f8ca758ec126464cf4893941520163ef475a949f180e4a0c77591391afa4eea745d317100601b470687ff251e449478183a31d463f34405834104ca04ec09e8e8b1d76429c74b8d4f101236dc74993ed19c1449698b88071ffe2d94542880300da27d47058e0d140e1ffc80d954f1c6636bca5a961d251e29045d19125031a066c0ce94f92be2437c9b15125a62e2d945fa880b150a) (ReplayFast.packedGroup 6 0x201c3d38fef048e481ca3695a914824aac96f88071fea2c5c4fa8e0b0ffe406caa78b2b1e721d3c5f19499252243e46eb4fefa6be201c5d1880b248e507458b919b1d8209445fa8e0d140e27d43ff901b1c8a382caa78f41150a52d4885961d25ce203427289850b3653ec7f785fb19b6572432b8be3217629046eb4fef9fde38346e087ff25ce4b7c2cd880b248e50745428a0713ea406c72294b526be2d94a7c880717462cac58b940323363b041288bf51c16553c7a0910b2c3a2034272806d19ea585493c90df1cba17ec66d95c90cae4b8c7134fef9c1a37043ff92e725be26149af880717462a1450389f520363914a5a8b2b1016491ca0e8b1728063fd48cd8ec104a22fd4705954f1e82442cb0e880d00da3a9410f95a90d8a3e8c2fc85f71fde4a44a4c8be32b9248f27f7ca0713ea53ec5428e0b0ffe406caa78a411bad48f640393ad247a473272eccf50746166c4c2880d100e1e9c5d187ff203627d4752821f2b521b144ba93051cba57547f78cfaa6bf2e8c5428e0d140e27d43ff901b1c8a52d4595880b248e507458b94031fea466c07180e51b823b041288bf51c16553c7a0910b2c3a4b9c40684e5200601b49af925f19563f5c52b85fb130a1b142cd83a325be4f6c8c58cdb27d64a449f3917323c60e8c2cd8ff5101a139429b8f8d1d2a54f43bd8dab1e39478e7248eb90d16483e78e8cfb16ce57245f153af8ffe1d3c90493af241d3a561d1859b09ca14dc74a92b107ae478c84787bf227950768cd941c9c8b382caa7905b148249fa9a0c18d2681491e5fa8a8525ce20342728e0d140e27d470587ff2036553c7a0905b165620245f087a5248e17ec0c68b171fea1d3c703911521f25294a5a94031c8a32ac0d3823113ea38345038809248e063487c8b170bf620343d287ff08962a1497384e51c16406caa78b2b00da166c1d195e3174629049678dd72522538c5b395c9240a55b2a71cb17165627d470587ff2036553c82d897521f25294a5a94031fea4f9c4c28f411c0e4454404874f17c22fd440594e31d9e598ca72809f227d391640385c3174639144038a412556375c6829582a48f1ffc406924700da091c94e9566a48f2034404880b25ce01b42cd9247101a1ffcab380e301ca01b492f5247a48e069c9085247a0fa491aab3c06d20fa559c752551b87461d7ca8d94bd28dd4b9e97387ff2652200cad991f5100e5304abc51f5900647d40ce928ea3eb01b49ce52e78ffe4ca4ad9880325ce47d440390012af147d603691f4a5cf383499487ff1dba56cc97396cb09da120440180f300da3c643af905f202a36348f593a309da1ffc2bd88090f4a1b2c6b451eb900e1e9cb6483cb23d6419c6938e49068635ac2c990eb0bf650ba6b5c75f07463b446b59012a653200cad9880b04ca03cc3ff93291df2065417890fd1e4a46a4b0f91052002559c7d64ef9ab66200c40580f304ca3be468d510580da38f277cd32910164b9c77c9105031a45dcae18808a20b3be4994880b220a45dc8c695b2a20b4b9c40495c399d2570a77cd5b32652201c97384ed1006202c1a080f31df21ffc2bd848104ca01b41d191050bf606340cd819d20be461cae18e4303724bec0cd80e324a254a46ca919529954bee97d8e65237e574c9248e49232a434494f940ea20b0e8c3ff92e70b264ca424088032b66202c1a0826501e601b476881b9220a3a94873956724fa06e43ff8e0d220a01b475295671c86202c1a080f3100e3be4b648ed10b260e8ca90918721ce454c2bd848104ca0394071812921da574473091951a7e503c99d817d2ab539863ff843f1cc24ef425692bf28d63a12876c3a30b265b24276857b09024e346c6841521da0f2c7c793b71d3149f693e8ebb04ee369c74252fba5f610fc9f98e9cab87201c3ff857b1012112cae1956ca65356cc973880310164ca44048ffb04ca5792ad9d5b31006400497387ff0af62034b678809089655b467495c2ad9f56cc7e18806ab674b9c40695b3100e5b3c85392ad19ee2dec3d38b651c1a1ffc4fa905f1dba50ec40687ff1dba15ec40387a709da1b2c8308ce92b924d2c6938d8d0ace434aa1dcbe3287612043af880d230e528c65f87110e323bc2a1dd43b07463b742408807255a1d7c3d384ed0b26461c9c68e59197e47ac1e593590826419c6b595b0a8772cac7fa8b17140e50ec705901b2a9e36bc8869115101a557c76e848117461d7c4c28593074636b47189187257a53ec72c918b1fe632fc8c893592b1a53e477e52479c1a0e8c40385c30f4e01b493e8ea5248e46ec22491d3207243646a88d4724c946ee8a983a3100e170c3d3806d237606f432e865f043e509c36285f91cba3af28ddd153100e170c3d391bb2a3e0f2c9d956cf99ee202c8538b7b101a56cc4038b6525ce3834b678b2b214e3fd458b8e0d140e50ec4fa8e0b0ffe406caa78daf221a4454973857b20be202c67b8b7b101a56cc40387a716ca13b452c88032b9235142258975072643e493c919129165634a7c92272726052402990532b1245447a4935cab1301b4ac48ea4a727406c5fa8b7b14b2200c4c28ba3267a44849c98eeb1706525c9488e011b42502c65d56cf901245dc4048b2b1fea2c5c503943b13ea382c3ff901b2a9e36bc8869115101a557c240905f14b226142c993db29f65b3ca0194f9212e)) (q (ReplayFast.packedGroup 6 0x56a43628fa30746461c9b091a72b0238d4a2a845d1e46364478790c323f61a9476151d589be4aaa908c06d1016466c19f81b90ffe4b9c7068e452906099490891d5195617ec0cd819d2c821b14a2b917d101139168cd880b04ca2fd47068a0713ea382c3ff901b2a9e3d0459592e7200601b45428e45296a442cb0e9679037253bcb2092412cbe290452b9517174658dc9ce907d130a201c5b28b1729f253ec7fa92912942525c7fb9413277644e475f933d1b72549cae793cf1dd5549ea5f9526acf3466c405826525ce01b427281b92cf2201cb648dc121e254d42fd94631c8d37067068a0713ea1ffc80d8e45150a52d4595806d101637048cd967920fa2c5ca0181b92a762e8c97384e5100e1e9cb648a41067e09945fa8e0b2a9e26142cd83a329f6336c6eb85fb0bf217dcace8de325223a94ab38ebb1da20b7c12295a91d823a5c742923d08ae1174749946b24de2f8c8d38e0329fe47dc1e593a71e06419c671868516f559e68cd8dc110160cfc0dc92e709ca09943ff806d273a17ec0cd819d2cf23f2cb30859b19ca3d9466d87891ad137068cd81b925ce139440582650ffe01b47068dc101c6457440396c92a6a4b7c036919b100e5b243d381b925ce139413287ff1c1a166c1d1918b19b617ec2fc8de31d4a559c76895a92a4238d46c885bd28d6387c7878f2323fe42fc1e586a52aba469ca2a8e51208a10fca6c5535a1e2536ca9a85fb009e03f466d90751f9a021c8184e358ffe131c71a9208a2bb038c0728dc1233606e497384e5101609943ff806d046245742cd83a32bc64e746ee95f70bf6066c0218cdb2cf21ddc3c488091ad24b3cae393aea2bb08c40dc915d03363c528cdc7ff25ce3834817806d20fa3fd45958b171c1a281c4fa8e0b0ffe406caa78f412336416c834910d222a20348af880716ca2e8c40592e7248e520c2409003231e2024128965924f248b45bd958d1c4e4cf491394f92a8a43e452091d0a45b201c3d3865728ca1b049165659acb21ffa8afd247101a4b9c8af8e0d140e27d470587ff2036553c82d8cab130a53eca5292e72006202c8cd806d04623a944069247290641f47eb86c50bf645f4ad28a0713ea53ec70587ff2036553c52091d0ab4b5514ad2806d0ffe491c655918704623a942fd81a71fae202c9738e0d2906203427287c5206e475c0ed81eb2b1e159c404916b1d8a465402191511b2e4e348aa8f2b217e4502ad2cb7b1dfe2e8c7fa8b2b162e3d04886911528064464713933d244e53e45b395a50902163c1d1918b2abe1e9c24084e52ae21ad433b9228a2bf1f54861517d8ffe461c1d1857b0b1e13949ea844b0f4a1d3c6d4934d22fa17248af5659a65e5964904519ba48e20343ff806d01c6466c80b88070f4e4f249a982472a8256a498492f91b2a4654ae891871d4d4f2640687ff248e01b483e8e0d25ce405c403955f16ca3fd458b8ba32906120450389f51c16406caa78f4120b62cac8018985230e53eca52910d222a40dc5bd918f279232fc880845d0eca3b64ac68e27267a489ca7c9545148247429e4ce0d25ce203492387ff290601b483e858f202e201c8c78809206e2dec7fa8b2b162e281c4fa8e0b2036553c7a0905b130a53eca52910d222a557c3d38b651746120480193c9250e5634713933d244e53e4aa28a4123a1463e3ff91870f4e15ec9ea844b0e9e5724abb917d26c2463a81bd1d70ace40da80bc06d0252202c80b919b024a04ac07180e50ffe15ec1188fd724be4b3416682cf22a220240218f11212a07a40f690632616424a923d2e71c1a1ffc8178e0d140e27d43ff901b1c8a382caa78f41150a52d4885961d16564b9c801806d10162fd49238251283a4d0458b8ff528062e8c9af8cab2a82201c5b294f92bb60674af88a4114ae47bc9f592911fee525c9bd942d2775576e3ff880d1016491ca0e935f2bb632ac40387a725ce139495555db84a24d047068cab100e091c973806d1d76576c6ef901d100e1e9c272859b07463a5c22b845d1e72469c1ee83cb2056387c9f08407257e36442ff95f4a6bf2e8c5428e0d140e27d43ff901b1c8a52d4595924710160944a0e9341162e500c7fa8ec117ea382caa78f4122165874973880d09ca400c03689850b3653ec9af905126be383450389f5130a53ec973859b17462a143ff901b1c8a52d4595924710160944a0e9341162e500c7fa8ec117ea382caa78f412216587440684e500da069c90895e30bf6336c5208dd725224f9c8b98cff241d41464038b650f4e53e482885fb033606745208dd725223fdca4c949717c64decae493bb12ea336ca0990e103763764a508a571e063a7493180b91b41414640688070f4e0e8c2cd8ba31fea2c5c3ff901b13ea2cac5038ebb1d4a576c74b95a908ae117479c85f90bee469c65f923d07962f8c4ba8e1f293253fc8284cff89ca1f1434583e31d7233fc724535fa5ce1ffc406853726be4b9c29b96151c1a0e8c2cd898517462a1450389f50ffe406c72294b51656491c4058251283a4d0458b94031d822fd4705954f1e82442cb0e880d09ca01b4af192b112ea290496793872baa43843d28b671e522f8c702535f900e0f349c3541d9016491c7608bf51c1a281c4fa87ff20363914705954f1e822a14a5a910b2c3a4b9c40684e5165601b46e0919b283a2c5ca018ba326be) (ReplayFast.packedGroup 6 0x4e72863d0c71019445e6e491169fdb37247f64e599cb22032a81cdc92a0542e66e490b8a60b4c144064eb39b923acaa1acdc9286951766e4945ca2b7456c40653d5a7aa203264acdc9192938fe6e48e3ead4b3724b524f6b9b923daa76bcdc91dad5a566e49694aceb59d440655c9ab922032773cdc91dcd557eaaf880cab33566440652ada55a2032a77cdc929dd510ea21880ca8373724a0d53ada75a20329f0d3e110194ae695c880c997f32fc4064ea79d4e2032688cd1110193b7676e880ca96f197c4064e438cba20327f5c7a51019359e3ea880c9b9337246b388049b93359c6e488030b1e20047f591450ffd3fae7f587fd10024f746b38dc910062024721858f0f0a1ffc8ad94b727193fae3ff8d67100a12046e488030b1e1ff49d693dd1fd6323c9c68e430e9e16e49b84c8fa2b620029b8d371100137266e487fe991b323464791129b93359c6e4880b100a5b2c2c9915b1001444e0ce91129cdf39bc5038a8321f2375a6e4cdc90ffa0654a544feb8daa20147f586d3271937263fe8dc9100a20042768c911c7a456440387a70ffe12048a2857b0f0a35a47218eff1b9220043fe8c910ffe45143c2880509da456440387a70af635a4721848120be5b240dc8e3d264a41f412396b528da51a49248e65087e4e3277fc3ff271a3bfc6cb843f2ba246fc9de9195095a4afca9485bd256206e4a0b52b1900a164c1d196c9037220043d3915b1efe3a14958963f22a6374a8acc7fd100237244028e3d264a0d048ac96c31012365c1fe83ff271a453c2dc96430ffd38f64008c911b92201427691b90ffd32466e4859310093fae3c2878b1fd5322e3fe8c8b1922019c71e52b1a56234a47c0963f21153bfe4028593228a50ac3c2935b271944667fa8b2b162e2deca019119212e3bfc9934d679002466c3fe4d6f9ade359c81c51dfa3be46b26e4c7fd233620028eec6c12a4247747425345901a1e8c65f9344a18343043fe5221834e4882881d103140e406c6e454b38ffa52cc8cd8800a88b51149224e4596563912ac6cb1715063d04703905b10123b045f1927f296a4da4ac69323224e44bc75a90fb2016505499e92272d76375c4fa90f89c8b2c5c88a8e44a797202c4048ec117c62fd458b93692b1a4c8c893912f1d6a43ec8059415267a489ca7c96bb2c2e4f2aa59ca410f861ff440090c1140e4e94a598ff5100a163c54192e70f8a2dec5fa87bf0f762e8c3ff96b122b6406ca4184810fa61dec3b78779264a52dc83e8b171c0e4b0459591152d56069c77f823119563f5c9c589850d8a25d41d1923f2c0e462c93f92b5281252d45b38db31c5a3b82b55c7c30ffa20047fa8a412182281ca598a830f8a1ffcb5888050b1e456c992907d162e381ca4184810ef61dbc3bc92c1165644543e9901b17464b9c5bd8bf50f7e201c5b2956f250e27d4b5552b5a9063924240858f07464e348c585b7256a491466992bf1b463e82b55cb2b162e4e945418e6f24fe52d4770929121f2375a960c7c30ffa200483e90c110162274960817f2d56090c1788195100e4074955956f04a2467caae923b1b6e18bc3188e96a5934b2458b52e78ffa1df440087ff23365ac2860d19b21822012a7bd4f7292e4b9a9ced39d23565a126a2c7ff0726351264bc7ff13ea382c8ce901b140e2a0c87c9596a2b309648ac939ca9bb2f844048b2b22de489c99e9291292e2e0c77594dd2d72445c64b8eb49c5f301460187431c5d4b9e8b98e6925cd3b0e3ff93bd1d861aaca004e2f8e9e38bc1c98d04aaef1ec4abb4db9ad764a449139497267a2e0c7758db8ad8f5b1cb594db99b7252fc6fd8e0ca5cf4c8c99e9127282a383688b900b1b0e3ad2b59d2912d653dfe8cd8805090215ecacc8220a6cf49e49b38f7ea477482491d519b8ffe466c70692e727ba2032706c7ff233638349ee880ca5cf4b9c7208f1b1012466c80094c29c1b466c9ee92e71c1a390467e919b1f86201c3d381952a8e1f0c272859b0486118c036918320862024790919b032a01b407280e328793c867908e97203a0e5c1ce8d9128f2392a720d19b1c1a39048cd819510160bc4b0f806d2d123c24072943cad13202cb4490d92ada1ffa720c2431f86065440582f12c3e01b44068e410372486c132833f1e4a3da46608fe71bca513411590bd19ae034413c82351f5d55b6404919b1f8655b44035689a3360654178961f00da5a24072943ca99f201c26f875f08c61f1c2eb94cf1dc6594485b95150a6614e475c9687290a1aec35f86870e6651d47d08e389efb201c1e6869b1ef955de225857b2aed48462fd8ea49c8b4a44770cff52b1a53e49138ee0a3374b9c70687ff205e466c3ff92e700da383440582651c8a137c2c784810af6520c19f9211100e5904908880700da41f4405919b067e06e43ff92e71c1a3914a41848104ca1e9c8ea8e492ace17ec0cd966101c6559c8a88d951c8a04ac908880700da466c0dc87ff25ce3834a41857b0b1e137c8c791871012390ca338d8d0efe117421f8ff11e9241d2b30c19d2cc2596492495a921a25ad411293e322fa49344048fe923ce0b62b20d4ef2c825a94b1b812b1dd23aec1688f65201259643629101217e0e8c8c38d910b9236a2ab3d2e70ffe466c4058e452422201c3d391d52d9201b483e955f1c1a520c2bd84810b1e09947528ee92ace))) (q (q (ReplayFast.packedGroup 6 0x35143ff92111b9220147039449100e5314aaf8d6721ee10fc8d3844b17c6419c8608a0713ea382c8ce8f411506406c82d9529294a52d49e1857b0902417c5b28ff5165638dc69b8e492c4a3d5c6e488051c0e5124b1290c120be34dc7248be3140e1ffc4fa8e0b233a3d04541901b20b654a4a5294b5278612049088b65100e3fd45958ba31b220e6c9048619162e53e4a01951725223ffc65994971fee1d7ca7595e29b233724402905f1a6e39246c88d6308163ae27abd16f1eae387c753940107420e447b38ba32a2e185c7ff8cb3162e437c3af92229c6f430490888070ffe3724402905f1c0e557c6b394c520ce38dc5bd8d452ade2a0c50389f51c1646747a0901b20b654a4a5294b527ca15ec2408b650ffa53f467692ad1d4e1ad45d18ec30896545ca3f8c972006163c94393caa9fb35148d387ff1b92477c4025223a5224c8ca4b922326ad58966e488050ffe15ec64b84072c4943de8338dc9100a1ffc2bd848120be201c73285151d861ad487b4e379c6e54c41cd864929f9351690888071c0e531483387ff1ace3724402955f0af612046a290970b1e162464b8e5b2a2d425e7038dc9100a1ffca2483fd2371545e9088b651b922a0c86087ff13ea382c8ce901b140e416c4028e072a525294a5a916f1656545c5d18be30ffa359c7a093c3100e557c82f8ff516f651fc84b8b1726465b1c948933d292e164c5f1880509024d5c3af93672a31359e6e488051ace16548a24d45a422201ca6290671b922a0c8608a070ffe27d4705919d1e82406c82d88052a525294a5a93e52abe15ec240905f16ca3fd46a2844b288649e471b8ba32a661ad4aa78b7b1d8639145fa8d85101955be40394c51b922014a2487ff0af61204404956f19d2170cae4874f089657ac1e58cbd0a2a35bc69c9510ad6b099412c95791015381e70387fd00c2372440290c10ffe120482f9211100e5ad487881b928fe17ecb4a88030b1e137c6ed84c7249255dc695880904b23e7c9a14e078ffa01845d190c1140e1ffc4fa8e0b233a416c7a08dc9100a15ec80d905f24222d944038a831fea2cacb5a90f128fe17ec58b8e07222a5504b4a88032866118ca5a880b17ea43e4a7c95d7261a20245f18ec11b9d55067fa8b2b1b922a0c86087ff13ea382c8ce8f410ffa51fc58b8e07222a0184878819d0bf655040dc9211100e5ad4a6d8ba320b6201482f8b651ffe545440582651dce3acc71f95ff1eca200ca1992911efa52d4a4b8be3221e53ac86f95e2aa2b17ec3af85d72a2a48444038e37299e540c64a8809232a5142a67d2111b922014401858f299d3df690888071b9220143fe85c31efa392431386250e8e1d34a9587652a2638e48028d151a26368c7e855138d161a2475c552ba4223df4a9595130d1238e2775d291292e2e0c7759121297e36e48959321298e43eab4ac7fd00c243c40ce95410372201ca81834323565a547b590d91f921ffaa6ed21116ca3fd45958db91d825372aa7d0c1140e43e46e48a83100a4d84acb545da2424d5aa82d2272a09578e9919505a67a4d5a908cdc9100a1ffc240857b2422541440195e328ba372440287ff0af64844a249696abc7372440287ff0af64844af18b2b1b922a0c4fa8e0b2182281c3ff901b2a9e2014240857b242254148b294b5101243e4acb951717c23fd471991150ffa2e8c0d88c8d1dae09947ad880b17e6322cabc8f51162e53da76bc7ff242206c46e488050af646dcb4b55e3a8925a5aa7bd29129ed48466e48805264a1ff490887ff03622e8c8608a0713ea382c80d954f1e82384487c94a5150652d49e1857b09023fd459583ff07fa221c1d195e32402202c5fa8ed710122f84225939d1c364e444018a57162e400ca45940314824fac76d929128264f9c9dd91732c964c8c734933d282a5ae487d8fed1956402c7b2934d1c5d484686087ff1b92201499284810ffa0ffc1fe8887074608c4af19201101632ac90893a51b922014a2487ff0af6120482f8feb0e9e112caf5934d26ee39242df8d651d714d5e5f1880910162fd47609356a74b2cac6e48a83274a29048608a0713ea382c3ff901b2a9e49fca5a880521f2375ca8b932510123b0490f848117c63fd43fe83ff07fa221c1d18ba32bc648045fa8d3d1b9220141fe90c10746221c1ff87ff09021ff499295e324022fd4118897516562a0c9d28a41140e27d4705901b2a9e49fca5a90f91bae545c40482511d82487c2bd905f17c63ccc794949d21c232ac4c24d3da0fa2c5c69e8dcea93b4c944cd83a31332585421692111cd93ca65d18ff50ffa2cac794949d22364c8c89390fb2016505499e8e692b9a52baa94c9f521f153de4038b6729ed373e5958b1722325b1c9918dcea6af449c9ab4dcfa24e373a9abd35721f5373e6e790fa9ad320046b487fe992b3254a9487fca36f46dc8cd4c979b92430464b519b8ffa466c40250fba1f6445c8974f7f8ffa3dfc40654279012509c4065699ad321ff2a15cdc9285555666e495589b0f43646c3556faade20328adcdc922b545166e49145101954166e49504a37337248dc4c8f83721ff4992806d191e1ffaaacc8050af6556287dd0fb1d69323e402859122b620026c3cfe905b537268cd87fca74b29049d250fba1f637246c354b3a9662032a6ecdc929b936e66e48db8a9ef3724a7b539d9b92) (ReplayFast.packedGroup 6 0x41926fbd0c110014f76405880127ba37da704c9f51c114a1e2408804a4f348843fe52ada7ba4ab2ab7d3dd2add4d169ee9344a9674f74a594f7fa7ba3dfa8add3dd22b559d69ee9674aabf4f74aaf53ada7ba4eb276ed3dd1db939d69ee8e74a907520c93c92870eca4cba87cc9f51c121ffc87c880120064fac80d948a9bc3202c4048be31bc24c8c58b8f4726ad4f763fe880127ba4302832d0651015442e885936925924f0ab5dd6bb21bd43068608a071c0e261482a8f411bf237244028593074648445b2880715063fd43fe8b2b1746461c2fd85f90bee4fdc7f487ff13ea417c80d84810af646e474b93b5285610fca7d94a5264a117493c961b1a7e565ca5a93c310062fd48b790df19be06e4b5a8ed120fa54bc742934d1a8235a458b93190b962dec6dc4cdf9b92201486087ff0902381c2c991870bf217dca15961b17ea2a0c4c2905519be3fa41d18e9708ba38cc50389f529f637e480d94a5296a565c82f9211100e4ed493c8ba316ca3fd4a6294271c8a2dec99991dca84f180430486070ffa08cc2fb85f90bf643046e488050b260e8c403942727c206f4a5b8cbf0442464c72c8f752d32200a9f0c5f90bee181c3048601284e201c8608dc9100a164c1d187fd27c20f2c8c98e59234e202c6cb8f971de5509e4038809284e52dc1e591cc9fd343043af8bf51016461c3168fe90bee372440285f927ee22a42fd8ba3140e381c4c290551e8237e42c983a324222d944038a831fea1ff459587ff13ea417c80d84810af646e4a1594fb294a4c9421f94b5278641f475293bd1cca53e458b9153095a49e49ad90df21b2361c7ec93051dd20cfc0dc8a41218a5a9488192c31eca4a44a4b9253267a4484775935716f642e47d381eb20c54c163ff8dc9100a430482f88070af6120421f8e6524f2281c4c2905520362fd44058b65260a34445bd8a412b1937de6e48805218237dc95690c726c254228c3d0c11b9220142c983a32422201c3ff84810af6461ca3296b5037246dcb4b932507fa3e649bf95792402200c76891ab28353e665d1921116ca43045038e07130a41547a08dc915061ffc80d8df913ea53eca5294b52786201482f88070af612047cc8e6524f21ff4a3296b5037246dcb4b932520fa53e486f92271b9220142c983a32422201c3608e6d25864312913cb7b244e4cf48908b1710162fd45208dd729b9519670390c11b92201482f87ff0af612047cc8e6528ca2dec90888070746164c8c3915b07fa39645fa87fd2b3249e45418a07130a41547a0901b1bf227d4a7d94a5296a4f949e18ba316ca3fd483e94f921be4e34908880721820e8c6e488050b261ffc8c3848122b60ff472c8d672abe5314a24905f0af6399493c93bd098a2a0c503898520aa3d0480d8df913ea53eca5294b527ca462c5b285b71c8643dca2283cd0cea59ec7d092bf0b924ae4b18909b16f635e453793caa71b4e347229227192e4cf49ea945ca8cb484440394c507461b0499994651cd93e668608a071c0e261482a8f411b922a0c3ff901b1bf227d4a7d94a5296a4f0c40291870902417c5d1859324222d9440387fd089610fc4048be328563e6499291e516f641f4a7c91192646541470391e51b922a0c860898520aa1ffc80d8a071bf227d4a7d94a5296a3d049e187fd100a3e64992907d22322dec4ba9211100e461c21f942b0b6e33c4225905f03723e7c6ad8e492422201c3ff96b517c62e8c9918b651b922a0c8608e07130a415480d8a071bf227d4a7d94a5296a1ff483e94f9162e20148c3848120be164c1d18ff5165633d4b0a92792baa489c99e8eeb26ae2fccb53920129de46ac7684e499c924efa7cfd211100e381c8f287ff2d6a06e47cf8b651b922a0c860898520aa406c5038df913ea53eca5294b50ffa20147cc932520fa53e48c3843f285616dc2258be310123d049e1905f1746164ca2286b921a23a94a8d950310162fd476095d71b9d5416aaf8d67255a4a1ca824f9fa36e37244028f650a0e54bc7cf8eb32b9547963ff8dc9100a461c21f942b0896202482f85930746484440385d323ca1b04714963110163924a908f65298a06e4a1a4f99889620246e488050902164c8ad91b92ab23e64a0d8802a85737244028593271a50aa703d211100e372440287fd0ffe381c6a281bd1c8652dc9038247106651b4acd843f23bd566e3fe9211100e381c6a281bd240e20cc123946d22a61ffcacd94c51b922014a24857b0902417c73291bf2491351690888070ffe35141e68dc9100a15ec2408d8d087e4ef495f85bd1c0e359caaf94c520be1ff40308e0b2a623ae42fd824727e93ae66e4880520be484440387ff0af612046c6843f1a8a0f349de92bf1c92172c3608eb89c172e8c8608dc9100a417c90888070ffe15ec2408d8d087e399493c8e071dba2fd45418a0713ea382c8ce8f412036416ca9494a5296a4f945b28ff50ffa2dec71b947f1c8a4f5464b4d8d9b9220143ff91872422201c6a283cb234e3724402905f079a1ffc703857b090236349568d37218237246a287ff203627d42258a411cde419ca8b4d37a77a399495f92790b924ae48338e379746372454190c1140e1ffc4fa8e0b233a3d0480d905b1c0e54a4a5294b527ca48445b287fd16f651fca8b93cb2006325a833d2111b922014403905f079a39242e996309a8b)) (q (ReplayFast.packedGroup 2 0x200c24094b31cea4a1c9d693452ab220029a2c3ff07fa4d12943c7fd10064a1c9ee907d264a556440053dd900e200c9ee87fd100a201caaf8b17250e20245b28a5721fe3edc401859117462a0ca598e091bee38440ca8cc905e235fc0bf9433140e40bca418c8f21f252d488596bb1bc22decb3a81e31b6e) (q (ReplayFast.packedGroup 1 0x3dfe3ff8f7f100e2004956859322b63b741ff942a9eff20043fe82310b2606540d38f7ea96752cc6e48800a9671ffca59927921822002a59c807100a) (ReplayFast.packedGroup 0 0x200486094b3244255bc4005221a4421ff2a59d4b32c2e3dfc4028dc91001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400a000000080009000000004000800088000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400a000000080009000000004000800088000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400a000000080009000000004000800088000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 91, 107, 122, 156, 159, 175, 205, 207, 218, 234] 0x4000400a000000080009000000004000800088000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
