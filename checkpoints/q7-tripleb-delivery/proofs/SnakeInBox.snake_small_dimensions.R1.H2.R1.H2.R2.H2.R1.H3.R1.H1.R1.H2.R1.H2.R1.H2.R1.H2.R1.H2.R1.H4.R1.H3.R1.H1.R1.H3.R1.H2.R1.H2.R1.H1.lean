import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1121ef)) (.fork (leaf 0xda1a432825) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1288a0)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17a2ec5a8b3)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11762726c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x12620c09803)) (.fork (leaf 0xde1ac3384f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xffdf83ee)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xca58d240)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x134e624c2)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21a433829) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x12c828)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xba56d236)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x126645274)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xde1ac1782b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10c611266)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd9dac248)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x14167b284)) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 22 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xeb5cf252)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xb255d2b8)) (leaf 0x10d18f)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11ee36270)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xbe15c0f817)) (.fork (leaf 0x105175) (leaf 0x1508f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x105e04262)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd259d338)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13ae6e280)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x4f01e)) (.fork (leaf 0x1d61ac3182b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xfadee25c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xc357f23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13d84a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xd219c32863)) (.fork (leaf 0x12622c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11161b434)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdfdb836e)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x146685286)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 5 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe7dc8250)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be36c6b8d3)) (leaf 0x3183304e09011a2284200c)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xba1340e80d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x102dfe3fa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xce595242)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d61b435863) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12d8aa)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xbf57723a)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12a64d276)) (leaf 0x1e639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xea1942a845)) (.fork (leaf 0x1021f43d875) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x134838)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xdcdb2362)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1438d6)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xeedd63aa)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb6565234)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xc214427849) (leaf 0x122e3e272)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10960b414)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xd5da4346)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13d673282)) (leaf 0x1de3b4758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x79072)) (.fork (leaf 0xda1ac2682d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12f82e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc6d8623e)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x132e5e27c)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3345688d)) (.fork (leaf 0x1922a444809) (leaf 0x2bd))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x114621440)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe2dbe24e)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x14968b288)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 17 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 1 6 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 14 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023c4778b1)) (.fork (leaf 0xea1b432825) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x720dc19827) (leaf 0xe6dc6250)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c668cb)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x118e2a26c)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1322240c809)) (.fork (leaf 0xde19c2782f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc611421803) (leaf 0x101dfc260)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x121812)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10ea1b)) (.fork (leaf 0x1d21a432849) (leaf 0x14a864))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xf4de2258)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xbd5732e4)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x128649276)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10d613424)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdbdb035e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x14267d284)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 15 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 3 6 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xed5d3254)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb4561234)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1398c2)) (leaf 0x1141df)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xfe1dc33857) (leaf 0x151872))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x107607262)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xd45a1246)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13be70280)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x5d03a)) (.fork (leaf 0xe21b43582d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xfbdf03de)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc4d82302)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023f44087d)) (.fork (leaf 0x18624c41803) (leaf 0x2b5))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11361f26a)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe0dba372)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x147e88288)) (leaf 0x1da3ac5686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 32 1 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 5 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x15069928c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe95cb252)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc738e3)) (leaf 0x31c3385709e11e2284300e)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x138840)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xde13c1780f)) (.fork (leaf 0xf21d432855) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x103e003fe)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x122894)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1408d0)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x85)) (.fork (leaf 0x1d61ec3786b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf8dea25a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc157b2f4)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c651278)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0xa213c2684b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xb613425843) (leaf 0x110619430)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdedb624c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x145683286)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 23 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 13 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23dc798e7)) (.fork (leaf 0xd219c32849) (leaf 0x149862))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf0dda256)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb8569236)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x124e42274)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xde19c17827)) (.fork (leaf 0x1021e43b859) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x10a60d418)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xd7da8248)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13ee76282)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x640a813024043084)) (.fork (leaf 0xda1942682d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc8589310)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x133e604be)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da394568a5)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x115623444)) (leaf 0x1be36c6585b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xe3dc037e)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xea19431825) (leaf 0x14585a)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 2 3 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 11 3 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 14 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023c4778ed)) (.fork (leaf 0xd219422825) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xe65c5250)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da394668c5)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18620c21803)) (.fork (leaf 0xde1ac2782f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x130830)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xcb58f240)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13666527e)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x112a23)) (.fork (leaf 0x1d21a433849) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf3de0258)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xbc5712e0)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13b846)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1622b41882d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10ce12422)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdb5af24a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x141e7c284)) (leaf 0x1d638c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce19c31827) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x12a8a4)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb355f2bc)) (leaf 0x11318f)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11fe38270)) (leaf 0x1be36c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xee15c1b817)) (.fork (leaf 0xf21dc33837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x106605262)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x123816)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13b66f280)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x5702e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xfb5ef3dc)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc3d802fe)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12f65727a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2023c440871)) (.fork (leaf 0x18622c41803) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13583a)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xe05b9370)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x144858)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x390360680ca18822024) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x129822)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac728e3)) (leaf 0x10f18d)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11be3026e)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xda1341680d)) (.fork (leaf 0x1021c437869) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xcf597242)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1386694d0)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xde1ac3184b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf7de825a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xc05792f0)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xea15422815) (leaf 0x13c8c8)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xde19c27847)) (.fork (leaf 0x1021f43a86d) (leaf 0x15687c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10fe18268)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x12681c)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xce19431823) (leaf 0x144e82286)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(prev h 4 5 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xe21a433865) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x12b8a6)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11b806)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a844)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x15a29416825)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1528f4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x109e0c416)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x124818)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13de744e6)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x610a212422843084)) (.fork (leaf 0xe21b43284d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xfe5f525e)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc758730c)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13365f4bc)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3544e895)) (.fork (leaf 0x15623c45883) (leaf 0x63e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x114e22442)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe35bf24e)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xda19431845) (leaf 0x149e8c288)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(finish h)⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 14 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca1d432825) (leaf 0x14685c))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0xe75c7250)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba36c6a8d3)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0xde14427847) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x19222424809)) (.fork (leaf 0x1de1bc3382f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1025fd3f8)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xcd593242)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1376674cc)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xde1b435863) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf5de4258)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x11d80a)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12964b276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xba15426845)) (.fork (leaf 0x102a03) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10de14426)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdc5b1360)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x142e7e284)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 23 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee5d5254)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb5563234)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x121e3c272)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf616c1d81b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xae12423843) (leaf 0x108e0a264)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xd55a3246)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x141852)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x72064)) (.fork (leaf 0xda1ac3282d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xfcdf225c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11f88e)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15224444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x113e2043e)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12789e)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xd219431845) (leaf 0x148689510)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 1 4 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce1a433863) (leaf 0x14785e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea5cd252)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb155b2b4)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11de34270)) (leaf 0x10e1dd)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea1d432855) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1318b2)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd159b244)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13a66d280)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x87)) (.fork (leaf 0x1d61ec35863) (leaf 0x14b866))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12e82c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x11e88c)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12d653278)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb215c2a853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15787e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x110e1a432)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdf5b736c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x145e84286)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 0 3 (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 31 3 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 13 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d21a433865) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf1ddc256)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb956b236)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xae15429843) (leaf 0x125643484)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x620bc1682b)) (.fork (leaf 0x1021e434839) (leaf 0x1538f6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x10ae0e41a)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xd8daa248)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1428d4)) (leaf 0x1de3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da1b42682d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xff5f73ec)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x120890)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1346614c0)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17a2ec568ab)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1368bc)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe45c1380)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x14be9028a)) (leaf 0x3dc3f8780ef1cc3385706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 2 5 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 22 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 14 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 44 4 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x114a27)) (.fork (leaf 0xea1a432825) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe5dc4250)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc5a8b3)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11762744c)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14620c11803)) (.fork (leaf 0xde1ac3382f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1005f93f0)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xcad8e240)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13f8ce)) (leaf 0x1ee39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xf21a433849) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12c8a8)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xbbd702de)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xb615429843) (leaf 0x126e46274)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xf61ac1d82b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x154878))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10ce12266)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12589a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x14167b4f4)) (leaf 0x1d638c6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 15 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 22 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 7 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce19c31847) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x12a824)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb2d5e2ba)) (leaf 0x11018f)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11f637270)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x13e25c0f817)) (.fork (leaf 0xf21dc33857) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x105e04406)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xd2d9e33a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x5602c)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xfb5ef25c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xc357f2fc)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13d8ca)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xda1ac32863)) (.fork (leaf 0x14622c41803) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x111e1c436)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe05b924c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x146685508)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe7dc838e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x10e18d)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x13a2340e80d)) (.fork (leaf 0x108a0f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1035ff260)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xced96242)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13866927e)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d61ec3686b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xbfd782ee)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13c848)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xbe15c27847)) (.fork (leaf 0x1021f43d86d) (leaf 0x185703604))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1348b8)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xdd5b324a)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0xce19431843) (leaf 0x144681286)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(bitC h 5 1 0 (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 12 7 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x12b826)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb6d66234)) (leaf 0x16625449883)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12363f272)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xda19416825)) (.fork (leaf 0x1ee1dc33837) (leaf 0x152874))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x109e0c264)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xd65a5348)) (leaf 0x1141a1)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13de74282)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2102202402803004)) (.fork (leaf 0x1da1b43584d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12f8ae)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc758723e)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13365f27c)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2d44e895)) (.fork (leaf 0x11e23445883) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x114e2226a)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe2dbe37a)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x14968b514)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 1 7 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 6 5 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 14 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023c4768e9)) (.fork (leaf 0xda19422825) (leaf 0x14d693524))) (.fork (.fork (leaf 0x720dc19817) (leaf 0xe6dc638a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1da3ac668cb)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13783e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x15222414809)) (.fork (leaf 0x1de1bc3384f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1025fd260)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x121892)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13766727e)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x110a1f)) (.fork (leaf 0x1d21a432829) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xf55e3258)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbdd742e6)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x128e4a276)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x20230440841)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x15587a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10de14266)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdc5b124a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x14267d4f8)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 15 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 19 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 3 7 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x148860))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xeddd4254)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xb4d62234)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12163b272)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0xfe1dc33837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x132834)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xd4da2246)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13be704de)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x6704e)) (.fork (leaf 0xda1ac3284d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xfc5f13e0)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11f80e)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023fc4087f)) (.fork (leaf 0x18628c41803) (leaf 0x2b7))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x113e2026a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12781e)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x148689288)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 1 3 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe9dcc252)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb0d5a2b2)) (leaf 0x31c3385709e12023c4300e)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1388c0)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xba1540e815)) (.fork (leaf 0xfa1d432855) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x131832)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd0d9a244)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x139e6c280)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf95eb25a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x11e80c)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12ce52278)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd613425843) (leaf 0x110e1a268)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xdf5b724c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xd619431823) (leaf 0x145683504)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 0 2 (by decide))⟩,(low h 71 [72, 67, 79, 87, 103, 7] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 13 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23dc798d7)) (.fork (leaf 0xd219c32829) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xf15db256)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xb8d6a236)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x125643274)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xee19c1b827)) (.fork (leaf 0x1021e43a869) (leaf 0x153876))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10ae0e264)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xd85a9248)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13f677282)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da1b43284d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xff5f725e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x120810)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13466127c)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3945a8a5)) (leaf 0x13a2444688b)) (.fork (.fork (leaf 0xba1342280d) (leaf 0x13683c)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xe45c124e)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x14b68f28a)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 2 4 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 11 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 70 [69, 72, 78] (by decide))⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 44 3 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ca1a432825) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x108133) (leaf 0xe65c5388)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3946a8c5)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11862926c)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x12222408809)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1308b0)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xcbd9031e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x136e6627e)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d21a433829) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf45e1258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xbcd722e2)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13b8c6)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7e0ec1b833)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10d613266)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdbdb024a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x141e7c4f6)) (leaf 0x1d632c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(prev h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 7 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xecdd2254)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x11a804)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x139842)) (leaf 0x3bc3f8700df1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x4207c0e81b)) (.fork (leaf 0xf21dc2b837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x106e06262)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x123896)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13b66f4dc)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x5a034)) (.fork (leaf 0xe21b43584d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xfbdf025c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc4581300)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12fe5827a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023e440879)) (.fork (leaf 0x14624c41803) (leaf 0x2b3))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1358ba)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe0dba24c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x101163) (leaf 0x1448d8)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1298a2)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac738e3)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11c63126e)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1021c434831) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x103e00260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x122814)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x140850)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x5)) (.fork (leaf 0x1d61bc35863) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf85e925a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xc0d7a2f2)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12be50278)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0xee19c2b847)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x110619268)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12689c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x144e82502)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1ea3945a875)) (.fork (leaf 0xf21a433865) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf05d9256)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb7d68236)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13a8c4)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7e0dc17827)) (.fork (leaf 0x106a0b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10a60d264)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x124898)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13e675282)) (leaf 0x1da3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2402803004003004)) (.fork (leaf 0xfa1b43284d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xfedf625e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc7d8830e)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x133e6027c)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17a2d4568a5)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11562326a)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xe35bf37c)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x149e8c516)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 18 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 2 2 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1468dc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xe75c738c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3cc6a8d3)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x102dfe260)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xcdd94242)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d61bc3686b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11d88a)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xea15429815) (leaf 0x129e4c276)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xda19426845)) (.fork (leaf 0x10617b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10e615428)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xdcdb224a)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x142e7e4fa)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee5d53a8)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb5d64234)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12263d272)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1422741081d)) (.fork (leaf 0xee19c2b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10960b264)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xd5da4246)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1418d2)) (leaf 0x1de3b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x73066)) (.fork (leaf 0xfa1b43582d) (leaf 0x14c868))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xfcdf23e2)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc658523e)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13e8cc)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15226444809) (leaf 0x2bb))) (.fork (.fork (leaf 0x10714b) (leaf 0x11462126a)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe25bd24e)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x148e8a288)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 17 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 1 5 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 32 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1478de))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xeadce252)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb1d5c2b6)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11e635270)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x150870))) (.fork (.fork (leaf 0xca15422843) (leaf 0x105603262)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd1d9c244)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13a66d4d8)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x4e01c)) (.fork (leaf 0x1d61ac3184b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12e8ac)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xc2d7e23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12de54278)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x20238440861)) (.fork (leaf 0x20220438841) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11161b268)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdfdb824c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x145e84506)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 0 4 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 24 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xe21a433849) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xf25dd256)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb9d6c236)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xae15429813) (leaf 0x125e44274)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1021e42c839) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1338b6)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd95ab248)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x140e7a284)) (leaf 0x1de3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x11620c05803)) (.fork (leaf 0xe21bc2782f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xffdf825e)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc9d8c240)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x134e6227c)) (leaf 0x1ee3bc738a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac568ab)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x116e2626c)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x128820)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x14be9051e)) (leaf 0x1101ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 22 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 44 4 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87c45d821a9d8f028410a84af096a21bc3a888129d8b0d141a18e149d87020c07f4ec1864e0cb470c4ebf99ca33d2735ce6b16653af67358b309d7739ac5974eb99cd62cb275bce6b1655395e72b8a4c9d6b395c5254eb39cae2922758ce57148d3abe72b8a449c8b391451f4ead9c8a28f2755ce4514753aa67228a389d4f391451b4e499c922882752ce49143d3a8e7248a1c9d43392450d4e9f9c92286274ece591421391e72389be9d37391c4de4e999c8e26ea74bce471371394e729899e9c9b39344c74e959c9a2632727ce4f1301390e727897e9c7f25c471f8e4312c53a4e71f895e9d23217434e4e8f90ba147a746c85d0a393a2e42e851a9d1321642884e8790b2143a742c85702bd3a0e42b815c9d03215c0444e7f90c2028473ec3c9022939ee1a48e149cf321ac2408e7785760c6273ac5990b3621f26adcd5b1c2939ce70f853f0da214e2738c11910c139be5a28b471cdb0af44354e6b964e388c5944e69944617345124e6783b22192732c86500aa21aa731c7530eaa385a730c1c10c11397e17f8d23060d3976431860711da181271cc997133238ee2a388669c9328547108a169c8b28cc51a8e4182ea219271eca23116a2892725ca4f14a239460d388649caf29047148a429cb728044ff89d5115e275a72cc9c31cb2395472389fb1cb626bc4df89cf1cb2391c72989fb1cb627f44f189e513aa275c4e589bd1cae26b272dc9ed13d6269445189a69cb3396472d8e47138239544d98e51134639344ca8e4b1c7a39047228e491c7638e46798cf1124938e671c89329c7738ec4a04e499c92252a722ce4512b1390672089689c7b38f44bc4e4b9c96261a72dc9c313a539667238e551ca6279c4f489d513ae270c4e789bf1362395e4cf8997113a266271fce3f129a38744a74e3f9c7e2542723c9b51c4e26da72ace531ca22682729ce531caa391c7218e3f12e625d44b6896112c625744a88dc3129d395672789829ca739344c84e519ca2393c72589849ca339344c94e4f92f638944be4e4d9312387c4c54e4b9c7a391c4bb4e3d9c8238f44b34e419c8a39044ab4e459c9239144a44e499c92392c6788cef1245392e71c89309c9338ec49f4e479c7a390c4b24e3d9c8238f44aa4e419c8a39044a34e459c8a391c6778ced1241391e71c892e9c8b38ec49e4e439c7a38fc4a94e3d9c8238f44a24e419c82390c6768ceb123d390e71c892c9c8338ec49d4e3f9c7a250c71f8e4119d2339c48d4e419c7224a271fce3b126d38f671e8e3f19d633a448e4e3f9c7224aa71ec9391c77216c49a4e3990ae249a71bc00911d6002a71ac00911d2002a719c00911ce002a718c00911ca002a717c00911be002a716c0091196002a715c005111a001a714c0051116001a713c0051112001a712c005110e001a711c001110a000a710c0011106000a70fc0011102000a70ec00110fe000a70dc85d10b221e270cc85b10ae21da70bc85910ba21d270ac85710b621ca709c85300153846428800a9c1f213c0054e0d908e002a705c80b00153826404800a9c0f201c0054e05900a002a701c72d00153806395800a9bff1a940034dfd8d46001a6fdc6a1000d37e634580029bef1a240014df58d0e000a6f9c685000537c6341800a9bdf1a040054ded8bba001a6f5c5db000d37a62ec80069bcf175c0034de58b72000a6f1c5b7000537862da80029bbf15440034ddd8a9e001a6edc54d000d376629b80029baf14d40014dd58a66000a6e9c5310005374629780069b9f14b40034dcd8a56001a6e5c529000d372629380069b8f13dc0014dc589ea000a6e1c4f30005370600384f1000936fe00384ef000936f600384ed000936ee00184eb000136e600184e9000136de00184e7000136d600184e5000136ce00184e3000136c600184e1000136be00484df001536b626d80089b5713640044da989aa00226d3c4d30011369626880089b4712fc0044da1897a00226cfc4bb0011367625c80089b37125c0044d99892a00226cbc2cd0009365616580049b270b240024d91858e00126c7c2c50009363616180049b170b040024d89857e00126c3c2930001361614880009b070a3c0004d81851a00026bfc28b000135f614480009af70a1c0004d79850a00026bbc281001135d613f80089ae709f40044d71831200126b7c187000935b60c280049ad7060c0024d69830200126b3c17f000935960be80049ac705ec0024d6182f200126afc177000935760a680009ab7052c0004d59829200026abc147000135560a280009aa7050c0004d51828200026a7c13f0001353605b80049a9702d40024d49816600126a3c0b10009351605780049a8702b40024d418156001269fc0a9000934f605380049a7702940024d3980fa000269bc07b000134d603c80009a6701dc0004d3180ea0002697c073000134b603880009a5701bc0004d2980d60012693c0690009349603380049a4701940024d2180c6001268fc0610009347602f80049a3701740024d1980b6001268bc0590009345601580009a2700a40004d11804e0002687c025000134360028023000d342e0028021000d3426002801f000d341e002801d000d3416002801b000d340e0028019000d34060008017000533fe0008015000533f60008013000533ee0008011000533e6000800f000533de000800d0005) (ReplayFast.packedGroup 6 0x1c0a824c86502ce079c789504790c209dc0278114a08b0f6c70a50439c6e131426e50418236218281fc86b06320c741578d271c3140f63e8890b0f913fc67f8896e9e4b3c9465c503b9e4a32da726ce4d13ed38e671c899a9fbf3f7c4d450398fee1f4281bc03d1a520c0281ac0a104ee0852819cc950ff6325a818cb97065e2e62817cfff079e160c08b502d85fe363c180502b9c563862814cb0d1ffe2c2a813cae1157e2b1a812ce23067a3f5a811c65b0c9940861838891060535466a88d4f1ccd407e1538358a03b12bc80dc0990429406610e8215085e34fc7cf50179dce405619d83a906c1404e0f08864a02305bc432500f904e208c43e500d90da20bc1538410a017217c0838891020540260509007895e0852802c48503221192801c5e10bd2385a800c8490a253ffe7ff900104f62192800c67b10c13ffe13888689eb721a412f8f5a9ffb0c7c4354ffb8bd617b470b4ff9885621ba7dbc4891f6d3fde70e84f89c7f219c31c88fb0c693966433882b1d3b17143184e9b9aba361470a4e478da21b3470b4e4990c239c4450811e9c8b0e041be887a9caf2e5c19c8b989c7b1c0448686fc9fe73fcc71e8e571c8a3a945188e491c8e270c74d89cb1d3a396c4ef4e479d3a396c72389e313f239645094e3d9c96296a7f9ca6f14da3fcc52e8e3d14bd3fce7528a2d1d5a3ad4727ce4b14b13a967528e4f1c9a27e47f98e4713c9393e5078e4d13ea27ac4f68a0d140222c44ff4e4d9fe627844e18ff59d32271a7f9ce991d36273274cce991fe63fd47268e4f1fe238fa7face3913393fce7ef89aa9fe321ac432896d00ae25aa7f7cb191c5a2c6a7f6cb531c562d527f5cb610d6a2d8a729cc1d1e76307a7f4cfe91ca621b464587f319193fa64318c8b08fa3232729cc8b08f63232792cf25196a3ebc6594f259e4a21b27f3ccd51c6a335a72accdd1c6e337a723ce9b13a2391c7ef8e55135d3a6e74d8fe71c72394a7f3cfdf135938e64cb89991c72021c42f4e4b949e392c43485ef14a13f96433882b1fc7172c3184fe182d2079c0f04fdf934a028c4d34fdd867a0a6c1b04fdb90ca07646b081dc9fb3389c70c4fd7856a0b9414a4fa790e21b3c7d34fd58a0a18227e8ce2305b23f427e9c7e50f953f4614e82949f9f18dc4334fcd8b9618da7e5c4ff09f13f2672080a304293f1e4368767120e1da27e2c62f10cd3f0e10e821501323864114822310f53f0604c8e189f7f2b44569864110cd3ef64388813121e206273dc3471cf53eee43888410e8a204a6c6c36f1b1a0dd27dcc8611cca39f44354fb78576109a7dac863033611c40e34fb38e761cf470b4fb18c06218a728ce510bce21a27d7c83710cd3eb643085871bb63eae2c78e1a9f4b0c1c72f886d083210446ca8fa49f533b2c01d81009f4f20a4399881a9f4b35ac70c4fa38aca217a7d0c17104293e7e21c843b1c313e7606080c51c293e6e234846f10f53e664358f3b0645368e7158da31b420b3a6edc8610b0e376c2c24f979d820c027cac1ef10c93e4e128825b1192194a7c8c76310d93e3e3f387e10fd221b415382fe9f1b16a42d5887c9f171e6c3cb87950f32386c2d185a510f93e26637879d18e13e1e3e48f871f120f5c3e44f898f921d2c4374f878e7e21b27c2c86f056610e47c1c431117210aa7c0c6e10df93dfe568823115a53df6309860f10f93dee308861710f93de6432886b1e821214794831903b2362c7bbcd611c313c0e3708f029eeb1a9c70b4f718dbe3dc27b9ccbb096a32f27b8c6a70dfd3dbe37086fe9edb19843264f6b8d521d4c3e54f69916e077a7b3c79f0f4621f27b2c7490e8e385a7b1c31d10d53d865458aa09ebf16442c98f389ebb04744304f5b84a221a27acc8651e2622e47714f5790c209cc08f4f558bbe3d4e2e185ba9ea3327c7188ca09e9f231c1284f4d97ca0e145f34f4b98de31c43d387a91c353d26430889f02313d1e5dd8bcc9e8b30ac7178c2c9e7f32fc79f4f438ca221a27a0c86b090a0c72719ce3319913cfe7198cc69e7b1e5c3ca887c9e770f2c4354f39907a20e443e4f378dbe3c7a79ac85f0cc21582799c83d0cf22152798c86f0f1224643c64f2f8bca1f42796c86b090a0c7a78bc8651e263b8c7948491117221bc3f386ab1e2d3cae1ae88d106bd3ca643284851dc53c9e637843d18e13c96659849d196938ce6618e3319893c8e2c288609e431c543928f1c9e3f189c3128e169e3b1aac3804f158dba3c5278dc55f10bd3c662f287d09e2f1d143e94f158db6385a789c1e310c937ae6ef8deb1c353c4641d883f10f93c3e20a88d1082d3c36568822715a53c2e42f86611df13c2612988689e0f093c4344f05885a235c2174df99bf2385a781c6df1c2d3c064358eff11aa0c7277fc32110d53bf612c88689df7218c33085e51ded3be642f87150abd3bde43185090fce180277ac2d705a23852779c86502e6120c7334ecd85c23b32778ce210c4217042dd4eef82e6109a776c82d10293bae0b3821e9dd338842e085e10b753b9e1c1837f1c313b961c084a706e53b8e0ee88649dc3209c3fa884c9dbf21c441188391db13b76333866d10f93b6e416882f06b13b6640c88709daf1d343a78e169dab21c431089031c2e1d3440d4ed38ac6217a768c70f0e0e21f2767c56710bd3b3616d8e149d97048c0928e189d93)) (q (ReplayFast.packedGroup 6 0x444e88991151561444e74f911315453a7e7538e9f15193a9e7258ea714f1392e7578e4b14c9408e0d28869032206ac81188629f53341c682885f017e3ea28bbccf919ee38740288ef5005945d679d8726a2e7387c0608083040201fa8b8c6dd0a7a387c311854b0a713d5671087430c4a3d528b7c8030a4945b642285d4a2d7212c3ff516990961a7a8b3c84b0a45459642485b0a2c7212438e51618926058a792c49305dd3f9e25b84a09fd313340b04e99899a022a752cea51d313f7e75289f11fbe3fa45034eaf9d4a3abc7f389f29ea33d4479251339ea244ca897d12f2265457e6368c7ca2bb31ac63e515b98da31ea8accc6b18f5455e6238c5aa2ab311c62c51539812390a8a8cbe317ed453e5f08bf6a29b2f8c5fa514b97c22fd28a4cbbb179d451e5c98ba8a28b2e545d45143972a2eaa8a0cea116fd39ae57b8e6aa27f2be4735513d959e2b8a89dcaa915753fce7f98a98a2733fcc54b4e9993e23aba752cea51d322722752c9c513b93afe6668ebe9d47332c75f4ead999a334275acccb19a144de89b8a809c9f44dc53f4ff3a26e3fcc5414eb19d62299a89bd1371c9e3ad47568ea31d4a28ba89bceb114d544d67588a689d7f333c75f4e33998238ca792ccb11e4944ce6578f24a07732b481d5131995640ea7a8cc891ea144be6438f509fe332147f8512d99063fc2749cc811d25394e8958c3c9c87306c7214e9598323a527a2cc171e8a394c6124f459e8a30ca895d129225630447298c20a2573d14617512997f6449e5f4912597a6448e5df91219762447e5cd9029970a39be7f58b709d432d0c7504ea996823aa2755cb3f1d553fb659d8eb29fd73adc7f58fed167239bc5a44fed9fda2d5a7f5cfeb16c939ae5848e6a9d7b2c1c75e4ebb960a3aea7f7cb011d713ade88e8eb71fde2bfc8148b0e9fdf3fbc58e511d95d2446e56a91199582445e5569115953e444e5448e9f94ea3a9e7258a609d5f28147ef4e4b9fd2392c7578ea7144e280c74f4e4b9c96294a7f4c9ef1fcf27144ec4e9792ba3a5a72ac95b1d2d3afe75f8e551fce336a72ace5519c53afe75f8fe91fce33627f4ce5519c13d467a88c9d1fd2324a7a8cf51194d3fc67f88c9b1fd232427f8cf5119493a4e7498c991fd2323a749cf511945390e7218e531851390e7a28c369d2b3a547298c269d2b3d1461a4e399c72394c6114e399e8a30c2750cea11c7239bc5a84e399fda2d7a750cfeb16d93aa67548ea11cde2d3a750cfed16b93aa67f58b6a9d573aac7548e6f16993aa67f68b5a9d573fac5b44eb39d663aac7378b4a9d573fb45ac4eb39fd62d9a735ce6b1d6640a458b4eb39fde2c9275ecebd1d6640a458a4eb39fde2c8a75dcebb1d6640a45894eb39fde2c8275cceb91d6640a45884eb39fde2c7a758ceb11d663a8c5158eaa9d63392c52b4fdf9fbe3ac47548ea114513f7e7258a549d2f3a5c7ef8e391d2a390c7498ff0a223173c433510f8a16010442f510d87c621bc1ee873710d9442e3a185c50c424242827c033006a00dc82751099c4206840b6814ea20f38d44265105905621b441782a70831440e3e8848b10d53f5e7118fd6a20338841ea8153029d43fe3258868a01b20ac8064fcb9c3a3f2a7a9ce211ea53e2e70f809f00fd3e363ca87971f1a3e2a87ece23053a0f4c14a50fb9c3e020c19f807ea1f338840cf816f029d38de71b8854a1ef387c29c4eef908221bc4218eee9e6738dc79950f58fb61fdc3e750f39ffe19f2878c87110561d0440a50ef86f222841b950ed90be158447a8ece9b1f21b46c78d9508293d267a48f5c9e1f3c3c43650eb884e21ba874c63510cd439e3198866a1cb18e443350e38c12218a870ce230d1938c6718880ca1bf1d9443650dd8f2221ba86dc78b10dd43663c3886ea1af1e3c43750d59c6a135a869c10310bd43462af885ea19f158442f50cd8ca221a2865c64d10d1432671182949c5f38bc39750c7882221b2862ce21029d430e70f807ea18303f442f50bf820e217a85ec0ff10bd42ee080885ea173041442f50b79c3a00b285ac1df10c942ce71582cea163106443650af881e21b2856c41510d942ae209886ca15310a443750a7886221ba852c42f10dd428e216886ea143076c432509f839a218a84ec1c710c5426e712806ca133070c43150978392218a84ac1cb10c5424e720885d0ba5424671085ba9c5b38b4141508f863621aa846c76710d9422e3b4886ca11317fc43150878c0e218a842c60110c5420e3b5886ca10338d4426507f864621aa83ec31910d541ee40c8870a0f3204c43850778c62219a83ac76110d941ce40d8870a0e3205c438506f902a21c2836c11710c141ae08a8860a0d30954434506784ae21a2832c58910c1418e70f8538a0c31614430505f8b16218282ec58710c1416e32788689feb192c43450599c6e1372726c43f088621ea751cea31c9a28245058a0113fe396c82c8e4d1412396c4ff8a01141616544f689f113b6270c7fa505990be04ac4f589f113b6270c7fa4e4d9c9a416482d8e4d13863fd44ee89c51d2e3f7c71c8e951c863fc4749895b1126257282dce4d13ae276c4e18ff4a0b327544ed89c31fe9415e1ba8ee707020df40fb81fb10f541560e28862a0a70b941758e14a0a321bc257886f02e63eda827cf3510c5413643281a102da399a825c6fd1212) (ReplayFast.packedGroup 6 0x2ef47a68fdea5cb12bc0b98216a5c71ccc8d9908aa5c321a40d292df84da419a96ecc7718f23e2462f8c62a5b7218c27f92d98cd6421296bd2af242a29cc74f52d58e7241ca969c329065621ea968cec1056241fa967c70d0dfd4b3628b84fd1fed4b2e432826d259305cc80952c78c3a080c962c26d1df94b0e435903117494b0674b92ad189621b45c1886b16f22e2c5d38bb917922f745f88c051d2a311462a92bd18a2310c7a28c0117de2f645e28bb7257f40c45d052bda06631a492f915f226644b495dce3322623cfc95552b98fce486295bc79d088e21ba95ac3bf06760dba959cf3b20f94ac624284910d563fce3ef87d2a553196c4334e5590da20a43498f90a273485489c8e5514e239a49548ff29cab393c7f94e69a48a297274bcc3923a630ea90aca23242a288c5128e971cd2219a74bc15b10c548564369111144940ce819886f242a2192957d2af1d2e443c72a52af90c639540218e96a55b303c1db8c0ca557334c75f52a99d6244da953c19b254b120423252a390be031412f803121794a8643782bb253f12048754dd99bb2418294ec047005e42da7dbcfb710dd4a6e3d687ab1c354a6624684830f994a5e0d281a70f9546760f3919ca52b0edc1d586fea527491c8f38e18a5233cec3908378a51f123424187d2a51b0acc1bf90eea517280409589fe9bf737ec86b528980a621aa943c3ab074d4a163488f90a507032437f528185760efc1bc527fa0ca372c8304e3b9c7615141af520990be163c283920924fb23cc867527b8b22164c43e5209a412217a93cce3b0a8a3caa93bc02f008a42da93ac48308c949ce42f866b0a123c6a938c47b10d949be3f19106a4db0a7c934526b90ca014c432848902e6068c7335269856e432286cc035216d37ee6fd90d8a14b43ac85282b31ade3862933c3331c314996252887aa4c7026c8b9522190d209b4910526198d2457c909925f98ee31e47938c5d18c549766318c72a4b72a140fe8a86a4b321bc0b4843b1e09495e5399126a1ab11dc86a5255854e0bf286ac49b21a93f7e5e28e5b97b22fba873c86721ce23dc8744ea59d4a396c7ef52539056219a928c0852315493e5d0924d96ee2e2a925ca850c1a2a1a924c7c520dd491e04283831e55491654281ef150d490e5f2838917cd49064318e19231600e48f44ff990de3fe446a90a4a47f3144631523d90c20284835523b896241c291cc7e70f9548de0ff82011c2948d642084b310dd484621b9210a4672b4431e8ad2a46316f4848522f940227fc09b813d1c3148b68488e16a4572184139906aa4532f24913cbdd17e1489659a82a9166d488e434827324430694783521f80a6467a6cccd9910f548762e28e169ba342146e89086a4371f6c3f2887ca433400c3e5521798ce31da90acc95091a325a909d12f225a38cc8988eb51e7e3a8a908c43510f5483e5598ac6a41b14f4831506990d23c1c45f9068a41742cc70c52098a0e163c7d1520790da1f7c39891c8a40b11b480252038a96418a900c85f0a8a19ac8685035895e05cc81a4ddda0ee37747e751ff90be16342a08ed2a39321b48d991c8a3fb21b423888630b961fcc84551fb8186031c70a51f98cb6476432951f78e161c5c79e51f588e247ce01f82fea3e3086445b821aa3df469480951ed8ea6398c7fd8ff6a3d71f643e951e990c64274459909ea3cf0a941bf8360a3cb218c816918b2139478e7fa88fd219947862808ff6a3bf065c70a51dd8146028483051db878202fc1d351d98bc6177c70b51d78a063fda8eac3d507a638528e9c75710e147460b790c4a39f0c044678304a39b217c32e858d0a821c547694f538bbe3d4a8e5c85f0a86163476951c990da420c8458695238f172470d4dffa11637fc7c851c58e121c4c79e51c38d2243828e0c65b0bca194a8dfcfaf20e146f60649184a377348469290b8a37312d483c51b783e207dc77351b583fe44228d9c7990f36386a886d10d07a221b48d8c82b20dd46be71d885ea35b3ffc13690cca3570874452821e9ed321947b48ee2a3533ebc83751a78bca1f843ea504587b241128d2c26904f221ea8d1d1932316021479551a1853643228cfc031018e063c85b519d82b242528cdc035230d466614f90c8a32f3ffc1368ff4a32b19dc32a90cca327079c0f58ee6a323097c13390cca31f05b4862518da13222f482a518b83ce07ac70c518981a20f041d35187854e11e417f518584da097c0c6825a9f073e0c4374faf9f5e1274436518390c600f40f59096a30321c4414873920dd45fe01981a9216d45f63a087431c2d45ee35986fc9dc33d345f84e358e2638d43368ee0a17f217c85f889b217545e66268c64a22b31346304e39987e304c71c511997d62ff288ecbc117b53ade5e08bd49d672e745d94eb99fd62e1a814cb73170d3fb65b98b8c9fdf3fbc7f6511f95ae2baa890cad715e1448e5578ac2a24b2abc5644e9f9d3e2a82725ce4b14f944a65318a7ca257392c53b512794c629da729ce53224e44ac6204e539ca6313a893d1271c7244a460a51279cde449c5ff4e6f9cde44945f64e6f9cde448c5eb4e6f9cde44845e14e6f9cde447c5da4e6f9cde40a45cf4e6f9fd639bc5c44feb9fd63ae47598eb716793fae7f58b749d73446c75c911d1605446e88b911b15d9445e88b911915b1445e88991171589))) (q (q (ReplayFast.packedGroup 6 0x3a068d78e80a85b0aa442c8698a25344d4894542b8e221c0a820c861012a41029f4c33b25015096355942527d150a635986b11c2d509e42090729ebb21847ae88ab20d9509623b847510f5508e4169070a8430f7c1f08e14a83f1874837541d8b8241da7f2c66b1fc9506e6028e94a81f503c436541980a642daa0bc739105241caa0ac0d51c29504e284910f05fd50460648108a81f46cc2e490dea81b218c27f9322a8171714848540984da05b410f5407906642029e6d3cd10d9501627d8ff6a807034c86154018196033470a53ff90c2410444b8f5ca7fb4ab48aa53fb875e21ea9fccf8910dd4fde23892d327514c869908864a7eb1c4438153f397de4fc698d8c011e894fbe5428f7b150d4fb6097859510c14fae42f8ed311da3e8a9edd3db205d4fa635a830725a621aa9f3c3b70e220a9c1ab4ded9bda386a96ecd0b1a1228044ff922f025e217c9738860a55721b46248c5118d2457c8978e3325563cfc89892dd22594f967938f4b10dd4f865cb93e117314f8e5cc8b97066a21aa9f0c33710d5446688c8e96a7bf1ac47fd4f758d5a3dd29eecf8918c6312c62853db80aa21929ecc865034a4e7a9ebc5eb0e921f229eac863213e225484a53d3a6be217a9e8c86f087605ac7fc5261a4c2270c75289ed13d64b9c05e89d51d5d498642f89d7138649829e7c1950332385285cd0b910bd4f362e587e11f214846908813502763e7a9e5cd931c314f265638adaa5b3218c28492d8a78f217c4eb92609fc33f844324f7f9efe3c3443d53c585360b4493453c390da20ac97153c1835e33dc17080332765419e83388a91e0d4efe1019078a77b1b5c390904aa77721ac7fe88d31ec54ee615a833d23314ede42f866b27614b3e36792cea76b0a6c18453b39c2a3e7485b53b190be1c5428490cea75f1b3c38886fe9f4312bc7d053a781964e9a9d6cad125fe2b4a9d5c86304be42729d4c303119a0c0280fc3b70e22407a9a1d3430b9a218a9d3c09d218540de05c80bb1c294d9e21e844910de38643d39366a70f20b49c3502da05a40dc70c53a5876e1c0a9d1d31918a943be15d90eea74302849c6539f890a399a9cec65f0fda42029cdc8cd06b94e66437848321d54e5e7d5905ea72b11143ce886ea7270a949c55391a0d6229c83651d18342474283ac86702a6055c431865b20ed4446436911120e94e3e0519062a71b0dd44698372a7170d8444d835aa6a736549a9538982da08529c3d387054e494c4365387876a0d829bccdb51b624de44345385879221aa7a0c0551e814e0e1db86fea6e74dcc436538190c202841ba535d90ca4d749bfc86b10ca01342428f631a523ca29bec65d0a8a43428d7c087235d4dee431847126d54de632d91d921954dde7cc8702a6eb1874416881ca6e7437c47c9082a6e31bac8d98e25070e38629b7c61d10cd4db67608306a6d700fc82a4f9785aa3e5a9b4c15702a6218c433865b0c3a20b483b53679c4a386a9b2c86d054e3e929b1c82b1039470e3a091c2a6c3087444f8218a6bf1c5437f535d80aa3de28fac3b523e9470e35391c2a6b70ed499953598dfa45ec3588f1ea50b21b470b917d25094d5e6a79108a68b4d14433535584ee399a9a9cf9920953c2e42f85091e154d36420934ca6a31ccc420881ca69f43347ff8f12a69b4c54437534b90ce05540a99077105621b29a4c8632686425a9a3c0a120d94d1630e8fe49ce339c469e906aa687056c888886ca68312d483d533fa17a350c85d533d867603241df9286a6770f24050836e9f5716347d5533990563b6c99bc2a710d94cd64328ee702d2404c8db81f31c894cce153846b05fd4cc682a8d6721394cbe38a8700a65b0a84183532b824e04a443d5329867a0ae48d053279b2e3862992c86308d621b42e587f321094c8e43185cb0fc2421287dc09f21f54c8602b886a9c7300d40cc9054a4c33a94757928b13d535ce1ab88dd06b135d66ba8d731dc540ce7148e1aa427484c8199260a42721b48198c6922be4b749094eb1a42a29cc432886314be49147588a7b151d454e8199212a55b4ab48a94e979d2e4ab471c4e93a0663a4a729d2151d2e4ab495792251ca631927a2d2ad1e8944d690a91349fdf48947f74feba42a48949578feb17193aae9128eaaa22f4854957911715e13aa69128ea8a28348948a04e4fa42a393a98fd2151d61392e95792151c9544de90a91369d734abc90a92251d7144ae95792152255446e90a92af22354c769579215222e2baa74fd215255e3a7a753d215255e3a9a757d215255e3aba752d215255e3a92889d215255e444c564513ba27244ea897d033225d3d468198f50a26740cc8994ff1a0663fc2896d0332259455e74b9156a2ab3a5c8aa4e95a55a3a52721d2ad1816390a98dce9718854c6674b8c44a62f1c64840531582e24312989ce151cf60ae41b75311a0aa348484a530f833e068c70a530d90de05cc10e530b90d2419c4568efca61306b40d78e14a60f1874434826d258e22b48335305a04e2aac55953038fae1f7443e53018dda41ca97fc63f0c7a386a97ec86304be066c82a50b9a172223c86952fb8da61b5470b52f9890605bc73352f790c6438c47c8fb0a5eb42844608f12a5e70cec978cee71e554bbe196803b06094bb616c82df1c294bae1d58f2aa5d30d8c1b28214a5cf28042ca89fe9fbf) (ReplayFast.packedGroup 6 0x21947f0848910d5557639c8ff29ad735bc6b5909eaab711e417e542390e21b3ca115027959a409aaacd54d2aa5555e3c2877b1db13d067a0886aa8b321c43a2907aa36f46dca2c8e44aaab21c47d791a9123241c2aa9ced311de3b3aaa8c87120f6420479c554f83262192aa6d0771bd643a2aa5c153231d552654d947915394c1655f8acb2609551e72091aaaa8b349470c550397de540aaa1c4ad20b15506050804b02620482a9fc03d065a4ea2a9ed3a318cd54ee6b68ee6aa73443c17f552595565492a9bc86d0f32420a8efc19d23bd447e88f8feea21f443c0218862a2e7027c19f9172aa6b1c543568700aa6735946b891aaaa630a9c1834dfb9c8237eaa97d18910c1446675b9118aa5b0ddc4528378aa570a9c857552995a208ac56955278c3a21a4064818d04be4b1aa92cab32791548e43484c92975548650089ff0b42167c43e53c7938621844f592e71d4d3abe4e18eaf278d421e55a8ac7210d51e6101947910d1547e8d78ed2a95f0284a57551da6362e3aa8dc6a90d5e385aa8cc86d0fbe420aa8bc6190c36385a757ceaf1d4a4b9c4f65515a82a0efca6655138d6e1ae486855118bd64242819c3870dd240caa87c0a12a01543675d8adb15dd542e431803d213a349468d906caa130cf470a55079ada3862a82cd590429540e9f88c50aa030dbc46e8370a9eb53d483c54ff9fbe4fc2946cee7251a0dd404b8e18a9fb4d0c82a54fb82a6431aa7cc3591a8e0d82a7bc17122013aeea4a8eba9fdf52547f74ebda92a3af289fd495227d39aea4a8e6a9d73525475c54f5920641caa79c81f24f553c670c8ee705420d7aa77c7150e0953b60ff8fa0a9d721b470a815329d540ce8198e18a9d721b48ea8f9f1e1d53a68d790630c46219a97fd2ff2355539e19e82ad21915396822846b08c9538e029886a9ac335846af9094a9c331744378ea118ce484c8af8c5122a6312c7c48c769e0f21a41368f06a9bf033c02790b6a4a30d841ae82a124a1537638a86fea9b73cec94894d1279553666988d350429535e0b98432a9ab34c469b836ea9a74c8473354d186f235041b754cf896241eaa66c3a906760e9aa65cf031c424d5aa64cb9125853bb643886cf1dd948ae43080552455531e43886d720f1531632e8652a9871cf4a0554c190c2015472452b79056219a9cad395256e3862a5fc47b0eb2474c86354bda5fe219aa5dc86925c222a491054b9950a18545435267a466219a843cadd1556448a6f6cdd11bda421a9b3cc6f18e21ea49b34e57972e2e6472b9266a1c7438c4789086a6874d0c43354b78cae198c43e54b584de086c6b18214a14f359485354b3890210caa58cd6b216152be1378214a53f4a7c4374f2d90d63b04796539990de05cc9cc54ad8d66515aa55c6ab0e1a1bfaa54c6210c46385aa53c86b0912015483e5169a2d21a6aa52c6ab259d528e07280e306095286a23844f0fa1527e244886aa93b0d0483c549b9f5e41eaa4cc47b08fa21b43f08862a397219413681a51de5517e42f945f11da472aa4bc5a30b523d2aa4acafd261a2bea89bd13714e629eaa49cbaf06822eb29b3cc6f26ce31c2a48c66b20ed511ea23886aa91f219c4159076a45b45f4916548d90ce187441685452686197483b548b90d60abc1bc8d931dfd52262cb859d1c35521e7d7907aa90b345c84f54838e7221b29c1c3ab27053b0e42f8e1523f63b0aa40c0852182352c1af547f90c6196c991547d90da437c482908aa8f721940c88e66a8f3187c433547783da07a443d54758fa623fc3e4547390de3edc24482bb11c242a2a38c3a9054e397aa37cd191a4a4282a36cbc918ee2f746338bf128364e8aa35ca5f2252218c5478a91248a29c48934f0990d2032412f8f4f90d23d3c7844e478d1e391c87054699c4648daa33cf030df951960218ff6a8c7399473354559b6a5152a30c505219d517e42f85430b1a3e8aa2ec3df07c25052a2dcc731fe151660f981fb1dcd515e36b87210df951568018fcaa4331f8490c513da27a2afc565545390da20ac7c8545186820cec825544f8e1a1b3c382544d8d661f2aa25c867105637728abccfb1a0239ec15a83bf06dd4b1643481a525893aae06490caa63327ac4e18ea4a3df21941c0837d232647ba80cd01910dd3e4e7c990caa55b4ab498c4e439c864c628aace4322a93aee75d8eaa9c9f393c5495137a26e2a5298cd31922ad3a8698c8c569e8b3d145f58c029d533aa49128ea1170151267548b7ca6373aa45bd4f459e8a4c6a74acc071d29505606994149cc3443c730544789222192986d30d10ce19cc133885ea61b218c3378866a14b42944374f79a6fe3de2a07cdbd281d4d5e8298e15208a4ee2971d2e310d950ae1df8f3b285549b6171834324d94dd63679374a7a7035406293d2a70f3ebc9c3532588e24c926abcd5726ad48d64209235261946768ce8862a5ab4b5443852f983424be2a22c3d324d947f623591fca88718744385195a32a21a2a20c87110521ccc40a543f8c3a219a8bfc2e122fd50f61e982b9233150ee7d7849ea8730b6c1ef9328a86f1b6490151c38dbe470a9b3c44b26cd50d61ec833d053e3f5a833d06710d147461f091d0a5eb4bd443254338402034c1a48f8aa1ab0ecc86a4fd187a60d1c15c8fd0a3c7478c434543190de362c6ca8428a85f18642e085df2121)) (q (ReplayFast.packedGroup 6 0x394a759d4931d653faeaa489c3292a3faa88bc9c32a92445a8a4d49322913d1ea498f469c97270c7254eb99386552475c512b938644aa88dc9c32a92446a98ec9c32a924c7274fc9c32a923a7a753c9c31d4d3a964e18ea49ec355247b05113aa92270c889513baa9244ea89cd54922722aa455e4e339ee638ca79fcf731e7d5586a498bb6a66b55245534da9aa922a92ac7d4931771440e7fd87d4a2ef00d48bb5557812a41b2abfc3b705fd55f60a990c49f6f00d4a6f5329a68641da8f9c165218936668568d991b3f431c6cf90aca5773dcc89992baaac7474c3a2927510dd46f691b91bca5374e54713929aa4d349a4ab191f310e21ad4359873926523e747108f032b02219a7d0c03f218144469a190df122a44428f9c87110d647ccab19269049a092439c8fa105aa4a942388863234e219c8fe87752b1547ce93482432ac6092411d80c9018221ac8f98f9d1dea4ca2ac6c7e10bca1f2a905d499213947ce15d8e2123e64d0c6a7920b10ca12248098e671ace346cac685ed0bca218c0a981b310ce12bc7db843310e21e744158f0328fa1bfc1db957cab1b353c4328867095e3edc438882b0c3a56328f9d0f910c9482e39c8870aac749a411b824923a6558c438920b10e2474c93491f30dc2560443351f39afa36146c38e23018a0304438956323aa474c43582bb24d208ec12682491ff647cc35586b328523c7c8c083b525de12bcabf80e3007e0d7c1ac886307063ebc3f08f550b86422caab91032b1d55fe3558d851afa21c471186b31e3e46041da92ef1b0e474c17f957f293252842e18e231e3e35f46c391d3095e55a46d491af2552523a6d4c3591b5246a499a956caaff21c4abf86cf0dae1aac97784af2ac23b9cabb8d19271955feac08866a3e74864ab887cb10c652641da91f2a4173e747108d5524164adc9b5957f0f954daea4c87e126d6218a7d0c82b10cd482e43886b31e065604433558f9c8256169ca90a8a30321c436791809a3334ec1af5399895e4e62934c3b524d14406aa489c322563d847348e9eaacf3534abc556b894612a4a3b5269a4d255ac06080c510da4754121823b0492559c880808510d60aec68c886302a643e4432510181c6030406291d504860214432901121f212bc0a8886b0576122476091010865559e06080c51f3a21b48ea886b1dea4ca2880c40105f948eea4c82fc9a331aac2f287e710ca4a6425781732596535c7338d1b1f3d49a6436926910ce092412180c510da03048ea956b10e246bc30e886d262a102c83a8405220949a614f8f9caad721b4153956aab1301047fb556baad63e740648243018a030411d886b1c4621b48ea88712b120d0436786e124d23f5c1ac8ffb10ce1ad47d7861d2b1a562aac4c86d23aa562443691d510e23bd468c55899ae6219ca2195552b1544868908ebaab1b1d14a2c87810f913466a528d18aad7219c438886b0576092411b824301920304062956b10da5634ac491d510e248ec23d910110c948ee6b9840921f22192ac4d1d504761874ac494a50d9e20b468c923b11b2559c17e8d4d10ca00ec2448f9f29ad562615d886d1ae6219425793150912100ca6b558d8182031443691d52b1a092406480c1018a21b48ea9589048608ec43582bb2b0a563c46c8ef505fa00ec9058fa0ab1f032406080c510da475443582432b0a08ec68c558d9e560d5c1a0886710e21874aaa886b2b174144432536990c600fcaba520b81324c547cf815124155616a5288709a330aec9778865091212bc0b994d72b0f40747cf558990e2562420480c1018a475412195871a3211ec23c886308d61794ac2944d0e8a4da4432558588d6388c23d8f1f2b0a4da443255879f3a43e44324d19867a3caaac4c0c1018a4754ab58243046e0924438835708f2218cac4847b22022192ac4cf9d1c460d5c23d846b0bca21949b487452b0a513478f55858e8a56147de5369a0a221aa880c16f21f244049a1936910ce218c2a2865b218201042f29084aad721c4ab583412b122194ab5833d1f3a05bc43584890576092411d8d19018a030412191d5203a12bcac3558990da1ce4ac08866ab0752643e5558190e220aca0f55879f3e10caac2c7811e5d55ae064824904763464432956b017a218406280c10486561443582bb2b0e21c4ac0882d10cd56060b788710d9e21ac244958110da4754ac155879f3a3bd487e958110d95616438824904762194ab580df01ba090c795835f06ba21b41548faf0e720a6c7ce816f2b0a122443555859a3256147f08863279a219aac2d01d29e1560e433861d20de48ec3a29018ab0321c4367886b05764604257929126b155fe32485ed1e0641baabec745203a3b0470c8f9f1b22111417e9499211555ee46c82fcaaf33cec3908370aaef38647608297060955d643181532ae711e482a556d86821b3c1af55718fbe1ce43e5555f9ad246aaab5d56b2abe0314060823b04921794ab891d323aa558c43687e122063464ab68ee6aae355ac2578d4b048608ec124957106d2083c4328d192ade10cc244886aaae308540b98864aadf365c6b88e18aadb35b46b190129a3334646928f589a4f352c69393caaad7090c11d956510c955a61e39058aacf090c11d88652acb05cc8d5555f84760924aaf8d191a4a3d62aafc8632abe3b9aab1c3e107be3e72ab0c8632abf) (q (ReplayFast.packedGroup 6 0x52244ff5681a686544274ec8670c32197474e567f9d4a449ab3ecb8f2cf72e9499a52df90d2063496f5149807e0eb485e4ea9989244529ffc0a127fd51b65d2946d2259583e5e2960ea4a30ed49285481a902217a723c6a71b76391aadec7490c3256f29e0ccfb19f24f0289fd13f1d5139ae7358ea8a28344fc8a04ead9cd64502719ce331d593ad67198eb4ab1f563c8a45679ab1e2f2a99ad58f1791393e7279334a26f44dc99a4ebd95ea3af26d4ca911b515566aac885eaa2b0b4ca8a54db8e42536aaa0c3c92a814f4e70e8f0327a543b6876885ea7334e6443754559b625152a07cdbf281d59de1c184af06760efc04c82bb06f54c1ea3c9306aceb474c8d456738d6a0bb2b38d1d307c959bea3c8204a22344444365553aaa6217ab36c6ad23c1539e14c94e6a9435264a504e61a6863982936c3d324d93c16782886e9aaf35646ab52f9a5f22192a1ec33d28793a169a18e849d074d0c7414e8da6423a327f7d32110ba1462745d3211d153a467368e90aadf3534ab75177833245dab24d4f72c924c52b2dd65b1fdd48be7fd951b0f99592e01f83ad2c95590650089ff2c8248ba74bce9718e159ae986825f219550166e594049f6f0b7c7db5669831e062c70a531da63a3fbab07cbf117b2583a7dbc18f1f6d5716ae28c6eabaf4ff45f895d6aaaf21849f69556accf085469f821caccb2b6c8904ebb957e421a8a9d159174a454ca36d58f28d9445e88b8ebaa6fb4df442f56638e421c0ab30d16f0cfd597e4358ec11c320aac77f55a79b8a385a7dfcad115a63efcad3565da2962f749fe8bf12836571e62e886f10da31247c495c6a42f456490b51259ec24492b2dcaab2639596635587210e0940ee9d18c5118ce318c63b8c73225a40eab2bd49908f25284b2ac73110d9594e11e8245042948a6ac792292835396e72d8e94aca342544479096ac9f4c348f44eb19d6236a2a35d46b1b5155865d19560ac9b218c12f819526d14c4e1009312ac3358641bc53178fc619c498b564b9d820c22ae6c2bb2b993cfe500813113fd3fce35587391fe540ee7a88e931c6640ec7568f3f1d7d59269a1908aa2ef03348bb554b8316552ab23c03f08f20eb49768308ac8b312cae35643a0de20b44384fd9a4f6554ab03d60710c13d2e6378c711e96112c2248fd8ac8338aca44509fa3d2427c9a18f90a7234e4443055b9ab722182b1fc03d2ab558f65688ad32b3308acacc4fc7861a572a8e3d1c71f8d4e460508277272145d67008e130aea45d2b1dc035060558e65688ad3275a08bc115902aac6f4fc475095d598ce4af48af8c5118963e24aea563595a22b4c117822b1d8158ce7508c66ac63443c8684e8fa6423a3ab17cd951c3158b65b7886b170640c4adb4dcf9b9e4342b01ca5f10c6219453992452c0558ae431825f2ae558a6018885eac4f2e2cb065625a61a4d3ab11d47723d155ce431803f2ae5588619d8e4506f1587e09c92109c73218c23c8e38ac3b2bcc75e561b98de4e54638549fa93e21927d9cffb1f661f42b0cd4d1279734a49e55617951e36a2b02d60505fd58563e689150f91520ea4c847929061f42b09c19529ed5846193932cac1f506c5f793a327e24aaab06cba12ac1582e438882d0c4641bab04c03f2755581e13b8e7eac0b0c2c17e4e759cea46cab01d1271ec1580669f8d4d271957fe19390b2ab8b571463855fda9323f1aafdcf61156957e67b09122abef0cecafacee71f8140ce5f28be7248640caaf9d03b1e7d57c65bc8b8aabdf54cc99350338dd640caaf6d3f116ee2fbc5c58bd92bd72e84ab08bc4abd3455ca0a52bfa57e5582af3cf391039579643582af064e3bfaaf1c2b5280157869699477075e572a71cce3910c53f061bc8375055e3f02aefcaef1d75577670c8ec121654c9e1bc94d1264d576e01e832d0605576605094b4abaf506c8ac93a318ce575663b912d2575574e43894a91dd9574604990c2a1930ad486455cf8e623fcaae6d4d11d81493e9279560ab970c1c44a8304ab9352643e9511ba2363fbaae3d1592746485e90b9152ab8b11242258e18ab8731bc94d8c70ab831ce48d355bf978e2f647a68beea2ff013c05d917eab7b16fc2e89510ab77459c28a55b981424e42759c70d0d561c1275cceb920623acaadbd0291d6556d69c88860a83f21c4416941eab671aac3ea4fe390ce20d47f155b195a208bc56955af90d2179430e90caab5b20e483955aba6864212876c5050b1e43b2ad4c0eb05fd567e7a3959ea65342c48568faf2651569e31d887cab4b21a42f290caab471cc48d355a190ca1214435559fa2964ff26e7cdcf1da53a762a288351d39493e5c1886b16de40c4927559d8e224342a2dd1592746516aacdcff1257556661178e18ab2703b4ac95597a4863864acacbe5070e2f9a95fcb8310d62de45c592beab2703ac82a55919c4e462aa2dcc6718a231dc631945b257534664368dbd1b7e1724971553790da1a5ca9b4e6f896a41caa02cffb280a385a90ace271c3555feaa9957f1da54abe2869054a44b054c97e4e978f421e9443e5495a6864252898d1311e7d552625794e1a8b221ba7b9cf7329c1524ea4989c32a92525474b9225255e48547378bfca5573dcc95552139ee6484a95ecf7325794b067b9949325814b5eaa489c325ad454e7b991529ca7524caa489c3292a) (ReplayFast.packedGroup 6 0x217c12f8fa09ebb342468180971dce0dd2b8fd71f1eba352c6a1835aae3f34ec6a0835aae3b217c2a287111da55c6e6a68d4506b55c66247886aae2f4c34a3c823321955c568eb8e16ae270efc15d94d0ae23218c42f803f267e4792b87d3271f055c36757913514f6585c75d570b90de0ae41ef9398ae1331dc95dd12d25755c1e43886cf20dd5c0628487f10c153d2630d9062a06f1f843e5566b90c20f14068922aade731743bc8c5ea12f2afc98e4e979d2e31bab28d65110c54ece43089ed251644aa9d5d38d10d55b3e4388f0320dd496e5428a8710ca496cb67506b814615ec83552fdab0254aa999c3a92665363625a80a11b193d6e1ad834106b60d5c9f383930dfd564e1a0833b0dfd55168f493312a893b6e43886d71f755a6e22884612d36117c9ad8edb10e20f6c1ec959310e2117422f969b26b61aac228846110ce218c76d845723a63d6c97e8eed27554bf622e846110e25a6c43188671eb63b6c22f935b0e2a1aac97e845d08be0cecb56886aa5fb3dbc37f93af1ee221ac1a092fd1ff65a9c9d98864ab2747ec0739593294a03bc1fe83f91ae54eae07d929523d24154998834107fa0fe49c583831dce4f2c68d93baa5fb1184228886925fa21941fc93aa9eb751e430e8f5aad3721ac1ed83d92d3621a47ce845f2d3621a44328461283245cc822569b90e211741ec845f07b64d6c3558edb0e2a5a6c37086df2006118443288712766425cb79569b8dfe4a548fd833b2d59596638a86d72cb14ece1ed83d91f3a45cca0c90449db721c41e8886f07b6117c1ec91d310be4d6c76d83ab07761aac9d988652d3659ac3f385e510d61f543fb87f9206e3c7438f88670c3a38d476f8f49238159ae43293b310e2217c76d83ab08be4d6c35583bb08c211448e9886310ce1874776966b261a097c94a90cb1ee24a227a4c67710f940de42f8861206e0f2443080551e914a263708ffaae0721c442094c6acd7217c82a93312d3a0ff41fc966aad3721949d9887110be3b6c1d5845f26b61aac23083d908ba114407a80df294a21aca0c969b01be21c41d5943f0d564a5437080f510ce21c41dd8f711ff6196cb5592371f255a6e82a93312d3a0ff41fc966aa4530d041bf938aacd74a541a08ee727154ece43283db07b2217c4348f9d08be11849d9885f22e621a29d9d045283221aaa71d0030fa94eae43193ab25fa464c1fe938a9db7217c76d886508be11841ed83d910d245cc82294e327653c1ea3c8f069db73b6c438885f06821b8436f8ffb0d9e118422888652cd6217c22f887110d6219423090972452020c95490452b4a0314a0c522990be17941ed83d924523e74865865b10cd48a622f885f10d61184a0c9229208a45ccad2566b90c6219c30e966b20aa4cc4b4d83f92525425e30e88669db7217c76d886710e2117c435846107b60f6432d95af1f3a45cc822941910c93b6e438885f08c211448e988631db621c422f885f26b6118422b845123a6219c30e91a9283e425c431885f28a22194b819289010a3da4944918b2e024acab81d1d323520a9c6b9509790ca479c43191a3212e056494980451ed13b6e82280831db6507c4334edb90ce187483791a9067e3b6c1ae970310c95c16a2b8860ae070ff48c99096ae030abc4354ea983d601347b4526f8cca2094937525d9fe249747548c74adff219cb7f91d32d3d5bfe438886720a21b3c73a56fda3b25aaab7dcf1f23715be63fb8f5ea00f05cc80356f782da3f0aa58d4b1218d5bd63a79090ade7198486556bd9ffe5af2b78c7f70fa95bbe399886eaddb21c4837907328f248d2b75cf1f20dd5ba61a38ebeadbf0c9cb6f56e79e8e452ab72c46706564082b71c1671c315b860c8918b03c95b7e157907eadbb09dc826529b9ba24a6ab6dcded21155a7e438861d1dd9568ea1495a2aad312b4ab44e7590e2187441696a89bb741746ed8e74aaaf2184aab969eadb312bc15d94d6adaf198486556d58cc2194ab68c1a52da15b4eb578e1500a63bcab68c4c908c95b3e0fa8e189b1336446c456cd809a3d8ab65c86d2d931f8439c8f909b13362485456c796ee53245c8933522862f74ac791512bad505ea0b8870ad8b3eec43756c384464b4ab60ce191d82013419256bf8e42412a92ec86f18be3c9c92e541d8c325072b57c1a92d5d5af67208e66ad77495cb5cce692c2d56e6430805504ee56e2966d2cd1c2d59f6b0e967c9ceb1e543cb8e74ad6f4c8402a9060ad6b027c9c65229a61a198485e55c7ab8e4c6c91456b38cb6545c865503b88e2401292bd12924ae36a2918c5d1246156e643083c92b7156fe5e895bf1dc24fc474a903aad63013419693baad5f068470a56ad877e0e9ab55c61d0cb6432a881c7df0e62440ab54d071123241ba820c86102464102b53c65d21955a9656d8ebcacab526423c96550fa559f698d967ca4532e3c91456a3ab763a3ab50c6430f915a7e0988e18ad3b3414b4dcd031a0e4902b4ccba52b1d5a5e0f393d4ad2b1b2c3e95609ac12218a75fc2e3219158ee16b963aac1f312499a8bdd229e4ff4b07562790d62e0c81896269c6738cc75f56938d561f32b48c65d0ca55a3e55f9116ad1b3af489f568b8cba38fab44cbef1d295a1eadf8e94a08f344c823568590d2066c7845683a8922e3a914cba524513a8e99a965c9d6b3ad475154899402))))) (q (q (q (ReplayFast.packedGroup 6 0x2094bd057ada0c6028c13684b5042954166ae9504af6721c4bd986b30d625edcbd688610d561ad4bda87c11e020e84435874510de5da4731839d07320324a0a885f10ce45c425793d09e034de443357b58df61acc35897b51e021ac435996b30d6a0e84355886b2f6e5ecc75f84b52f6a1bd4bd286b30d625eb443097b9073a0e64b6b80c901aa4fac2c98591282a48dc7109429292245c44335491a7a220f441c921b2922394487b5491a92205b443256b390be032443485e52d66219a780c81d2952219aae6c0a3200d5246862934310ce52a4a4853d190d621bc9e895cd02e20aec8e78f011ff2345c99350f7835a1f4275fc29d1d7d5ed637d97a50d661ac4bdb97ad10c221ac1d0839d0d6a5ed425a880f21ee1acc35880c910d21794b598866a1ef217cb6b80d52f52505491b8e21285243dca1b80a306de4e34bd18864af6b1bec433890320f15ecebd286b30d6221b443897b328ba217a9a6c4b5218a4d340b295f4adaf21a42f28f1f2dad5ece06488690bca5acc433545d90ce172ca54866b291d5eb606888690bca5acc43357b98d621acc3de97b92f5a21c2bdcc86101a221a4b598866af5b1ac435997ad2952219abd6d7b72f4a5eb43de97b710d65e941d086f50df61ad4bdc865b10cd5ee68658eab0ca64fac2b6906328523884bd49414af5b21a406a87bb10d60e8437d839d0d6a41e425a97a9282a48dc710942921ee50dc051836f271a5e8c43257b78d621accbdb887123a621ac35886b32f4a1bec06a80d301a22184bd697b928ba475443687e10fa2400cbd984b12f6a50dcbd757b9af5a1bd4bd288710d621bec35a97b910de0324068886110be4fac2c8859301a603548e9886b073220f44208839243612d4bdd886f096a210406980d523a621ac40797af0fa24114436882b10cd5eeebd08f392f76217c9f5858f0b1a474c228904510da4b8c8d985c726e63eac1548dfd282638c42fa90d0af771f4480197af0c46219abdcc6b10d66474c83c94a910cd5ede43485e52d66219abdad4a910cd5ece83c94a910cd5ec619691ceaf5f035480190f710ca028c1369157282a48dca8257ad8192217c37a97a527d6034443085910b26034c06a887123a61bec3d797ad23aa21bc3fc87f72f5e3d7cbd0900f10cd5ebe35886b320f252a443354f3904a53cabd6c6fb0d661ac4438886d23a65eb44158866af5b41bca548866af5741f47338d811ab25052bd4c2b523415e96bd288690d661ac42f296b310cd5e9e6c08efe9bab3b0477f56ebadd621c2a83d0132656541abd2d7a5282a3884064885f0df650a46e98dd5241a219abd1c36706d24e2613693889dff21ac77f889920fd5e961d083992f4a032442f854510cd5e96bd28e23235e1bec8e98d7d06b21acc8d497a310e15e96435829b1d7d5e8ea548866ad535aa443857a18cea4202bcfc86b0d6a40eabcec86308e200fc1da8f9705aa4cc48fa829b23bd5e6e6398ca92b355a1643484c92d09569e8229204aa373fec70b951b23ad5e3e43190030fce5e3a6f2cde52b4d5e666a28d3b042d5e5e6a68d41042d5e5630e882b20f55e4e431866128264212bc8c1a50992517493a561f809a3b8a908d2112c3e04cc7cf532390c619ac991578f8b824b62bc6c3ab01060d62a42d18b1c325214771578b9c32462c0fe8e5ca3c31abc7fd91e0af1311c49d4578790ca0694242826d2dc53fd6135812d1c59575e21c8d9718922f94aeb56e39ed2404c02696e2a657404c68d8e669d973b2c114932aa0b7416c4808ff4ae575cac3e65785917a4282bc1c38306b95e067208e66aeff1f8401f8862a1fb0ae487e577d90d6122402a972d294d5dee43184712c115de679d83bf20955dde39c958caeeb53e49e58360aee721b42e5882b1bfd4de6434861d26f25aca7f2c35f235e3f94433577190525c1aa25c8670c3a219c2e5865b28955dbe8d79344a0db21841e4906caedb0ed401d94f0aed7172c415908aaa6311aca985769856e43f291cc5e524713ee643080a11f715d9e5ef915127fa45648978e33226244b463b8c672746506cbb2cf4d17e15d8e19e829b06bd3e664358f3b1f32226477f52718fe649c2bb0c82b10e15d7e79d83c10e0152d6a5a8e18a14f429c875563f865a58fabaec85f0e2a4822badd4791db15d666c5932caeaf0ecc24d82a706c15bd62ef96f4aeab3bcc8098d1b21495d4eb8695deaea3059c809974f9ada46aaba6d1af255241daba5c2a106114d8e30e9362ae9346bc1ac57478e3e21f2ba2c6cf054a48a27bbcd291eed5d0e19382af1f321c041db932cae830dfc1579290ae7f172ca2957219a8a5c82b9ed733090a0644b9d95f51dce0c5c9c6904d013e414ab70c1672dc15cee0f38167202547be432848503225ccc43291ef1dcd5ce6436846d29f753ec436570f90de079c0f5918b05665c3ab9bd3430b964252b9acfff23214d464159350a3df059c8f753518dae4d42b99c86503221214754573190ca121402a96dca7b74f6c866572f90d6511c732907d2e5b2364847572b922e1f2a912c86308da4892b94c0410a064d6ab93d30d04be4342b1bc85f076a4cfab07d33517ba2fc48a5941b1c862f14b078bd917de58da6a3cd471a760dd2b92ce151dea5c8e9879418a7374e6c1ad57219a9a4e6cb8d56bba26a21945398a7b2d754cbe355932e9f43) (ReplayFast.packedGroup 6 0x1bfa924c82b2491558e432956305aa21aaab1c86b10ce51e4434902330a2218c2389563283e121481d8d5d1a5a5c5cb53919710be5cec1da91f526f65c441538d34acdf0b544354d5390c611c44339479204621a4b8b96a710be0ed48fa803f26f65c4415393311aa634d67428d3522c2081cb374d2da8f21f1c2f685eb2d9e3c0cbe0882b10da0a9c696969b10ca5fbc42f865d235a1794431954f2ff64d4cbfc919307065b8c4354d2d8dfe0edcbf98d731a5a4112c28c8690bca5aaabaac6e10dbe4762c1fd5b1307d5bf6b7e8868a83f21ac43386cf10d22194a0f8e7523a64142b84cc6722b65c22b57c2a1060945fe7528eaf13d645fc4ea54418d9e5102b85c86510de05cc241970b01325abcbaa584f9eea1c02c26c865232660cac25cf9f272a5462c24cb6f2d8d611e14e90c8b08b067417090d8b087027c803584190e21cccac0583fa75a3894a948e18b07b21b439893ccb0134f9c8674db19b623dd4c04535da6ba21aac1dc6ab1ec960e606f80dd06b160de24790a0b06b03140199722b067219480988991e253d962f2972ab06360c48018f650d665caac18c7470d621f4a7b2d0031eca1f42c17ce1d1c2a21940cf918ea42b34f46a48216a497492c90a925ab05b2194243817328dd60ae36f86e11e06400ca2658298dae509aae9c6b10d66574ac0fc739303d5826431818d2c11609ea8381691c316096431886d0b961f846ff90032db5608e1d592f2a2fb45f443852a588e20b5495258219dae5c0aae3cebd2b8d45f68be981f90565f6a861c081011e430aa5ac2dd2da15cfe3f8973ea0870f348214f5da35e38fa6c6c4b51b1a3d74a5a581d9c2a4114abe581b83ce05640e75819a93612d4a575495a1223bc4a4a54a790d60f2415d94a6b02f553ca238ea89bff21b42e587e11bfd4b469688e18a897512c2e58ded2ed54e961d493a4b02b2afc84358139ef63ec2c08cd3d23e15cfeb9f886ca84f2104a13890320f143ee87d9356b01f2f14bb3580da7e23d345f7580ba8f2419ac04c5e323ad601e431954f23d2464c432580581c603a41ac5803a92e3a5ac00c61d0cba46b2bffc86b055e3bfc6c9952caffb09dc02a81e4aff72194242886aa593219424192c8aff30a9c3e2969b23524052bfbc53d1c2d4d4eb4d87c526a65fdc43885ed0bd63c0abfbc2a52352341c6869016afeb443c7675353ad365fbc42f87c50f8e179443185ed0bd65fb49a98f0310e14d4e152837f08da4d7c37f83b71fba5f7c19f97f3208a3854433958129f55fce170919aafe346e47818870ad3721c430e8866afdf5fbc433861d10e15fbe2f28863007e5fbabf5d58110cd5fbebf7833b0f8a0d048d4833f2fd6179443288632a9e11b4bf487c72d36219cac097f110d61214bf98d0b054a0abc7cb94fb2162414c9a957f390ca46a4431846d2fd2386404282a71ae55fc61a09382afdf179443288632a9e11b4bf497eb0f8a1f1c2f685eb2fde3c0c43857efa3524a5494957ed9f5e5b3abf5d7eb0bca219443388710c3a218caa7969d10ca07acbf68fff23215fb6794886aafd72194026886aafd3218c0ac81e72ca15f9e43892fb283d5f964388f151f755f8e29d854920c55f866848d0306823b9c9c6553985aa54e2befc361076e0ea437f576f87825332727ce4f150a44dc98f8a5f14ba2314543570d90be0ed438d4e87a21e3a1a744c85f00823a22a42d48510c53f1e1688fc6adc75b8c43257159eea5c52aabc5952aad5b4eb698864a22f3a7c88b557faafe217a74fce9f2e195c8e67d9722a4531b3c91457539d3e5d4abc7cdbb2f1d47866d891e0a5534aa4bb7576baed621b26c6c8411b195bd631296f49d533aa4432573bae762192937c71924dd5b6624496d8adbf5b7c43556abad5621a2b72c2d52dc95b76b6e8864ad4f5a9c434503b85aa40eab2ac4712ca95ac6b58886aa293452442f548388e2520abeed4470ff95f6e438907b122641ba82dd05b10d15f6640d8870aed30b44bb4506b9ffe41aa90fc2e9243d4c5e41393169c8f36d472357d78752466aa13d42710e15f566838d0324b55f4e434861d0cba432abe8c2d310d55f3e432818d25955f367ff8214af972ddcb1c9120af931b84906552b9f5e4034470952aa40f4734bae9206af8f1c7caf34f338e461fe479957c5a9325caa8f5c7f723d55f0e07c9054af83474ca3c8faf2d9d4ffe9ff8860af7f52648ce55898f921f2ca23949929a6562482a4dfd8e3e37f2bdec2231c8937f678196cf0e0a1c2480757bba0a221aabd7d18b2ca15e8e4158866adf73c0cb7d50f790ca01247898d250241524625684a728ed5b5e773952cabcf403caf35071a952483429e97a58ade554a6add1ff240d34566c28d151ab55ee63a2886e9a3b41fc68e907caf5321948db97869d7f3afc43357b1807a5ec275fcebf10e2217cbd9886307421bd437d839d07321ad46db8e1f1b6214f431186ab10d65ea4bdc885f0cba434443886b50d56443c8c397a4af7321a406a93cf246e5054bdc886d08f20a9c0a9963f201a4d348384ebf90e25ecc43183a10df60e6435a86ab0d661ac4a14886b2952398c710906f10564ce44368d2b23363afc70a57b990e25d8439c96ceaf4b21b4b59c7392b013f1e14d8fc7234146368c68862a7a321b4399882b23913c062358e5eaa87550c72257b58fde)) (q (ReplayFast.packedGroup 6 0x42b66b38d5f30653836153949910ca092411d82371c1a46746b787e121593836a4c900d30de1974c2a82a730b656a4abf91af0c3a0924121823b046e3b047068499071e367ca5f835b06825602706ce0d1ae208bc3af8fce9ae3526415390c71e1e4034432865d0c3a35c4af083b705fe397cbfa956f1c760d048df9555096a21bc24497f8abc357848678ec1240a53aa706d86f0cba5264c2a82a730b656a4abf853d049208dc7069499201a08dc12690d510ca18741248243047647b4c2e8e63293612d4a7051eda932403411b824d21aa219430e8249048608ec8f64e0da18e52fc3f0958120aa42541a082f52ee9616e18383b72bc155febfa957e9adf35bc6b29832a3db538425a948728b21ecc43791ed091205cca6954e1843a4d4c0b9923529c153ae1178fceab530ed4ad45205a21e17dc82a55e18606443c81090ceb0df092412185910b2661bca4c95e110c6179433087db0fc21f9415392052daa19e42b8857510ca21f4433900f29d661bcaf088630fb616442c985e504864814b6a867910ce403c3f2887d0aea198411d934320ee3f3c2aa86412a8e616c6a791aaa9d7431c8c794eb0cc217942aa855721d2507470691bf1a6a3c0aa75d4eb0c82439c7e7853d0b82616ca148700a9d71794a7585c130b64242a75c2430476616caa350918e021c0c3709428aa8f1c0438186e10f6650a4aa39090b01f3174654980ea40b187443355e190ce57843a2920504862194a758e372a96505414f861d293a4322a75c865240a6154af087450c3a526cc379499049208ec15394eb1f8e0a9c30e83b707526194a62857521920d049d24fc7860e0c9ca4e91a129f23f1c1879848a9d7090c124986f240a6154af087450c3a526c43294eb054e552ca4c953f04765054b1d861d0bda17ac7819078ac7753142ba963b10ca34dc695939b1dce059cc26563b9c2a3874029919b2c7641241db93a51d821c041a08f032e421ebcade91ab1bf63eaa71bc61d265e1c542ba9865298961268c58ee2a9d7219490298552bc21d1430e949b30de526412194eb2a7e612471b823b049221942448fe12d8e34dc6958ee727355b1e9358e149c6f054c87c5849a93a5112af0d86f293209341248243047608dc43794eb2a7e0a9c86a886509125fe496584ab094a07a4af054eba40a61bc2c985910fb2219c30e94eb0c8e1ec4c24900f0e4638daa75c249048653142ba932f29ee49b4a0a58498f6a41eab0fc86503d6587a902d205053e0cf48645205b0aa090c432954b30c64984b5d824d240a31fc539986f0b1e16349f285930b222ef4124823b046e3e74a0089d513d6612482888650912526441e8839200e4c0c9358ea9013e0264a7558499c9e2ae49739101156a409c89c913d17f212d4a4c886f18ba210441e883917a22afc90d9303210e297c8ce8c4b1d7a44fc433985f0c3a5124c248f4d06825aa4654900f2d8e1f645b75849b09207ac01e909cb0933d345e88bf92bea32a47909848a6234c4482a8ee71a1e385469b8d312719618eb749414b0df2194c37986304865ba4aa59414a02b0a9c80a56e9853e5ba2918c33b23cd61bec319855049a0924121823b046e61bc437923108f25bd432485e510ca467443385ed0bd61d14bf68865054e11e4aed9865076e0c1c8cd8ec129f234dcaa58ee71fba3852b7ac24d30c608ec121986f10de3ccc3a285930b225bd481d8864adeb5cac81c944d0d623c7c433865d201e4cccaa858658bda17ac78187030dfe15bc90693dea6671c5c37895e6a4631c543558f711ede3fec43292052e5561beac38864b0c7618c30e8866b0c7618c15388630bca0924121823b10ca61bc2ac8557221e13fc2a9923107524ccca099315060948c643186610bca194c2ba856d10ca1c0c3708f031cc641449188fab1c566194b7a8e41306646ac6b6978b045e4392c37c8630cc2179432985750ae215b44328249048642149a1918f30b634d4c32586d8bca1d147b287d508d661aea238464b0d33b04a985315b0ce21bc936848902e650547339315061e100485158679d7e5caaac3c48902e65b64b589586b0cb619478185c110cd619638186fd0aaa1ac48318e170b82219ac31c8630cc2179412482431df64d0cc31861d10cd618e32988650aea463c9979415053e5ba2a1bc53d286d61862849084b0bf4b5c55591231d5e495c75d88672242445cad893ad1c56496aa0ed41d10cd617627f910f20a9616e06a8e7b308e5052c2cc74520a22192c2bc6270c4a50a2c2ac86b2dfe2192c29c6770ca55fe60b99018a6a73b0404c821b044a35349699569078e0c341b851f382a247cabfdc8652076179443150ff9ffe09b487f569b85520a9c8414d358d663fdab88ca7310ca217c4ea92e7220147d6283850d1c36564484f4d39a88e4eea8d4c47105aa54fa7b6c8690bca3db2bc1c0852f05354e153963eadfb1aacab853798dbe1b8443491d926f14cde7d7882b266e35ca86fc2a9054e21b48d9873321bd507e720816d1c2a387c8ec8e171dae3bc2ab1d56308c6219c4348865283e1b8436f96fd1ff6354a924c47110ca1214a9f973b2be9507ea0f886710d2218c2f296aaa83f219c434941f0bca5aaaa0fd41f10ca11c443394792ac6354c924886d054e1f148d4845d0f8e53ec69697f326ca53e469c8e15286a21aa696c397076e) (ReplayFast.packedGroup 6 0x4c848265855b0aa432435a80bd2012217ac2ac861277a21c2804c7151bfa244438053b99e064d7ac37d58b10d54326864887110ce1874c3788610196033412193b930de2184121823b201250f40b89400a77321bc3a29819277205b443253b99c2a4ee443550c9b0de218406580cd10d643249dc8e14a1934324c2a986f10c203444389145054e02f4124824304763fdcc2b986f10c203441db823b04860924c2a80bd10e2451415390c91fee21ac1e48d7320220c9c1578eff10c940464358867202221c430e85e50e8a5aa483c84b5014252bc10d8d4f1a8a480c806501190de404480458578dfe615cb8f901120115c7e437874520f212d4a57816d10c93fde71085e510d6217c43086e106823c0ca1484ff1fee0f24990971f2bca50141db88670bca21ac991920323c1501671086e12852217c78184ff0bca3fdc36b86df0cc2433c380940510ce18748e091750e5245bc74551e190de529c43250c9b0de21840688871228a0a9c05e885f0cc221ac99787150d5637f49d88f711ede24441a090c910ce500430e91c11c4245d478194050e5247848b78e8aa28b0a9c431886b10e261bc43080d1017a217c1268249228a500471083c9305e1c543558dfd1ee23dbc7818ffb23c24c84a7d949908da5a4cb9594471cee21baa7dc6ab29f61f7cb7e873930d61f52c17c86b30de21841218249228a50041e4886302a621c423c982f2bb653ec4378fb110ce61044158341269a51627d8c61d10cd45169dc886a9bfb1aac9af527588d649d2c17c8632afa05bc43257c5854e0c1ca9897c4ab57526423587d0a6470a9c18393651d824c8c0a8957d1aca106a901c745294239947ed8ee31d8238646908304b0df21c4c37886a9e2b1d547318f152405349e7d797daaabf059caaf586f848661bc42f80c50182349c934886f10ce4ee470a8e212b56187479987450d56218c2f287e71c6a47043ea86770fee60bc76f8dfcab57552c4324dfd9bfa21f2c17c5ed10c61f9c32d982f0a0656aa9c1c34111ba4e0caaa83569a4f219c693985530de217c70688630bca0ed415392ef046e093486a80c90492090c11d861d0cb6470443285710aea45141538249048647cc7ce833d219145168a28e21231e4d0c7d880e3221e51fc69a908528ce52643d990212fda441476083572ade3504a04514590be0ed415392ef046e3e748a28e612aed3ec642f83b5239e3b04730c137010a4302693d86f10be383443185e5049208ec693910f10ce196ca3f88651cc235bc85681671e1e60cca4c8fb09cc36154c37885f1c1a218c43388650cb6349c88780e30bca0ed411b824d21aa0a9c1248243047645148c7816d26863984c19908503f252648108ec11b3e4b4c24795689f6307d47d85145b0aa187407183b5054e4bbc7ce91451dce3cac1a09555287a21ba8a2c0e31ae5349e433986f10be61541da91cf14020a9c4eb8249048608ec11b861d157e349cc2a8bbd20623abc89a9137227202f44f596bb157244f45b78e0d14ba4b5c55a90272282421c75e931b228a3d1c1da91cf2c6a29cc193935b18fe218c15392ef01922fe4124824304764aa40428aab18965714760925b223635bc85691f3222e2de47f690ab1f3a5324b06834f288a4cd4c074d27a182349c4328167306635b48d54d279d82349ca408d491a7a0d5c1a08ec92aaa21ba706c3b5007e461ac37c86730de09341248243047619744328e0d30b20a9c77d986d01920ea4af085e5262a0ea40648249049a219477d82a70cba090c11d853d30c6552c8c7816d2686421496d9793221e398ca508401239e3544c3390a2a62b5fd4abf9315239d5786c2a985930da0ea406482a710ca1974c378249046e218c23c95db233a55fc8d792f2a1470c3c851586db0b20a9c32e986f30da57842f293df10c614f423c95a92afd578611b823b04860924c2a8e0d30b209344328efb30da1accaf08f330e8a2e0c5398e4f22724984b5d8ab9227a2fe48188b6f0cba1874c378bbd298a40e43e88abf260a19dca239141228e3d1c999966317a23d348a594bf0e3e1c0c1a08f03308e3884a008f9d13d63b4cb8891af210e3af498d8b8f174a4cd45ee8bf12836390cb5886b30c3a1d1479988651df640e4a62867726661974a5f871f0e063c0c1a08ca90fa2511cab48c7f21aa5fe4ac38864aff33174bfc876f0efe31c4a619644aff3526c9a9939b1a1234346b855e190ca561c4374d71a36e5b8aa5fd00f2aa14cce3859332a55f45c4a14586db0b23834432865d0c3a61bc1268249046e414477d82a70e8a5cacc3685ed0bd6218cbf68f0308f2576c37f919d2b523b9cabf96f1a35e4f9a77dc46b090a1192c2cce0d10ca4c5cc2c986310ca090c124954b1df5616638a86ab1ee23dbc80d8ffb20a26164b784efb9df64d0c8c74e0d8cba61bca4c8e0d0fce1f643f1890b203603244318249046e5ba438a9415219e054c957501b90ca1874997935f0e461c7c37086df1ff6531482898590cee3ce4807907a9c1b526432e986f049a0924121823b046e0a9cad4957f235e14f4c2d832d1c1a42b4760901b081a100c86a949910ca1874882874520a1406e9a19855054e1874121823b1dce3d6c3d9942926a6544425a8e412035598e36b96629b3f12641c78356a6a75274773939aa20b0a9c85891050932526cbed84b526a5))) (q (q (ReplayFast.packedGroup 6 0x60cc6b68bd1229640c45c188651556399c995805513d65c4475d91231d7a4c6c5c78ba5266a583c5ee962717e22ddca0d91211c8656c4a8395c5055e485caee93a307e2312ac0cc86314be55d4b019245221e3aec75e931b171e2e94b07962716ee5a3c4f581113032399c7ad9447235e1f2476785ed0aee519a6bdc237049a43544329225048608ec6bd8111021e044ca008d851b0e36041bb95011dfe41f44358d9d070636b476092d304463baa6bdd261226a44dc89c8aab156e44f4433885f2d764c145b791411e9a21945fc8bd1244a474c1268249048608ec11b89eb2e223aec75e931b1af633fc67d8d851b0e0f641e98d8101ae31fc654969f18ba03644358b83177a3a648188b8f228e3d1c5d2914b266a583c5ee962717e22ddca0d9213189661041fd86e1157e448c89095b12c6a3a047cc8eff2736407c38092e92e3235fca144d7b90ce48948e9969f1af6387470a90f5244a474c433969f06fe0e0c11b824d21aa3d345de8b6f1556498489a9137156e5aec98297111d763af498d9139227a45045fc8bd1049208ec4358b8320622e3c8a38ba51e8e4cd48a58bdd17e2506c96784572ad25ea2967c5ed0d66474c4328c7f289a484ca4c8c4b2eee4b3a6bdd22523a6219cb4f8f4d177a2dbc5559261226a44dc55b885f2d764c14b888ebb1d7a4c6c89c913d2282219432e8bf917a20934124823b046e35ec11b824d244a474c433969f21aa3d345de8ca916de2aac9309135226e2adc42f96bb260a5c4475d8ebd263644e489e914114e6219432e92e713aa2fe45e8824904760f44471845f08ae3174a6483d118ba115c22f88e323a6219cb4f82a71dbe32a442f88650cba2aac7998bf9157e448ca3097cb238219dc2f2969f10be19742c785052afe3cd48d783b70e161c5c99b921b1efa3fdcb6757cb90d65f2cab48c4b30820fec9a28341235e4eb49cd54c990c6297c8ce92cf248a5a3c5bb94c917224cd48a18bdd1e8e45445f8941b1c8661bc62593a318ce457c43596b12c4e3f7c9f88c5118c6497cacd8c7318de0fbc1f58e392622411425a8d2b26a535ee63f886b170640c45c79147174a3d1c99a914b17ba2fc4a0d9213189620acc2083f730de41ecb6786e1259e17aca0587e10efe60c286ec7f721b95f1e86a91b7091e55a26bfce41285d5c664318479259d60264328e412d7a3c4c24791b6a42721ac8e988672d3e4354654885f2e222dbc53988650cba4b9c4ea8aab17f22f449fe93a324266024628838306fa0dfc9f8925b1fbe589c5bb968f14ba464cb718abf2e3211fc8918f7f224160268e9938318ba43d477a9217054e217c6378c7107de0fa41f587a70f5251847d590552afe443c8d79808a1eb34dc6988d2b2736526c43584b527194e0e210841f084610947338d1123aa34dc6988372b0df474c433969f105661041fd96cf068239648d7939aa75b0e0c1bf97a8af973d345de8bd110d62e0cb589031171e451c5d28f47266a452c5ee93fd17e24564a0d93a318ce31dcacd8c7318c631449f88fdf2f96589a815d52920564eb27fbc5c10c15518642f8c6f18e20fac3d387a91f5655fc8d785411ae64f941db9460a59f4b3c43150c99dce4e6abd2c85f0cba1b8429e8f492f4a412a912c243244a2184864886f206a2192864d22510c2032c86486b50492090c11d886b05aa3bd4438874510ca01547fb944702da399a7fbd4752a96218a912d22521920924121823b10e221ac1688ff730de4e0c864886b05aa21c47fb87450d6a61bc2f28fd321ea0b4c79988670c3a470476f867710fa1c2c6bf538390be3e7443382d505a61d1435a947510ca511c7b294990bca3f4c87a8f3328ae236430e91c10cee463c0b691f31aa24cac18b8315270638f436797c6a7070ed41538ee705fa54b407193829aff1c7c380586f8486218cc37954b10c961be431847910e243244358ff70e8a1ad4169945705a2092411b8ef51f3a34dc6988d2b10be4ebc15388670c3a21948ce986f1eb64e3425a949a9fef562c43552cfa33a61be8c98ee7007a47a2912d0c9074a489443558558a82554a709c86323b24b663f885cb25b148969128e131e76432435a887130aa1c547b78f711ff5615642f90c90d6a17ac121985510e217b42f282370c9261bc3a297ed10c64b3c7fb8f9d1afe360c6bd952d300a601a709d22530aa61bc8648d13049208dc70990c905aa406a709c861017a032c35a885f26be219c438874510be1c54430861d0cba5a4498b8e130c3a217cb48865d0e2a532c280966d219e372c8ba872922de3a2a709d72b30761f248f59499288e3994b5e8e130a1a140482a96811e05384e70990cf1c0237c476f887c9fef552c432501bb0de432435a972b0fc61f64438901b21921ad4121887130de1d14c1d88632e561f8c3ec92250e3e1c8c68980c110ce18747fb86551dbe21f280dc85f2036219a912d86f2192344c35a82430476412c3808e3d06820edc38a87090e26217c05e80c110c24894825983b10e2532c2f186b5209621c446d9357299640248eb522590c6219ca2188711f021b7c9128ffb30ae19547fb522590c603046898249048608dc172935708da60749128d6101c600e497858578e8a47ac79987451dbe21f27fbc6530cee19e443288712a961d149ab8edf23d621f28a2c65b10cd60ee3f3983aa013) (ReplayFast.packedGroup 6 0x57cc7498c7318c631449f88bef244a2f62888d11126e6420ca4c918cb0ab1974c2a5351a6a2219291dc66124756186c3088629ecb39040f79832a47717943294f4980aa52f6432816f26a312247335495b01221b4a4a885f019202f4430887126a249a4437557baaf63f2a9a8c7210dae4d649a88866a92b525432e8866a92b5254c04886d0b92219aa4ad495297a05cc43254bd90e2602443694bd1056219aa5ec6d7301221b439c8dc11b7a090c11d8e6f043a52f4b7dc8670c3a3f3aa4ad80910da21bc398887110821b5c9b188669a534c8472093d8a5a327acb888860ab07474c2289582ad9b21ac76084892d9a4b42a85cd591ccd4bf6a23961eabdf35648e655ab8c8640f2bdfd447265552168b38e8cad5f0c9cb57519da60640e29b6cd6d30653f2ea4c977f05fd58063ee86650e2e209484057a790d62e0c72b91469a474c84a238e66af6f1f24a238e66a11b420c47d908ca44b2ddc9124d7b8e02244437f4fbb8b96182ac27c715309d4abe35587df2e5534ae7608d2aa6df2aacb47501f842a087469f918a9a570a84ae557c7a0923862bc0d7812815607ec0f8870a8c7511ca315225ac4e2f12c04c871301248948e997c7018234dc0698d2b0196217c43086d70e421c0c80f936f1a4d5b1655f9086af8f4894be380d523aa21bcc0491d33052219abe3d809244a1b5cbe398090dae489439094572d7e1c0c1db94ad26b25b1471083d52fca21bab62d22530121b5c35a96c523a609247ce8e1510be344468782a723360bfc43185e52daa5284b5e8867285e4ababe3c861019a475443797c71f755b161e996c4b0136024438861d10cd5f1e31386250c9248940669045285221ac1e497c6b013092411d98090bca218c4328d7b03ce21ac0b398329af735ecc0485e50bda17ac912886b077e5edc435886510c6034c9128249047608dc0f591e93066348c6ac9415239a5e9abdbc86b23a65fc4afbc3bf2bed3e1e43582d31ba9521e25a9486b01335ec06a922501a6475443780c910be41148e98249048608ec11b83a507320e841ce886b301221ac1ce83a107320e948e98e211aaa35647c38d591c4221ac1ce83a1074a474cbdb91ab28ea2194c1994471ada5ac473396df1c324c84b008fcb2fe13e1e4318f870d561bec83c93d508f246ac25a8d6d2c020a9c9b64f8790c621c443591d31f0e5cac4329447293246748c68e67264251947819079235612d4b0097ff29096026a0a8d7d1b026024bdf8d0d1a12474cbdb947510ca059cad557bfaf7e218c35586fb2f62572c83c906f08f20c9c25a8faf29a257bc4338e19215a4bf2bdfd72b2f7e2192c04d1d307320e841ce952d074a6024435950b1dce348c694963f307647a2c04c8632f6e51d4a238d1d1dcd56aea238ec7aa0e46aaa85d5cb20fe511c81e4d7ba44a09341248243047608dc6bd8861017a0334065904510e2542c2f2886b07925f1c3598ec70d66218443583c90bca217c330865323a6361c6c0972f2b5621ac1e48871267654b425697f121aa21ac4328055236e6024a4a88669d8f50047108d591e063b1aa85cd7b10c248948e9823b0142542c2f585ed2fe25414a008d871b024cec435550b9af621840508863019a4894065887123aa21bc82291d30492090c11d823710d60f24be386b308f2542cb7d84790142474c6c38d7d1b0254b41b7972f096a521c3e894590eba3b9ca998f48adf71ac4a008e212df654127a4c159215d5f1e065824904763e1ca238e651cce3564a0091cd1b0241f26bdcd7b10e15b562f296d49af735ec4378865095e05cca39886ab073446c96051cd9b0a344c70a4d7ba4c22fe491291d3049a092411d823710ce35ec06280bd018249a44f5904518ba32a4b4f8c7f10d647344eb9839046e092491288671af60314060904523a65a7cc1d8865076a5f1c19e964d1f3960e61da9839244a474c06280c12d3e0a9c8228249048608ec1a0833d293a55547ce84b51ae63884b268d59042a46bc04280e3306646ac0518f491ada50a4760923b1ec960e6435903116de3d345c18bbd226a44dc89c8aab156e44f44338bd1157e219453996bb15664c145639141228e3d1c8a5983907f60fac6258c6f27fa485c9d1941b17e22f7499a8ba5171e4c6c75e908715b644049199856b073491c4359031054e2dbc7a68b83177a2aac5e891e73072601492d89ff22023aec8918ebd26362e3c5d2960f2c4e2ddcb47912114ba58d4aad5857aa525902be3d69d10c65f1c07191e903ce4a4c1f983f920a95f1e7958ee72fd20fcc1fa8d72a39b21ac8e9969f0cba03bc07380eb239a0d0437086df248e3cac7fd86530cee5f1c3559317265e1c7cc2b57c786fe219415397c71ae65b8c1f99604a39b4cdc8374d7b90ce3ccc91291d3049208ec11b885f0cba21946bd86ab0e2a4c5c71b975d239a5e947b88f21265e37f44359593276e433c7fd871f10c61434280865323d23c0c33b919303ce07acade93831f8254b470d84b51cda3b7c7b390dd10f935ee7a68aab24c244d489b8ab710ce217cb5d930514e6219432e92e713aa44e489e8bf917a248948e9824d0492090c11d823716de45041538d7b1c420f6c1ea8d5918fe3174654969f10d62e0c5de90313066451c7a397c730321acca148f030a7a5eb483c5819b03231fc5fc91d328ea2afc8d5944710d6)) (q (ReplayFast.packedGroup 6 0x473479890db1b02511c25a886b077e059c95b526fb01221b4064885f24de469c8e99121049208ecbbf94470fee1fe469197bf2c1e034443080c910be090cbb08f5f20b95dfebfe8249048608ec798841f0842404c99591ab10d635b4afb527fa65e3c7482586ab2386217c38487130dc202f493491031ff6218486d87f710223ce433b86530caa219a95bcd1d2bed44868d3980910da0924121823b22424adc93f977f22f64cbc0688de71056219a6f3c86110da1f7c72091d32116420c6f38de10d2a1a447d5905d2642399c22b922f207a1f4cad586471ba6544a8bdd77f24fe469c89092b71c8221948e997fd17a26024436824d0492090c11d917b2f4a45ec8d39121256e5ff4c048249048608ec4358e4110ca474c4369833077e0b4c6ec91ab1f9235b4b5b87d108ae4cacafb57a590d637648d597a5300a3cbca838d291c564f0abd2ca731c9e275475796bb15724c1455f8e41295e27ac4309711210e3af49738b6f227244f48a09833235635b47e4886d1bb22fe44328f891892218c52f924503d6462c9b795971c564f0c9908d2926a231fc3e887d318ba17b435a92c32d6e2ef42f58f032855374e6e99064a7873904a57886120ba163c2c68fab1bce4f0c43356b78c8e1794b5b88632bca462a8bdd1211c822194bfe980910da092411d87e110c645ec2f585ed0f6e519c435983303ce07acafb517ba2f65e94435517bb01221b43f0886324fe469c89092b71c8221948e997fd0492090c11d823710d660cc0f3917b1bb23b028bdc7e110c607ac0f681e903ce3afca4c8e4123a64ea48bd87e11c820edc17d87030e020d0437086df0d6650a478f83b3075e37849cb9547055e368c9b595f4a2f70c1c1508dd91c315e96c04886d0fc2218c8d38e4110ca474c1248243047660cc1df81e71bb2462c1578f86a6d70f1c43d577fa4fe469c89092b71c82474cc04886d0492090c11d8237018a032405e80c101d603bc9978dd9235621ac7e498331ada3b04bbf86470bd617b48328f030ab61c0abbfcebf2f9a56ce8e98ebf0fa21144180527fa34e448495b8e4123a660244368249048608ec11b885f018a032405e80c11bb246ac7e4927f0c8e56cc8e9845729423fccb0a87d110d61ad43f0977f26d64cc46aa8ec11c2a35f481055b3aa0e56ccbd2527f90be39048e9886d20c2419493f93211cce3c4c22b8d6d1fe621ac760917b1fe61b8436f8de529421f4475f977f275145ee8bd870326b23a34701852122c65aa441488252e1956ce3ef95b2af4b030406291a723a660244368249046e21ac75f83272f9a1f4422882a120415f36a4c936b204235546be8e149aa30aa488852b79c8260244368249048608eca31877f1a464adc83080a304294ade32292b728b15d86121823b0492474cbfe980910da032442f976110d60efc80982d31bb246ac6b695071f820abc6a8505da0ba417c05197ccaec3474c1a59760a243469cc04886d23a612d4bca8866ac1f12d4bca88669aa34f2c83f576190c241cc83c94f30c8a4172a21c81126b1469e8d38864ab8f1c443814ebf8d6a0b54b0a51a790d6469c75f95c72ffa219c12686fd0682510cc04886d0492090c11d905110e25d843988f810dbe3a747fd944b20761f243e594472932494cb0f8ee72bea4e3469880991c325d0c77a83171aa2463aae3c8671d7e21acc04886d0492090c11d86b50d621acca8b905110e21cc441595c710da414439886b30bd65b3aae3d44b2b8e442c7209253306646ac6ec8ec123160abc1508da31dfe572c1e383bd076651daae3d80910da414439888672a2e21c441596cea89721b4433882b10c61f846ff865b28956016a2384851e5d3afe8d3886b301221b443891c310ce21c4828980910da1ccc30e904b0dc23b7cbca883d0d563c749978ffb22061c24389885f0fee56e443e98538caa614a8d3d1a710d60b4c06880c92ffa6024436824904760cec75f91a1282a21c439c833b10c621841df9805057621bc929886705a621b430e882b240e3a74afb961f2b8e54fac02c86302da6134a9651a1856a4682ae3d4472ca93a7625a907aa4a7059c0f39832a34f0324435980910da0934828873105a63afc8d3958d288e40ecb68887124a660244338dff10ce218c32d85e508d611cc43687392895376604c821510ce12d4bca4d69a356218c8c593d51ad2386401e909d2906191c78993211bb247748dc8214a72f46ac43187390bd6520c84a9397235602646a28d4d042a3a74a43939ab02b32a4c0a95c6a18b404c0da90c4a46705b48c781b5202561569e8858d30a95ff6433980910da5ff443792330e625602919c6d710e155eebbf94992af55ff6bfe926910bd5ff6bfe8870a6c301340f581e4a72f3864a4ac03d03d6427284acd691ada4252912c1732642348c7799614affb5ff4430872110ca48940b994950492090c11d886b095e122410a821d26a2028c69f9507264238ac9cb57fdb01221b4432922502e60924121823b10d6122402a97fd095e08549b08095021a35b4760908f2d9a0ac435a82d523165ddc431522590e26024912886d10de1cc4420936310cd489636b8870a2a33fec43687310fc2172cac687d1289a422ca1487732a2e530aa13d42710e14b0e5c19449171e450c9618f47266a2f748a893fd22b22fc4a0d93a318ce31dc8968f511d6a) (q (ReplayFast.packedGroup 6 0x2e0c244977f20622e3cc1390a92c36451c5d29102ab1321ac1699588aabb21bc934885f234e39b4c04886d0492090c11d932f01a221bca4f88652aca401c25781730132028c85495072aba365435a886b077e3bfa8d3d80910da469c8e9912106825604433512184760924890886f10ca090cbfe9007013205cc257956527ea4a0443553f5847609248d3912110de219412197fd200e34c46b08c7f24d227547579135226e44e4b5d8ab9227a4c1455f903510c227acb8890871d7a44fc04c8173095e5594438885f18be2f44c04886d17f24fd45de8f4d25122dbc4358b8326360aec244977f20622e3c8a390a92a0e586c5d29102aabb5574ab88d230c8e4182940c86510de0aec24492812152365ca83558990ca21ac1df84892dbe541a881cf47266a32a4aebd14b17ba575a6b0d4211a223bcaacfc6b5294d4a2638a91c30d565bf49448704b02b312455a9027228260548a3959ead17219c30e968aa12b42546b091aaa4ff3ce443e881f1039510e04c97e0a0cb219443584851a06341c02697872e5f3ddc9dd550b90ca21ac1e4805520fa542c8e653f58d9e4fd2890d12110e14e169c2972eac1f1aacae74f198fc23c62890d1a723a6602443691212c1e12d43b790650192510c93f86ab23863e04881527f90d649fc43282490476494c01f823704760924c04886d019202f40609589018a474c12183b52fd6026476097cd2b664ea418285eb0bca59546be82a128523e746ac8d68a4ff218c2f2944aa0cb583c890876f0ef220f425a980910da1e643cd8865234e474cbfe8249048608ec42f89d520ca1ad4435927f17f24cbcb008f8d2b8e4924bd592d124a60f2446993211a22013482e905f1dce356405183731a6e0cf470a52d1847660248d391d32492092482497fd10be469cc04886d22421e6c3cc960f096a1dbc832886b24fe571c7a6932f20621acc3588bf90d6a275475796bb0ef229cc43291d317a20934bd583c911a64b44af48c7f1e5a026443397e110565baaaf4ce4f15724c145fc8c49170644e489e932f16de45048a395c7177a3d1c8a593fd0ef26052bf5c3b52ffa08eca828f9d1b0e35f49c692ef1dcd376e6ed8860a493218c2f2944aaf573abc8e997fd301221b4124823b2f56474c92483412fd55eae63f93e92c063abcb5d8a7316de40c45c18e4f15724c1489c913d2282451c55f90871d7a4c6c5c78ba52b1e5ff45e89809189209345de8f4d22964ff4c0a527f8d6a217c43291d3301221b4124823b01a20efc4308fab24fe4c84bd5845727d2218c82488632ffa0efc8e9980910da0924121823b046e5794af48d551ab24f546ec918aabd30efca0a95e91b0202647c3527f81a25ff4121905d20be356493f506590be583c89087770ede12d48d3886b301221b4ae0886310ca5ff412482430476494c83280d1019652bc1e4932f0dfa35641a091cd2caa57ba832d80910da570443187990f3621948e997fd0492090c11d823710c23eac8328d592a76117c228845729465ff432385eb2ec1528e3ea87df0eb6528c99081d31f5a417c84e864501465194a8895e928cd528e11d824910ca494c79494a30132462c76082af29e65d0aa51d7fd2bd21bf4ba197e1231554eebfe980910da58549eb86472ec1419610a905d01464c8483293d92a7557bea9f95f4a9e70efc19257618bda4194a33927f814657a2a9dc6472c29583eb0791a6a7d31f847974f31a31660ca86dc6ab2205583ec04886d23a65e544335121a34e474c124823b2242583c06890db10d620f441c84b52c1e034443080c910be448443291a72ffa60244368249048608ec1df82d32c023cc4432841f084a4fa4ab292cb265654ea798cf31288e1fdc93d977f2f5657dc990927ea1b7436c3c9841f084210943fb87f91a465efcbb0527f82ce4172b07d121234e474cc04886d0492090c11d886b2c1e08ec124980910da469c93f886510d61fe43fb912123a6090ca79926116de5ff4c04824d049208ecaf795c7170640c45398e4f22725aec55c913d260a45048a387811e9a21b4a23977f17f22f446248bbd29463d1c1db93a522961c0437093fd0f7e50a463f8f552c066052a51d44310da58043fb91d3294646bc9d586e10dbe3fec433865d28165a4471f94291bde4adc38053aba88658043fb87030dfa1c2c3de8f390cb2194c6f78e3ea947510c25a91d310da219c41594a310ca0d0437086df1ff6512c9298ee7275653c2a51c6fd2cea1ebcb4d8d72abdf12d4a23980910da474c124823b046e217c06095ef2b12528c43688291c7a1b3c3d787030dc6420aa51d4a304760924a2380c12bde0ed443291d33012090ca2c8d5902ce074c7ce8ee7277649bcbb15459a88e21b46918dd9235608546b6950723ba3b0415086472b96512aa51c8652ffa0ed4124823b30663da46ac81671f3a3b9c6c38d7d1b025d8ca968313294553ce86d92690842109442f8d2328c6417443094f328b21914ae69060ac1f3cc420f8423084a1074809932b1bb246ac6b695072bff3b9c15095feab8f1b3cae3577f90ca587cb5888630d6a117cbbb52b78e163ce29d5c099275549be0428ec0ab13474c35a91cd08be1bf47c08e211aaa3564bbb86df1ff6562478155ef90ca4cacaf796b0a4ff44848d391d3301221b493f91a723a6448443297fd01a649bc6ac8425282a) (ReplayFast.packedGroup 6 0x4c6c8a38b8f1e8e2e946248ea2a15b218c8569696a48721b45f28be72486565c9b88e252b29542ea858870ab1b3c64ac694470d6a5dc6ba88e6dad6238626eacf3b1baa559e04c95670435505604c8d3f0435542ea85944723a6602443682490476505473693e9090a2192736c86324c3494c4325415affa50549308e6d2a16511c8e9937f301221b4ae3824d2ee2115c9f45771a3a621b479d9771177a3d3489a9137227240c45b7944710de2f44431946b157244f48e69135226e44e4a358ab9227a40c422a82d318fe2e0c5fc9603302947368e6844d2caa31fcb0186f917062fe4c0a51cda3a6219cac49581068257baa0ac61d10cd37de15a8d872a5939b6a85980910da511c22b8ff29d472ef47a68ea2a92b52544314d379ff61f22a85d5c72a1634dcc04886d2ffa0924121823b10ca5d447368d031a0e4cacb0f804d2dc6218c7bb93bb0d6a0b54bbb4e6d9e76219c30e95892be95d46ba88864aa174dfcc0495c71e765ff4124823b049a542c6c08e6d16de37dca0a94011c2a47347ce8bf910c227ac6889261226a44dcb5d9139157244f47b18df7239a571c79d950b1b023854688937f30125ff4124823b1b02385470e91d310de21b47bc8d0f27a612d474e8f372fb13d8e63f8f63065a2e0c818886f10da2f447ed97111d82565c9e99815096a3e9c5de53d381325f84c2088669a1f20ac4334df79ab2542c157980910da0924121823b23a65862736d50b1b0239b46fb8d0f2a160abcc048249048608ec6ac91d32c3221b2687d1d3301221b412482370476505470a8f9d1a1e344442f91c30d561c547338f6f27a639047fd8f552a22560ca7e4df78c3a219aa83c4b5295d58666ec8ec6aa17542c25a91d3301221b4bca8866aa17092411d950b2c3136161a09740ac334dfc43788612b8e08ecc04886d2ffa092412188671e7661041a0974129a2219476396e31ab2074c0b39619239a0c929bfd37f091221929bfc865095e4dfcbfe82bb0492090cae3823b1b0a3cec15d90072aca05ccb6c80992a0e37dc6ca8d831dfd361612197fd2b8e3cec124823b1b0e3614a68977f06f137dea688df726564c9a9bfc87110ca12249bf97fd0576602443695c71e761ccca6a82492b8e3cec1268cfd1ea639e4952823b04923d2467e8cf924d2571c15d886509122184c0494bd009a090c7a991d1215a536c06b80db22c23a0aa6ad7b31c2a535425a979510cd5ece68997b29ea708ec124886502de60ccc04937f09125ff4ae382431ea621940b7886d05765ddc431984d30c20d04c208866b0c33cec25783789ea73cec35a886d0e665b7c7a98865203a462a7a9c8630bca512aa6dcf3b074a0e8483f84af29b53d264328f4928014dfe9bf905110c93c7e23c85e510c5613e55f8ac6a287450c5c18b8ea9030154242907c9e5b3abc8934f1782e64d42a9ac123012e04829aac86502e64d52748c86d0d2a1e64846546794f6585a9e4cabf04124f226fac20b157e4f2656893c8a11b4234436554598de3e241f6886ca8ab1acca2a5589905612bc43787331d39429699590a52025342e4358d0b1a1a5622affcd0d1a0e57faadfc2af10d53a565e88bbd178a2f7cbb291551fbe3a549d1915b2b7d5676ace885ea67f217c7d58560a17742ec99f9544a2d32b2c56f4db59a3a4c9aa9fc6b52a7d55ee3ef957a9b77218c2f2944aa6ff21bc9bf886b0912219269fcd3f1a9a0dd29bfd7fd10de474cae38f3b301221b41248243047621ac15d84af10ca4b2cab281731ada4cac85493270682560443357b39a2241f273cc86b07c250848298d111cf15dfe43582bb10ca3bfc2448d931a3a38646fbc8651a1a05a476351a7877a0df4a96524ba972492aaaec6e11039571eae3955d301221b4438873310ca469c73697fd0492090c11d886b1bee0efc1d2977f2f663bfc6c9958d090a4dfc773838302ce541c8d556d786765b5a6fbc871234e37dc6dd8db49bef602443691a710ca557443895c710d65bfc11b823b04860924bfe8df722d136d66da8df528cd45a643687330fc2219c43685cb28a65dcca1691691d2137de435873310ca39b4c1d904b25620b54b7f8df706821b84b5895351e2e217c1da92a91e5a074c8d58dd91ada53c2796c86b05aa21947ed93bb1e5a0be417894809e2f476478b9833264239047aa9714aa6b412c37091d90fe221943309535309e3c7c2e18f5330c23d94b80573d82da50027dac86303d600f47da55c784760924432886310d6494caae980910da21c439991a71cda5ff4ae384852e66219c30e882b30825e5474e8df706821df43c1973d10d6219417383bf1dfe5344bff96192f0d5cf637094431c325cf42388ffb21b6530c6989742aeff0efc1d0952cab8f219c438955d301221b439991a70c3a20acc2097950efa1e0cae385ed0bd63c0aae3d615298634c2ac4c3bf1f0d34c635996ceb0ab615442f55fd8e2240ce2a28568ab2b218c92195952066462c01e93d5213a4d0cafe555daaba0924121823b10d621bc432905110ca401c6988d60aabb5574432905110d555764388a731c9e44e4bfe886f24d2275475796bb157244f442f8865234e39b45e8980910da0924121823b2aba2dbc55f9035260a55948038173013221844f591412e22421c75e931b2b120264437886502e612bc63f8c5f17f2571c5de8f4d10d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c3e69447294a4f4cb7e83b50dc21b7c435972b1e42474c3aa886d2e2a21bc92c82bb248e4c84760908ea4734d545b7886b30761aac91c91d32b15549621c963d2a494dfe89e937ea81f0aa4a07525795ce44d489b8a5d24ae601455c8e6b260a587279bd61d1cd54dfe9bf8e6aa7a71f9c687c6ab0f953d8e55c9304b02b03cca7851cd831a097c05e92c70ca551ae4f58ea52d75537e01981a305be537aacad2a910d94dc67529134a3b70d1c8ed56a195722ad48135355a6aa4c7c89b913910ce2aac55b913d22824c147588a7314f6585c75196a0ad2f05cca3956a1ad422b7a751d5b12faa52e4815527f854640829aac86b26aa49fc52e8a5f1d4621c293fcae71d5a49fc89c913d15562ada93fca731c9d495689c913d15562ada751cea305aa0b4c35a977710da11e446c803f24aa219ab50cabf15954956b5d861d1d4a3abc4f689eb13ae0ed48e08583265e4952751cea31572601498291409d4729cc7274fa7a26e601689c8ab92279606e23c981aa6ab4d5489a913722722aac55b913d22825aec9824f7990c227b49458e4aa3430cf48d057fd90d63a944f5886500aa0f24bfe8f78a6ab2aac89d887110d63a944f58a5d007e297c4328a7300aa393c55b913d1d5a45045738abf26aa2b2c4378adf0e8a58d49dd83b51f1e601275fd139227a2aac55b51fba4da47ea6c4d4290fa95bbe74e84af2ddd552625a9548a86350c46c482fca18b4c3412f90cab05b0b7cc164dd5a8ee59428a4c25f2291518e50085a113fd60b61d582d9007e3b0aad7c65b2b5d4846908886504f205ccc1692151f3d438e8718862a1a7217c1dd90d2a187430c70c4e659cca511c43290a1117a518aa40d48110d53cc63ed9038a81f21b43ef9452b03b615c9f8539386fe4e4a8efd1df3039581e43080552c0d37e6436940b0b8a1ddc84551e39ffe09b48f1507190be41c470b5403810202441a28201280541662559058af0b1794b55535590ca12240b9935504ee0154bc2585797a23f7a933c041007e421298ed11f263a499cc2b4dd79bae37e29e8c86d10561ccc9e88e1b120a503a8f7c8711cc63bb2814d24510c95586ab08b8320514d56432805509124d52919ce15006a5c926c2c38d071651da77dc2d5034a3beab0cd447090a4fa2980c0551e515e8e438969f1232508aa7bd23729ee3852950c86f28424a827d1c4c9267949f693e8fa2a96f511c9908e769bdb1fdc3ec87d4a3fb219402a93d89f9b219c3358fcc9f33474ca3c91b09cbb218c3f08e5ca10f5e147335005970621ac8189146ae134e8cb8450ad9f3a5c8e70a905300625c8a73bc86b077e39daac6c34106fe54b2bfeceaf13aa3a94a9a89eaa6ff4c14b0e525390ca063492956298cb61974b148862aa1712d483c539f83224e7a712c7151edd5f8e37097e2b0ab345c68d909ca4134824c2a57fb90ce5fec712950b301221b49bf886f0e6221941248243046e08ecbfe8d091a1a563485657fbb01221b49bf886f2ff61f8411b824910ca5264a4a823b215a1cc4bfed7fd301221b480295c71e7621c430e906f2b120d04afa57fbb01221b49bf886f0e625ff48028865049208dc11d97fb2a164dfc437980910da1cc412190870cba219412482372b8e08ec71385411f321cc44328d0d2b1a42b27cccec11f32341c8fe8865009a341c713961f231600f4a23909b0fa603842d386ef1da547f6ac688629f33389c760950b26fe21bcc04886d0e62401443295c71c320abc7cc86b52e5619242f685eb2d9d5fee8d9908b2686172c2e493d510c642b470d81eb1c56386443880990c3a41bcac497e0aa170934121980910da542c80290870cba21949bf886f2b8e3cec124823b090a0b54bfd903b0e621194431847323fa172c6ff8ded2d625b7c71397511c3140164158870a10f21c4843980910da1f84ae3937f10de217c05e88610e661c7c3919005210e602443687e126fe21bc39987972ed6219a802d0050f2a52dcbd1882521021bbc980876f2b815e8e42f80bd10c2421c2f295c70e3e1c8c9bf886f301221b43ca94b71e7a19dc329861d10cd4016843980910da1f849bf886f0e665dac433508790c6217cc04886d26fe21bc84380bd10c20304ae38249048608ec80290532f462194242873302da219cb0c861d30823a746c25005a10e217c43284852a16571c79d8249048608ecbfe824d200a48cc7ce833d056a11bc23491ef2a5936eeb5894f0a10f6024436937f10de1cc484384b510e25e544335087a10e217c438980910da4dfc437873110ce36ec415861d2dfa17b42f596ce9b776024436937f10de1cc44338dbb301221b4415823b04860924a23975110ca4dfc4378731017a2184060950b046e571cb0f803f1e623754ab388d91dea38641da816d218a361417e936305521dbc888508793ae3abc89a913710be5aec55c9305157e44e489e80c9301221b49bf886f0e6231fc5c18bf92ffa2f44126960f1e322dbcb019141210e3af475f886f10da12d46548fa71d453afe438823b046e0924432980910da4dfc43787311e3242b443195c7017a218438f87230182542c1218f311baa1ad475f8ef50fa65a849eb86490bda05b4bd1918f0fba1f5c78191ab10ce4d0c93f863b2df53cc6432980910da4dfc43787310492090c11d82b5055e3e740b68dd91e613a8e5de8b6f2062) (ReplayFast.packedGroup 6 0x21bc6bc8d7d293e43aab4bd69710dd3c1643781731e093a967528da914e659fa814d1292bf640a452e513ba2764dfa79bd12326de44f49828f36a3eb47d443157818e6a5e026c6c8411b19392e9b88e4aa66b2e9c99a5679974e59e2ac7cba72b1d450e5d29678a89351248a14de9a8922e4298dd31b22853af656e8ebcabbf2b74aef4e4f9c9e2adaa7bce4f157144e67279138a26f44dc55b536fa26e2ae2891d13722714b5e96b9122a2534b5c55a4eaf9d5e44a289aceaf22693a967529128a44b48944324e9f9d3e4dbab85c09f2e15609ec138864a79f4f3ca7b5821b04221c293ac3d124e954aea95886cad1f3a7cb474e099c1237a4bee909322da20027d1c2e71f454e7e9cf8864a6034c04432558d8dae56327e5c7df1f95510e36b9442af2b5e544385337905a4cda9f4c73927d1410e13a9042a73b20c49ce573fae7e21b2c1ac2d7306936c66d98db0a88351044385829b05221c2bf0c6d72fc15aceb598870ab5f56bc4345785af0a21a2a7ad4f510e149f693e885eabff0abcaff57a18fca1c5cbd04db79b6e5e3a9aac871247348e43a291d310ca41444355239a47221949aa8b6f2ae25b543e385e90bc239442f290a510d25aecb4280c90992495c7a78f071d4a3abc98689eb13ae1424afe56bbaae25b542f2935516de17a42f08ae714e6393c84789d71d5e5aecc028ab91cd64c14b0e56d5adaa48e45738a731c9e3afc4f58ea52d76601455c8e6b260a587275fc86910ca09b40d28ae714e6393c75f80bd1cd62aacb0e8ab7260a5aec43582d52ff95b56ab8923914e6393c9aa8b6f2daa5aecc02974710ca09b49aa8b6f247255c4b6a96bb2d425dbc5398e4f300a3d8cb468fb9157e219413687e70d561f54a238e35034a5aec32d861d14e64ef432991270cee19e475d8df5048a11748bf87f72f7545fe8bf886f273205cc80e95bf1d8d37d655f886504da511c12d8aab15662b1c6fa93c915b64cac56895292c7a3b9c10695bf2af251427dcc861017a3ee2ba3cae51cd63d8cb0e517f8c3a3b7c8bf8f332e8d45fe43e8d8b8e123c72a28d45106e53aeebfd886aaedf48e416e8fa310d55b5630e8ea51d5e27b44f589d72f0a02f4b6a8583265e132416e976ead4329cc72798052d423aecb465571a47229cc727886526aa2dbc4318eb123ae6014ab88d8b14e6393c7588ab9300a45fc91c957123ae4d545b785ed0bd63ac443582d51f464ee44eb8eaf2c063aea8bfd3052d19362e7b0968d1b163a94757917f13da27ac4eb865d239a160c99783ad05ba13248ed91bc9b17580c75d4f619d6229cc7278f62a47329cc727923913ae3abcb5d98051ec229cc727923913ae3abcb5d98051b1649549aa8b6f0fce17947b5865b0c3a29cc727923913ae3abcb5d980510ca40ac945910113da3bdc3aa8653157e3d8c2bf8583227e546c75e91271f020eb47d488650e8a21bc0b98abf0bca1f9c35592990e8a21bc39c886d23a654947824ef78bca4f4a815d23913ae29cc432886113d6440450089ff25ba167409e923914e6393c4eb8eaf2d76601455f8f63205644fc75e8adb158e2aac5594d8bad4244fc75d8ebc9ec3580cb50913f1d763af2b21d2fb2c853e063558f80a24f431452e8aab224e2acc7b08ac71d462b6a92aca731c9e48e44eb8eaf2d762ae4c028ae71cd64c14b0e523994e6393c432935516de48e430e8abf24aa21a45738e6b2c3a3d8c75896bb0cd63a944f58d8b034e063477b862915562b4c55b9168a47329cc72792391d626014b62923929ba219443191d7031a55c412f803f26aa2dbc05e82732082219491c88631f6e0eb4a6e803f26aa2dbc12f818d2ae21974b7e886d2c9a47a4ab981e7268652347629263054e591cbba8faf20ee46bc71d94111a964f2a820c6ab2d225bf499783b526be21b4a528f3b0b060d048f4969d20824ffc0f39814ad8b27ac7528f632c0644fcb628ebc9b17187443480bd1c9e3d8c55f92c71556097c55b8a5d15964c7c56f92ed94f63a8cb0b54dda472218c43281932ae2475ca6e935516de17ac2f693b914e6393c7588ab9300a2aac9828ab3227e3af455f8ac715b654a4ad88f0310c6097cb59886d2ae65234431825f1f6e0eb401f964d23d249041538ec524c6591c70a92ed1b165dd4b3a9198a3af29cc7278eb1300a2b947358f632c394ee635593b8a9bb48e45398e4f1d6260144f58ea52c065a8489f8ebb1d7955c65398e4f1d622ae4c028ae71cd64c14b0e523994e6393c91c85e515ce55c49aa8b6f2472179485286ab10ca17a42f0866b0a1257f2ab8c9eb1d4a5aecc028ab91cd64c14b0e55fda11e0eb438a8f030e0a5f442bb94a72bfa15a443791af266e5aa2847c6ab0e2a3c0c37f50a595ce29cc72789ed1d7e3a9473596bb2c3a2ae4982523994e6393c91c8ae7214a4d545b786ab211e4d545b787e70f9a48e47b595710f965cac436875529ba21bc8eb8ae710d229cc72788650a7a418c92a80a323c612bc0b98e6b1fa20854b0e92371ec6537c98c51d79c2e475c43582d3296d42964f68ea52d76601455c8e6b260a587298cd3192d75423e9aa8b6f0fce5cac437935516de219484783ad06821f9c3e69447247221a4ab887cb10da474c3aa90a5288e4c84ac550a5a3ae398c97d8e1f1fa2491c98791e3095e05cc852558b90d60b4c73b508f8682)) (q (ReplayFast.packedGroup 6 0x386415895dca66b4cd4850cb831715345e6908d17214150bec1a8e14ac6346bc9f55309aff64c24b038864a75311aca9893a9076e58c2984d309090a2192984c871261218744335309a61221c4b5d8245285e3c2c36783410e8a0a9ca1a94190132510c1c1948727365c6c0408e1528122192a0cd4192612230cb6897fb098a130411e824510e250bc78586cf06821b5c37090fb08d60b54a1f930910e25aeca0c88c32ff61314260823d048a50bc78586cf06821b5c87d874508d60b54a438e9d26ca4c2443896bb2832230cb6897fb098a130411e8245285e3c2c36783410dae1b8436f90fb08d60b54a1a83b7076a217c83a885f1f16219c8d7865d23fe373c43297511c3639b283ace15299641d443394550d6647e42be8700a6cb4d944158866a87f50fc71091f328523b04ba193a91c32345c826543fa6ae027c6b8938ca1f70a9c23582d523a60f6c82290fb013e50fc7c5885f10ce46bc040865d10ca35c49c684a7290e0d841db8f1b221e57f418197fd2dc607c47604f0ba8320b54a17930910e2091411e97fb2d763c2c8e99045013e0cfca1f8f8b2e0646e4040821504364e346b1835130d13c2ea0c82a708d60b54a17930910e20914bfd96bb0e8a3c2cb5d93092832230c4388745054e11ac16a8245047a130426288670c3a6104aaa91b9216221946ab821d2026599c6bb8da11b364fec7d24f0ba6ae027c19f943f1f16555476d91b910ce02049c6984106a23e9283ad309048a218caa58864a83350bcb68930910e2091411e88c309821314bfd941920ea3c2c6ca9009261221c412296d12ff6230ca17823d283241d426284c11e16365443396bb0c3a5aa4411904b0e461c7c8a28e3510ca05b48da954b20264d0c7bd85e521c54026431954b10c9365687d885f0d564d7a785d3bd23a6411404f833f287e46e46b8938ca0eb0d0483a83db208a43ec7858f8aa0eb0d0483a8e211e0636548048db0a0eb4d5c87d8f8b1e1746bc0408f0b10c621948c596e29b2b218caa58864a8332194b689309285e219ca0c8d952da25fec98484c50982230c1228871285e219c15793bd04720d048d3907507b6411487d809f1f16217c77291af0cba3c2c77c8863221e588a83ad6d1055e4c24438958d1e760d04bfd8245285e219cb5d861d2f460dfc15286ab1a8e1c0442f83b721f64e4cab691b51f5e41d26cad6bb10e218741bf82a5055e4ef4aaa9779308254b419f9045216236542318efeae7338548229738a0eb46bc83a541988a64c22a17d42f10cd57f623595fca85f33dca17983510c950be42f865d261221c430e96bb285e5554bfd82eb1c3a50d4122823d118613042628865090a014ca0c8fdb1ae25bc467c9747241a15b48e0574790e21874aaa97a31dae46e4ba393ba99f35fec4328cf919ee48cc431542fad764c244388cf91c3a33dca1a823d11865fec3708f031dae219424280531cce3904a17923310c54c26bfd9309118e08040ff96bb10ce51e49ab8e1f20a64a74a1a887104822194242805328321d147ed8e671ed258a476d8f331dbe3b9c1098211271a0d04b549555104e4f0442f910f2de216442c996a110c6179490d9812ade3217c88797f52de249f270fc86100a239fa984d7fb2612581c43254658d665192984d30922e6217c4388e1f2ff60cfc7c591af010238dc23588670cba0b54153957f0b1a163cb6896bb10ca12140d2826d2ee2386e71597431c3656f4a144e3790ce217c32e96d11c6e554a984d4352ff64c2477d90531c2a6014a1a8efb1c2a387482993092d76219c438861d2f465fec432848504da014ca0c87451cce3f6c7208ee92fe25fb4ba393bab00b218c432848504da014ca0c980504b55a86bfd923310c95d1e76082a705ea02646b98d4523e13bee1ed8efb10c949fe193927eaffb4b4c1814ebf8132129c116821ab00b06e47b455fd864e0a8c18156d1a86a1324b6883db2a295b46235886505ce1214b68529d835e4a726a3c7150e015aee43784af2d2e2192939c86b06520ef483f51cba8f23bb44334d1b90ca06949658d1b239556163bc95849b270abc1928d932a5940fea238fdb207d5cbe15195ca9b531f84bb54eaf9d5e36a45398f2ca10f421c43257bf9556577c55f95f89a0f00ec8e7578faf1e1324bc288669ae335c4432578faf1e219aa0ac86500aa09cc7ed582990c227ac973912aac87585c7348ea4abab3a84aea92aaaf1f5e3c72896430bca21a4432826d0e8a17a4a5486a928ea51e42f089030676511cba8886b077e21943a283a31e0660a483984b5282a57dc683804d2f7e5cbcb715257877e341c15796d6ac875e3c2f288690fce219413684c3098e17842f48e5110d61d14bf29643077e0cec92b84b524e60cec3f3886504da1d148d783a92d761aac3e95273a4e61aaca3a94470ede1df4b5d976b1a8e3c0cbf692312dc646dc1ba836101460aa487090632005495ebc785e10bd21d1478194f4ad772194a23876f2ed63cac6b8c38306fe35c2939c3ab24e53f667ec885ea4e70edc93950a58e3e1c2438256d5a01e3ce483d5571abf239a496b516da7fa45b2bc7c74527a54d1e4308277268d45b6b4192c09a570ed46955093a88e12143e8537f83d6079cafb529f87be0adc94f4d67aef6359c9bd51fd90ca09cc8fe50eba6de4c12a4fcf2d2bf139f602a8e7c9afb) (ReplayFast.packedGroup 6 0x11e41538f2b24f241dc87493430bf24154be192e5231638ac97f95592e2e556c6f197c11b1d5216a4285149c7737ac45e900d1b864c84b5e88711c7619748068dc31bd6464c72c8faf117a37248878479054e3cac93c9077268617e482a97c325ca462c7158f5d2ab255fcaad88d910d538ee43696b30dbe1b8478191839ff6442a972c8711ffe351469d8faf25ca552443791f123065c5a72cc87106ba0d848d782a710da5acc72c8f029c7f21c46f59193201a37246e1865d1c7e20ac71d8fff264237ac45e8ef29c7721bcb548f030b8a38ec150959121bd38ee71d8e589c7f11c46f59193117a40346e1865d264221b41538f2b24f20d847d79077268617e471f916710de460cb53954d2aa654e44355167917a3ffc7794deb9bde21c46f5900d1b92370c7ff93211eb23b8c43794470e8a3cbcb4a8e870a2a459c7464defaa9e54c60c696a6ad2b1afcb4a4f2f8bfa3cba6f5cfff26423ca4435500d90e240347ff865d264237ac8d795311b8a37bc9288faf20ee378c6ef8f0301ce03cc8378e491cc615e48314defaa62064c4388fff26423d644378def30821b7c3708ffa9bdf4c847ff953103263d6443786471b8a19746f591af10e240346f7886d054e460c70d95af0bd61d14b8c8f0301f241e47678e111b9615c4747966121e5460e8d78faf2aaa460c83b55319bd646bc438865d2d4e0634a98919324a23ebc1aa90772686355c7f28e592a9a3b3c71f97c329325acc39c944d1e05355e32e8deb235e54c49288faf06aa5a9c6ab886d08f260246a1918b1c563d74767803f1c1a0bf446c886aaa9b46bc7ff93212a9954c6b53818d0cba37ac6ab88711ffe4c847ac8ee31e2621bca9896151e5221aaa98c745288e520c8d7886d054e60246a195310f9221ac35a8d532c22383470c90d11abe35943788f0f2cea42baa98c86d08b6115ca988f0126523594b174d43a35e4c849238d3b1a863b3c2b88f569bd737ac0f581e723264944a788f2b10da21c4b598739290e510c4354deb90e24cdc7ff93211bd6064c7ac886f2d521b7c3708ffa9bd721c47ff93212d4e06347ac8ee310de511c6f58fff26423ca44354debac2a1d14436886b207a3cac6a990491dcd4596be896ac9bbf46bc6f790d11d9e1c2c6e585711bbe45946f557c3807e5f0ab04c86b05760f24bbe4f95a9424eeab0acfff26425a9c0c68f131c823d644378ee32cae511c32e87312c2a502c7ca886b28525824bfd853d1d9e15c473f4ef98e2a3ffc9908ef90ad215c4430812b017a39228b2ce8f1c5614848c591651a8616ba71fc0f926f555366e585712a9a2184715918b1a76350c81795c71c9149468c9900d1bde3ffc32e932106ba0d8492891af05424344767918b0e16372c2b88ddf27da34ec430902f1c9216bcae385b32d4e45bc6e28e8e9ebb372caa6540b8e6a502a794c1911e51460e6f18f029aaf1c547ff9321235e3be42b480e701e615c4724500da01a37147ff93210bd6355c4388f032d65355e32e886d08f20a9c6ab88712672064c9a185f123064124773500da6423ffcb53900d10de36846ab865d054e21b47ae8faf1c7d3d767ae835c9c7f3ffcb53818d0cba38fc7e7853d0b8a50a4912500da01a21c48e996a7031a3ffc9908d9910e2474cb538fff0cba4c8499292f530825e5425a8fff031a4c84824882b0cba38fc99c8fcd235e4d0c2e291831e0653c47738e1d01325d8c91b9505218e574297ac871031a197443682a730120f6c1ec8d57308a464c70a92f51dc6115499c93432d160d4c91b8f8aad1721b46b990af235e020c6b28ef91e023b9a6ccc86b1b326104bca84b52092510cb454d9990d65a9c0c6886d054e355c8c98ee3288e40f46a990491dcd431eae39401218d5746c2295d11c29431e2be8860a01b3ffc990900d2d4e21c44358745031a431cc209795096a510c824968aa18f063432e886d08f20a9c99c8d5726860e0c1bf837d23263c3c8638ee31ade126c24790931b3238642fd8dbead175a2c6cd91af2c2a4bf4a784dbf84ba52527cacfff1e32172c3f094470c163e547714d9b8cba4ce4b4585c50a7a50a2806d3211ffe403443896a7031a19749928d9b0e666104bca84b520924ce4b459343235e460c435944329e1366e32e886d054e4ce46ab934307060dfc8c991831e1e366c70c4dbd9b7a36fc6e093d0a01b5a9c0c68fff264221ac7949193037e06dc6ab887105524034153983c9b37359497a5339a1ca5bec8d793389b4321940c691931eb1355e32e8e1b1c763ebc87450b185a621aab1fd8092b49576eaed90752c7d61a68e9954f08c21f226b1c46b24e23c7c3e555fda6e229cc53d4e978d9e2072c27caab1566613aa4bd49727ca16ac74b504da06259eab84cac72f7d453662f914317ba3d348a68bf127fa506cb844e6d854e0c2270dc36127160d6c42f91af076e1974868581190c611b4bf44d499a92604283ac6b5076e0e5437f509b83d6013484d50338cba40caa60c86104e653029b2cec11d7e4b4a869d1af0aba434aa1fc3b5266d56de5e28bc72b6e2ef43868b6eaa130cfca845149a292217a8d8d1b110e1410e2569042a1f7120ca6b571b835621929cdd03110d5395e72b886aa8334284ac74f0b9c323b04683c3ad1a0d543e15d84af0792543aaeed5c522b644bc7199131225a31dc6338c5d1f3e))) (q (q (ReplayFast.packedGroup 6 0x15f42b886770cf21974ad297fb0bca1ac435a97c91cc6385c71085c11de23f547208e5d1952574c5de90b71e9a0a9c7a390930496068c1209509235643f44378c5d1e6260845e8914b266638bc37d8bf923ce15049f294372a3a59ec5ee8bf12836390c90b93a318961f847d9877f2f29479e15386311da63ebc1da92ef23ce4392717c703274a5ab2849c65d2b4a5fec2f28f171cce21bca5090931e62608476f985b0fca21f4197830d06221c2c717904f070a34a272ece6310c6179470b8ef10b8221b43f08e5d1f665dac3b98e08a86f2afc56396a51d7a3a8c832caab2bf14396acc90e4a1fb43f4803809f261d34a6a84952ca7b34c847ff8ef310c65d7c6e38e7f0af221ac32e95a50d6a1f0c9ec8d29090a059c8328ee927763b9ca1497f11d8250dc906809906824e3273fc86b0cba5694bfd8e7ea0475efc751950ca16f2aac559504fa09e42da7eacdcd10c647647ea575f9de6218c7ff865d26425d7c43885e52b4a408cbbb886d2c7e0a9ca0686790cee15c42be923d30765cac3a28edf293221aca3a921b288e1c2cac9870107525f441df941305fe0e9c79a824b098e130c07b92eb236e3b8aa06c65d1de6218c43890232eee21b4b1f8fff264239fc435523daeee21b443784af2d2e21aa811cef30cba218cad29321204648f443185e510e21974a0696b32b823c0ca2396bd221548f6436930910d547de43687330e2e1c2c8fb8f390fd6422a7f1d173285d462616e83a923115d7e388975f0afa1c143678870aebf3bccbaf88630a8a19747f1575f90da3ffc77988630e222184baf865d264258fc91e4ef39de61aac779900d0e2215149908ef928460d0481986ff1e7615f41d0886120d639cc8f75423a01a3bcca11857d289e21c2a11d5311de640343888fff0cba4c84430975f10e25e8ca11969f289e21bc25a86e723a656d4b878f589df319746e285011df25a9a819c3410e093bce80687111de615c42bc90331ce6370c8f74ef39de637bc80687111ffe197499088611b965d7c43897a31dda508c8c086cf10de474c25a886d0e0a3d647c295b52315372e4308def201a1c446e58fff26421ad46e3959f1d1e21bc4358521079240049c88e871eda218443583c91ffe1974743963f24793db67b6886d2ff653043988e71207e3c629c8c86110d60f24388939126f93bce0c8900d1ffe4c8477997a310dd372e6e58dc9206556d64308fff012e56d481793ed2e3940367ff865d2642403419d83411e524d7c79783b5274a0edc83a8f3b0afa1bfcaf2886110d6371c8c58fef1ce2025c29097fb27b64004b5393ed219e37242f98e869e5f3ca40f3900d06820cf419f8fff0cba4c84b59886d054e11e479786b523363834ae5886b1c2a3b0471094290a7a4834abf80a30af24fb48364f2fa01a0d049908fff10e23cbcb59886d08f23ca419f833d0676237437e8f3b0afa2184823857d10c23cecbbe504790de5aa43a28edb266e527482384b5272248f4050979906e23a048c5808d2eb20abc7928d132ce54d7e1a0833b0d564d7abbec86b05765df2797c341067a0cfc797834125f25424bf9916e9e5f21bcc2096a91f5e5ce28b7d6b310d93ca68068871067e0cf4b34834106763ffc32e93211dc63d64789944710de6104794834106761aac9af4f29a08e0ed49d283b70afa1bfc4358dc71e523fbc8b787451db61ca47979175219d411e4368341067605b4a84919b208e1ad437e50479e7615f443080a1208d5ce643682a72fe65ce2806d00d0752460c355887123063a348c9900d076e3dc471287010afa3cec7ff9321270248f4ac4886d30123fecb53518390e2460c6bd886b1b8e1ad480683b507660ebc7469193117a079c1db8fff0cba4c84a488f1710de1d14b81874510d64c849d0938d10c202642b88ec1219e34e47974d7ba30640341d983af1d1a0edc6bd87011e7615f4430956b10de21c443087011e761bfc71f8f6f0dbe4e147fd886b055e5a9c8c597fb2455460e8c18870aad7079c0f5956b251948ae04b922aa307460c22c900d076e3a348c983af076652449c08dc71ffe22f49908ef310de5e7c80683b71d1a464c1d783b329224e0443593090f8e5a9abcfc86d30823c0c3e39780a70335ec3808f3b0afa4e028c1ce8d201a0ebc1d994911ffe4c840f381eb076e460cbcf848510d55e7e45e8ef310de1ad43a2979f232607a484387c710d64eecb539569064e3ddc969930928860264116886d26c63e6491a938ca30735ec3808f3b2bea21aa746d00d076e3ffc9908e8d230637bc3558ee31eb2511c43793d72b760e441cc887110de3ffc99087450f92371478187050afa48f2addce8d23064c847ff8def1eb221bc77194470d5640341db8e3f10e1460e9908fff1e5221aa746ce8d201a0ed41d483b71ffe4c848c18fff26423ca443551839bde3b8c7ac8f13288e21bc72088710e62197471f8dc70d623cbc868853d230650a2746c86d201a0ed41d483b71ffe197499088712a623b8c7ac944710de3a347ff93211e5221aa746ce3f0e8a1ac46e3886b1e5e433c86885710a7a3fecb5398091cfd3cbe6e48f2f1d1a56ec7434e3f8e8a1bfc3e493d71b8a3c0a6f5c8710e665e52a98c1932a6140368068dc91b8637ac71f8e3b288e07544388e5927d23fcca428e869cb319748c98e591f5e22f48878fff10da) (ReplayFast.packedGroup 6 0x15f453d917d1e2e280438186fd20965ae43a28c5d22560edc35a8b6f1e625f249aa8ed1177a3d34aaa92f7054e2aac52e8d7325de0214ae292c330be5a3ab8dd71b0e8a3de479989d7226a448c52f8eaf26de44f44319245170621ac5fc8bd118fe4614625886d10be29cc79695fb204e444c431886b230a21b442f94ab25ed444e5de8f4d25ee1aac82591eb0dfe160438f85730e2627ac50091131f7e5a94654913f200a2aac55f8f47222e446c8a5916cb0bf52e4c2f4ed1905a3a5c41c8ed0a9171aac8258d0f23d61c7c2be87e32bce1954329571b90d646148be886c9ef3217cadc886aa30b46147bc81912e36218c43881a52d553de68c2885f1ef2522c431818b031e064c438861d2d66431442f803f075a21c439c86fb0f9660b4761829b1f9551fe2b8905a9ef35a8c43896b3230a187465489d7226a217c5fc91810dbe1b847fd96fd16de4d547bc8a73157e29ec87f96b921d651fc5398f4d177a2f4463f9321248a063482d8ae52f0a3bcc2b8961d14be280498d97532cb63d1c5bb93351fda452c5ee956117e2615ca0d93f11c863dccbb3886aa8ff51fc6e494849ef3217c43896b30dbe1b847fd96fd26aa2dbcb51861d23022ef45fc8c7f230a32a44eb913510c227b47bc8dd125165ae4922818d26de2b949d98aab2afe4c14892961d2f7e4c6c99a8f472c12597497b886aa30b4614438885f1b26218ca45886b05ce4cf49bc96b2a91721c4bbb86fb2d65364e990918510d6364c438882b0c3a5acc39c96a32a920d041df93212fa21beca2186df0dc2522c69b918b288e3da26c9c48505ce0efc438882b0c3a5accb5195490682364ca21918b1ed14616438861d2b12217c990918510c6196c8d6886b1e2e21bc39997a3308258641a0944326f23da47ed92a91d760ed48dd94f0a30b217c4359185090a421cadc88710c3a562441593212d661ce4b51834128861b7c370907b1ff643fc862939f2566530c4378f032852370ca698fbb2e6641247738e19271a5d0404f82110e025e74ae3939d0e1237b48ca8f38a30b49144388bf91056187465489d7226a217c63f96b32d46460436f86e1177a3fec5c190ff2dfa2dbc97b93552062451c7a392b310de59748a8967b14be547475790eb20ca29cc7964e8990e21874c20910d20a14ace9908f16ad4721c430e981eacbb31245e88f4d2cb95ae6b5c8eaea767275c42f8a73276544665de8f4d22314e76389939c9ba3218c32d85cb0fc217946e896a2ae5b21ac79d972d25655a8eb519084a90b218c2f2948528fd3eee3f08fbaa90b370ca428e88a5ef00fc1da82a71c1a2364aad4dcd9b9a372497b56a39b865a8c7444dd5881a3752ae3d5c7230947168e2939d1e793eee32d85e51f753776431865b0b963774b6dc86d10c617943f085cb1bfe5b6ac04d80920b6218a70bc65d235a424c70b865d26424334b4881a71e2d38b61128e2ca47721c42c985912da93f5675496d6a127424c4358fd510e248ec4378e170cba371438a861d219a5b447d186530f7248226e2c8710c3a19748498e17219a09b432981a726424704431904910de3714bf285eb10d63f5491d92870472218c43893170e8a187432e87150d563b7c7818f332fe247acb59927b2bee4dfc8a9528790e2187443797e5034e17ac43587450d5647ac1df97fb0d5621c430e865d04da412492b93170e8a0cecbe88edf1e063cccbf892871fb253bcafb91af20e249dca198e2328d2407a849c8710c3a385c32e886b2c0e5fec8664fd590e2187491d8e170cba194c6e28fd5277142de89297bea73f4c84720939ea1875054861515390da5a748f4910f219d4e6e62e886f27364d9c8a94e5d94f6590aba4c6cb2e91551663795452b8a0faca7c505b831a064c82d5087a64207bc7b45709957e5c22abfd1291cd257ea683c2d3065a341abe4d37121d64194922886314ba44a4a1b537390da20d43499372abdf566410e523b90e248ec4378e170cba4c8430e86531b8a187432e8f4310d60b4c32981a7235a3f542f287451db65b3c431882b20920cec1df97f110da3c7caf7581d90e21874984886d3082576eac49442b013179482d56e1adc2386291dc86f1c2e3f54438861d0e8a5a44bd18dc51e065b3cb598faf10da21ac70b861d2476218c32e90cd2d22069c990826d2092602478f8fd51b8a3c0c15395db2c0e3b9cc0e86b52852383429e97c90ad655fac0ec6ff0dfa5f7c1db93e70ae60cfc19e91af303a48ccb02816d210d4196afd90649fab18642f596909d472b1c7514e17a7b2187443857498d8e0ea4153974921a1407e70a966902da407c78957e58bd65f92b06d60d2cf13cae6a58f2aaca72aac55955a58e8a1974ad2824b0bca38840b696532f6e028cbe49428a0cb2afc56390651d795366a6c8e149cc75a0c8264e7f8d6a3bd40b697b69d47543475197bea0472afc8114dc7ac7a447a99acb7726695c26afd97089de727b42bf89eaaebf064c0c690cab03b00fcbfa517d90de12bcb4b5017a09257dca439016aecf05cc2449086a8171dfca0553359bd24cd2811caab241e408abb2cca9177a2f145ef97652ece506c6258e432baa45f4c0e52fb90e24bec73a53d990e24f6463f975f0d5621ac8188b8314e644e4779886326423ffc52e8dc71cfe15fca3594f7227a2dbc98f90eb2282451c4f5967f0af2)) (q (ReplayFast.packedGroup 6 0x48e48a38f4719525accbca94431b525d7c0c6865b15ca57f452f961714e65d9c7b08f2d009a5874b84961b2a3a45326d4c61d20a2474c8be886d1056427c4378173091212bc15d90a9218a4d84ac28da9007e35ac01f84af02e61224bb3909d1d52462cafa83171a5548c63a283ab067621acadc861d1e061aac79997f123d64dfc85297a330825aa44368faf201e48c4ae492470caa22648d696e2a5f717940c985ed0bd6217c435861d25f6404c3a297e92c9621b441596ceafd321ac42f90130e8a00fc1da81930bda17942f595b90c3a3ccc78198412d5221b4a1f92f7054e3c7c8d780850106362c35591eb2fd23b0480783090caa465477a934b2c55404e8be886d105641448e985ed0bd61874b6752fb8bda17ac97d969ea1373b0484d8e189aa321b43a287c90f961dbc6a8957a9d671d1481e87f70c3a20b474b86cf30a63acc687871f0fc63ce2685c2af1a154536927914cad3f21ac82891d32d3d5e0e1d5833b26fe07ac0f394872f065f9ab9ad7352e754276431909d2026511ca41516f8b5a49f284fc34120dd482e905909eb037097c01f981a9c2f385c8b75643b0023c5a70bc61d1c2e21aa8b7c61d10be45bcb21865b0bca5aac7558ef30496067c0d18e7b10d60b4c1d696ac9de7590c2f296ab10be45bc779826d0c3a196c755932125d621ac16983bf267a5e3c12295e51b9a217c706959522913736ba78f1310da3734a424f1387560cec9238f0aae9f059cba78f12a5d71874bd155c987560cec43192472b924c3412f92eb2fce059c0f3934eab930cec1d592472d3a5f9c35595c8a5d7223c1328263077e0cec754848f08fe3914975952d01e20c3484d55c990c6059c0f397e92b9242d2bf3d2571c31590e4318ef30e8a45bc42f861d2c864c34862975f2fce21acb25886d10565c6ab25c2d306760eb44318479248e5fa4153964aafcf1874431885f2c8643142f685eb1de61d14bf3564390be218c01f916f075a3bcc3a293212c8642c48cf918503164fa4761886b077e0ad483e94472cae40f4b025185a30a3bcc8b787452c86217c431803f26421874aba886d10565bbc435937f213a52847b451859de61874bd15643a2de3bcc42f8863007e0eb43a293210c3a064cb21957510da20ac8c296ef10d60efc169937f1ed24f5484e94471b5611fc9a194991b4e59547c882a90d760c14977830d202e09a4b10557393d63a7aabac33b10be218c01f83ad2aea5a74c0d9573234660b4949919f07f2539c76156438bda17ac97d8ef2a55753fc95551a390c6468c8f44ef390de45bc990958aa7d3217c1d6829b1d855c6e2f685eb2d9d562e43584892b15499e43782b3087242a28b7c85f22de196c2f296ab1d760ed4933916f2e364fa4435983b2062275c89a861d23823bcc5398a7b2c864dbc9829123227a15c4500912b2afe50dc89f900517062dbca8e969917a21794c29857d0cf21d1479896971e9a452c5de967b17ba2fc45fc941b1c86217cb5591731ffe2afc9908c7f25ee29747bc834130be493c7ef93f12baa092c98797691ee5575663f8f1718ba32a4aea4f79a2de5c6c9f4983b0c3a1794c2991c10afa19e43a28f312d2e0a9c42f886b2d5645ccc1a83b50af23ffc32d8f792a161bf4aaa82450d6a35cc97794e9285238842e08ee92a124ce472093932bdd499e43685cb0fc246149549267047242f27b9cca91ee5617ec2f8e9ead2f1b3c7688702a7d318748e08fff0bca5aac437817327d221bc257969710d54fa643693e9230a092c691516fae362fe44eb885f264231fc5e8886314be4914757916f222621ac5c1948b0d9e2ef47a6958110da31247c496fd16de29cc7b0923920623cb48a38f4722964acc0c6947f30122b945008abf20ca3ffc77997532cb65474bb3924f209a58b462e8e94a5672fe4ac08c4929161b3c7a68bd1177a217c889886d2dfa48e48b78b8310d640c48a38f4722964ff44eb8a5f14e63cb44318f6116de3e2430e8eaf248a31fc83291972566547462e967b22b22f745f8941b2746319c63b8ca925755606b8d911330a645bc435861d10c6217c3a28f3325ee1aac68791eb0fc6362cb6a58538c3a614a6c5c71f1b15522e8b791130e8a217ca45958110d9522eb8d948b10d64bdc431548b8e8a3ccc30e948aa22745bc3a285eb0bda3c0c88989d7226a297c757936f10c649145398f2d2bf6409c2f585ed1e0645bc3a2971b170621ac7999123227a2fe442f8c7f17a22afc832913f200a39d45de8f4d25ee3d1c355904b22961bfc8f585810e3e15cc38989eb1f7e280474f968319525acc62593fd25822aac88d5113ab0221b28b7c86326421874437916f0dbe1b847fd91972ece21aa8b7c86b10de12bcb4b916eae3721acb8d960910c15c6e84995b910bd5726a2395c89ef32f4430e8c7f230a312c43689d710be2fe47bc971b10d62e0c55f917d1e661d14889865b1ca25e14c1d8f3123825d7c0cf81a314e62dbc77986770ae215f452e8f2d26aa40c41da8a010e061bf4757957f2f92451c76886b5158e54745de96991e9a555415395091556452c9c992ef248e4b5c9fe925b2c7a32a4b329838a22721b4435885f10c6416c2be904b25ed5c6e42f95b910d53de65fc8bd10c3a31fc8c28c4b10da275c89a885f26423de4435971b0bca47045398abf1ffe3bcc33b86790ae2) (q (ReplayFast.packedGroup 6 0x3c5e435969f10c61794b59874528965a7c431865b0c3a21ac42f95b9235a3c5c62e85e521964dd48b996b30e8a60ec1da96971e9a2f445de8b83247240c48a38f4722962dbc52e89d714e63cb498f8eaf26de4c145fc8c7f15562acca1b951d2cf62f745f8941b1c8632a4bc08c4b2746319c8af92bb18ee50fcae252bd90d65a7c43195b926ea3d345e88bbd170660ec91c9031228e3d1c8a58b6f0bca1d14798861d0cb629745398f2d0ca619e498f8eaf26de4c1455f985317f231fc5558ca91dbe2acca1b951d2cf62f745f8941b1c865e5462593a3257a31449f88fdf249e617ca3196d5201e486caa88fd30de241babcac7450bca187441597771e325e54a058d30a87f0214923943f213d5e063a285e50c3a20acb0c97772f0234c2b4bc04d00760cb473f8f9506015ace32d861d235a21bc8be90512d66122415d8173095e21b48e99443265620acbca85cb0fc2561484553758bca187432d86530cf2614c41686cf2d661d1479893752d2e3b4441c871f1e72486c84056b3a2fa5acc436569f8c3a5a7c32e975f20265a7cc009075067621ac1df861d24c23f54afa8ee710de12d4aa487451f7a37ac7d7901510d9404e83a886b1a0a404ca508fd52f71404e809886b1a0a41d47ea886f0e8a5a7cc0b85ed0bd60cec32e861d1e3e583c355886d0fa65fb4bd19748a0eb5a7c435861d20ea5a9cb4897fb2c0e614c33c97070e8a54c498b903d1b1637e2a98d69f0cba18748d6953110d641d4b5397fb2c0e4984b83874529423b9cb4886792026385cbd1960110da0a9c7e084b51d3a12bca43949d104e0d6c1b09757235e0edc1d794911da660cc91d8e410fee40e470590d69f832fe47a68bd1170621ac818901313aa44d4922969f0c3a41d4b5397fb2c0e29cc53d961726de4c14891913d16de45048a397071c2e54c43a294a12f462ef47a3914b0cba46b4930960118964ff443682a719523b9c9738c7f1f825a7c32e861d235a54c443590752d4e5fecb0392612e0e1d14a508ee72d2219e4c2986b50f921fdc8ce95f5271a0c5c04f8e7e9f833f0479d83c913d644acbe4951d2cf62f745f8941b2746577404c9443271a41bc9d2833f067a4cdc919816d2f313f067738fc1067e0cf4919816d03fe599c10a8ec106da3bfa8ced09f2b261c2c80756018e8a187476f8ee72d2219e4c29882b2dde580484f95f527424e3479d80a320be164c8ce923aa9433aa4a2394a10f9240f4a9f5707a026275489a9123248a5a7c435861d20ea5a9cbfd960714e629ecb0b936f227a4c1432e91ad2a6249849738bf91e9a2e0c63f8bd110de317c8be905109120aec0b984af2a1e21b48e98ea9215227ac41596fd22565f2465497072d662dbc89f90052a3a2ef4a2190312d3259ec70c961b2bad41d6b4f865d0c3a46b4a988bf92026275489a91231e9a49145c1886b18fe2f442f585e50bda4ee452f8eb114e649847818b6f1e5a4dbc81895fb227a409c8a0914720ea3c7c7738ca91cea61045de886d18962afc8328f47054e2b1ca8e914b2cf64ff45ee8bf128364e8caee92bd2b6231449f88fdf249e599455595f8a0eb45f4b59886c9e3f17ac2f68f03007a0cb4c20886d1aa60a9c78f90750605404eb4f865d10d61874baf91ad24c2404c1d58fd510de1d14bf3861d2d3e1974435975f0bca46b493090131faa21bc2f685eb24625312bf3d7e7218a21b441596ef30825e54afb86fb00723542a62c5ed0bd621acb4f861d0cba5d7c8d6926120263f5443792f710da3c0cc204fd5877e122415d8fd4a0271874b4f886b2b72404ca6298530cf236a43a29677262e40f46c58df8acef36a43a2861d10d6404c862969f0cba5d7c8d6926125ee0ed401f886d10565bbcc2097950dbe1b84a218d5122a21ad4b3b96ae9bf31fdcb6a4da990d65a7c809861d0cba46b4baf886f22fa4144257886d23a65bf4b599795288636a2809d69f10d617ac2f6908f1e064bdc436984120255abeb578e18afcf4bdc81e94471d525f9c8cb9260afcf0eac19d95f72fce12d47de9246ad3f5a7c3a2885f10d637e443692f725f640f4a239851243e0eac19d861d2b724314be890ff08f23accc1d9783248e3f2c0c593e92fce056401f90989f975a7493097e6a7d3217c1d583bf0072347415a8ec29bf337e40c5886b10be614497d82d30c3a487c1d5969f218a00fc9f48fcb2e561becc205851ad3e1d1497d886b10be56e430e98531e666144baf865f25522e0cc28818d15ca1874435885f2ebe196c97d8f612c3a3ac492289d714be29cc79697092d06475c8028bf92d3e3d3463f8bd1255e4bdc92790311892450cb4c8bdd22962fc49fe941b274632a4bd192aaa55321b497b8d0f1b161f64b6a585190d6217cadc969f1e664becc2987450c3a37e443692f71a1e362c3f187d92da937e697d861d2d3e1d14435885f218a20acb7792af25ee0ed401f8df930a24aa4bfd90bc9bf36104bca94430dc23544a1486b51bf252648f256779d525284a4a569fa5f621ac42f886f22fa414415d8173095e21b48e9969f07564ad4169809f2d6659dcb348d7d1f961bec3e5567790d645f4436905123a621bc42f969f2f2a187497d91972cee5bf46d4569f90d621bca8789eb20a2474c8be8c4910da12bc97d885f13ae49145c1861d18fe2f445fc969f21fe5bf45de8b6f2062) (ReplayFast.packedGroup 6 0x4bac74b833b10be60041df8e170c3a60ecb1f96a72d22581ca66824b0cf219dc1d482a728aa457c99994f92e2d3a5e3a2861d105a3a5c41e885f0bca196cb1f96910d9e5c74bd096070cee164caf352eb85a64bac2f2874527a54bae30e85e50cb6432c1368d0b25d63c4c99e8167048a092c9b691aa9a3b0efc431886f22fa414424482bb02e612bc43691d3215220ac16985cb0fc2347494d908a9e2f5a7c431886b1e2e5ddc539886b2d3e218c78b983b20622dbc2f287451e625acc32d861d235a2fe452e931f22462e0c63f8bd12c7e581c865865326ea19e41258241033e068c5de95091e9a4af497392d300aa01340e889eb28d62a14b3f936f260a419489e9141200a54747a3967b22962f745f8941b1c8655a41da83b713aa47fcaa4951f1d3e4d9c87e8c5d25865e546255569ad3e218c32d861d235a5acc2f2886b2c7e581c86582411e2e075c8d5824b113255a40268e17257a5154c1d9375054e067c0d19509046a4354329867930a61d1479894f9201e4aec9998313061e0cac76097bd2a594b4e95e969f10c621ac78b983b0c3a196cb1f960726ea0a9cb5985e52196067c0d19509046a092c86a82410ca619e43a28f31235a4b4cb4f886310d6187432d963f2c0e385c95e945525ce3c5cc1d9375054e3d34b5985e52196067c0d19509177a0904125865314ba4c7c5398a7b16de1d148d68bf9224631fc5e88d032faa0cb4b0b961926de4c14625913d22825a5c1da83b713aa47fc796936720ca547c87e8f9518ba616c96195412ae55a5ec1d832d054e54242f2861d0cb658fcb0386530cf2614c86587451e6246b4b4b86b505a23bd43e48fd31ac63f8c7c5944705fa46bc68b97f5283e164c36f95e6a5a74b4c1da83b72a92547c78c8ec105e60bd40b391ab044608a46b698372ff93c6669c8f950fa2616c3f2923aa5a75a7c431886b0c3a196cb1f96071c2e4af4a2a8f1730764dd415396b30bca432c0cf81a32a1208d412590d504821d148d694f9201e5a5c76081672356088c1148d6d306e4b4abbbc7450c3a21b441597771e32172c3f086b1211645443b7955ca01f187432d963f2c0e1794329867930a6432c3a28f310d6a0b4477a8fd31fc63e2ca8f91af0e16403caf3941d1e05547e35a8ef50e023e2c2ba951ea57b5a7c431886b1e2e60ec30e865b2c7e581c9ba82a72d661794865819f0346542411a824b21aa09043a291ad10be275c8b983b5248e3f8c77a82b525de4af44f5805507920284090933b1c8a597caf284ad06563b2c7754f1790c6196c437917d20a2122415d8173095e21b48e990a910565ddc2e587e12db61ad48458e272d624e52b59d69f10c6179443596b30e8a512c30e8f1710d65a7c43185e52d4e5fecb0398532d2219e49ba96b30e8a3cc48ce9643307640c45b78f4d177a29cc70b94550cb646b45fc8a5d263e448c5c18c7f17a20a9cb1880551132014c4f5946b2cfe594c9b79305286e44f489f90052a3a3d1cb3d914b17ba2fc4a0d8e43210a56f41da83b723fe5524b8b95dd1e9a31fc5e89751048a48dc6549795287a4e6aaeecee726ee56246548c4b27465772adec86b2d3e218c32d861d235a1794b5397fb2c0e5accc1d96311132014c8428f4d17a22ef452e931f00aa51ac9b79305224644f453989eb2cfe594ca1b913f200a3d1c8a5903116de2e0ca8e967b17ba2fc472182a70e8a3cc4b4886791c2e5154c2994f92e2e4aec999539b98964e6a9bbcee71c324e3471582af2e82028c9bb905f1e0656f47d5508585a20c5418b92372a5a5d447735333854e1d1443197c5239e0c1c3589333221e49c48428f1b0b825fda95dd5c518fe45cc654979518964e8c8ad92bb18ee319c62e82bb095e3e7c8ea94d6ae2f22641938313061e0cac76096e32a5a5d440f882452e2e4354aa15631ad3e218c43585e50c3a5a9cbfd96072d6660ec15387451e625a4433c8e1728aa614c32d91ad2c625a7c431886b0bca1874b5397fb2d6660ec15387450cb646b48b998351cfe3914ba7834123720ed415385e50c3a5a9c32d91ad06820cf446e95092aaa48dc1ab95a501f23e4aba7c3b5248e5d3ab18d6312d3e218c3a2865b0c3a46b42f2886b0d6a39fcbdb809f1c82059c7748ee72fe24e32b18d15f076e5524ba78f951a72616c3e885930fca5b52aa4c7450c3a34246829549290e209c91d96312191457e15394f92e9e5a5aa7cd4f9290e3412b4bcf95060d341604c8383271946761a0909f233a403c999871f0e0539167ca9020ae9f0cac76081671fb65d3cc19848f06220c34122971703e254b486a8e44ac875a7c431886b0bca187478b96a72ff6581cb59983b0e8a4dd470b94550cb646b452e804d065a590c62e8d0522e60ed4b4b4d05ac32312c4368f4d17a22ef46818d05263e29cc53d97d52c2e4dbc2f2930530762dbc891913d22825e9c7a3914b20622e0c4ea8f2d20ca5474b3d8bdd17e22fe4a0d8e432746319c8af832d0e8a4b9c30e96a72ff65a4432d8c7f054e4eec1db91ff26ce31dc8968f511c6657cc7498c7318c631449f88fdf249e3a7c4f583c90142160c09090f702621c043818e411bae4faa9ddc5e527761ad43e48d63288e0bf46908f68a7773e5472f4dd79dd2375ab0cd6192eee1ad49dd4f17ad3e218c2f2886b10be275cb5987451e2e01544f592bd2895))))) (q (q (q (ReplayFast.packedGroup 6 0x46a49298ec11c323fec7739789265a4e84a3283b726ed5bbeb4f845d2b5d3776895969f261221aabfdd12b10d65fecb035563a34250baad7c8712b5e20ac30e95631bba5a7cb77903b10d5377639c8ddcaddf56bc895969f047a0914438861d10565bbc9f8865b0b964e64ad793f10b96196c895887110561874b77824d048a08f411c97a330820d04805969f225621c4ad7984127e218741a097a30b9620acb778245047a06946f5974d076a36ea6f5d5af27e221c42e58deb107a20acab1939d30821b8436f91d930a647dcbda861d23f24f64399865b23fe5b6c2e5883d10561b8436f91d930a647dc41c873328aa1ddcbb585fd0fd649eaa2ac6e10dbe47642e5861d28aa48b2805c85f2e9a0ed480590bd1a925db47e78167232d4e6643793992e16120c0b982b30442346cacc96faa4f749ec93e53f1ab5e5a7c895887110561874b778245047a4fc48958245047a08e4b4f81a51c26218c2389095049a58dc8958245047a08e4b4f81a51c26218c23890951f6a1324438861d2f4656bcc208341177a1cccacb8a5f263e49149ce882b2dde2dbc5fc8ca9049a1304262956318922f4432e92e714e63ac489c90eb228241948958245047a08e4b4f81a510c611c484a8fb510e2187477395af30820d0441596ef274221aa832c9eb2cfe419498d8f4722964ff4a2d8fb510c606949bd83b5007e4d0ca4791af02123524a78545b93aa3a7ca2d8c5d090605ccab292c91bb235dcc2a82b329ae39348d3886aac6f217c1da803f2c6e3e5c43553f190de5c2c803545b9f122ef45fc8bd1266a2ddc5ee8bf12836516c9f896271fbd4e76895824d2c0e21aac22c04f3089384e709905110d55c8e19e833f2e45384e895969f1c26132443895af30821b7c3708deb107a1ccc9ce886b2b7221c47fd964a9c275a7c89588712b5e610436f86e1068237ac25a824d047a08e4ab181a510be197438a8e1310d61214b038d0523fe4824bae93d108e61fc4b9d8e2b30a9558e895969f261221aa9bcc16d2a1156be436912b2d3e4c244355197845646aab25d8532c9552c643694b1252554d61e480552a6939f604e8e7ca96b11aca5a512bad3e21c430e912b232e56bc9bc910cab5f56bc828886aa32f21c4b4f91972ac6218c7a1803f08e20644ad7912b02e612bc241861d1fc2218c01f8471032205cc241861d1ffe60048c8949526620ed4a188e19010a35248604fe1a6563f848e3910d076a50c470c944310d5471ead7905110d5465e43891972d3e56bc8958f43238e3a2443583411056218c0c88173095e120c15d90511d5234148d390a923a64e54a3e93430b8a3c0c70e92a1013e4e34772950123263b9c1e39651088211bc8d2585590c638648c598551ed13a26895969f1d1221aa8d2c191234a51dc9645197ab5e21b48be886aa38f45f443555af90e25e14ad7912b095e21c47a1969f238e21ac431803f08e2064430e82d530821b8436f9443076a3fec86291e4a38f21acb4f8f4310e2187489591c7232e4654ad787331056427cc08939d1e661f7c6c591c5211a1a44c2086e12c95465e7a195b910d5471e431886b2d3e064443895af0e6620ac89584af0c3a471c8cb85ed0bd65b3aad7d5af2d3e21b4431846d032244ac87d8173095e120c438861d1e86393c01f9439076a5fbcbe990c521fe51ec85d93691a225362c08c8630322604487d83d102e612bc15d94b31a0a3e7c920918b009a5892727ce4f10e143ee1e884af056610e487d512b90e25e14435912b10e259bc415861d10de1ccc84f96ef1e860ed4431803f2d3e11c40c8848505aa34147cb973523c944ae43588710c3a44acb4f8f4328824654b37882b2dde21bc399909f1a0a0b541da8863007e11c40c8939d1e661f7c6ea8edf1b163cf4a3e969b26920c24193918aac9718743558ffb1b1637b4b6a5441acde21c4437861d288159beb4f8f4310c621b4b378f4310da21c4895964b2d3e21bcabf90caacdf59bc7064e4f8c3a5e8ab25c86d10d65a7c7a18863032221bc438957f2c9544e689c913d1556393a76fd69f090a21c4415861d10de1ccc7a18edf213e5bbc9ce81912f0661046f586f7107a471c7b48fff04ee09a413c9321232247746ed938d28fa0df41c08f9b2e6d3756431846d032260442428d051d523864afa9393078e0ef424c849b1ba93b7e30e97a2a19718748ca8f332fde362c355874521963b7c6f6865f10f93a8ec1983b9076251daabfc61d2f4556bead78870a2573d0cadc886a9b7721ac24282d51a0a5d446dd5087a10e182ab5cd13514f65ae4895957f1d45471e19d83bf2e664984afa553790da20d4a9b91b3238d3d0e435885f1e8621c430e969f10de5a9cb0f886d1d121b8436f8ffaac3f3d0cb5d886a9e8721ac7a195af10e13d0eb4f848510be1974431819110e218747a18fff2c3e21c430e97a30cba3d0c7ff96a71e2e545c3a285ed2d9e3c0c7d7882b20f221b425a943524c257dc77386ff27720edc9f382a72e7234bcbef55178d621acc3e395172d4d5a7eb4f8870ad875b0c760577794ba3cb268ec71f0e121c02770cbd11dc159e67cf96d89a7f026469f91f0af5f0ff41fa97aea99b0efc16994cc9dc33b845ee90a1a14259e278bc6190bd65a9ab4fc86b2d3e218c32d85e51e2e3474bbb8f1710d65a7c431865b0bca34743a28f3105a6) (ReplayFast.packedGroup 6 0x349c43198692a46553cb1f886910e209b43a286cf29ea20e441e84b51dda51e4ae9882d10d652ac37f92950e0e1c3c37291a12d923f8c0b691f3231e46acb33927f26860b54a3a87f71e723b7431d8fc4aa9f548c693886310d6553cab154cb8dbe1b84a6593571b6605b482d554f90e21b8436f90032c7e21a467b91a12a9e121416a826d22e63f8c0b694cb2e52534c69a554f90e20d041da92472d924684b1f886919ee1b8436f90030e8a4f4caa78e21305650a476d927128ea495ca2394b11e1648dc70c918f080657fa785c26d2ea23f6c0299236a38753d44388c7f28ea1e043be876f18ba31c48ac912f1c6644c48968c772a7a312c8d891c3295f188c90c5563ac7e21a4a91887130d21d14a7a917310d609b441c883d096a2ef4a138bd117f2349c4318ae7247233dc8d083b52d92558c91b816d231e47ccb338215295e4d0c76089eb2f4e3d1c785874510c61f9c71a86ab0dfe60cc38486c10d923dec8448edd0fee47ac718848505aa1e8477f8ec69e1749fc35a82d528ea31fc8188b831556297498f91371d4a4c14b0e8b6f2a3a59ec25a966710c6511c3c0876f1d8e29cc62e8c712bfe59fc20390231a7d49fe76092ef24fe386269fcc4b249e4c22a91d05110d5401ea3c90069e0f1784c15586990e261a43a2905110d561a6b1f88690192349c431887110d60efc169986904da41443678eed2ba6472ca1394f51e0e548c25a839f2f1e51d46858d3f288e5d44785586985a658fc4348cf7077e0eb4064887130d25ba4a6696c12f1e553c6838d0b1c32054491b918ead8321bc15d848924b25b0421c95feb0d30cec9235651a85e21aa693d63f10d2067caa7d63f10d221ac8d08fe2ad930aa4153886d0b9620acb64542790e21b5c3a29426af1b452cbc651fba26238ca8c6c3ff07ee4632974c2a92af53bfe43582af21660d9477f527f90d60abc151927f1dfe100497490b2aa6b1cc42e588350fc24864349876d28ea1b343b890e09cbb3974a3389eb24b609cca9a4e479c8e4ae2734ce691d5d429663f912ca0df08a4b6152cda8524b3285ccc771fe14bb655f90eb25da45a2a63c1a5034e5caa82dcd232e29501e387866d280d3b6ea149218af1b4ff4bc656ffa23e56dab1fd63f2dfe21aabd7d7af10c558feb4f963f10e2187476d563fac7e218c82d886d2d3e21bca6390b923a60f4447083d507a621c436b861d20de53d441384b502e621ac24492f721521aac9de9659214a0ac494a921f23f6553c70c918b1a4e05641fa9651032661a4c298d0f1c0a3c428fdd1fb1d8a3caa85cd05110d53cae0428f2b2171531eadc886aac7f5a7c438963f0c3a3b6ab1fc8710c3a5a7c36b865b20b621b4437886b2c7e474c1e99675298e12d4bc291ad02e649ac91b91d5042a0ed415380831a660d62b1fc86f10d61224b4f88710c3a1b5c32d905b10da5e14b1f91c11ffe05cc93596b5093646fc2578eef1ff248441da82b7080648dc80c90f91a2e4cac70a82352f455ad643796b502e621c430e91c11ffe416c436865b2c7e5e1443584892d3e1c8436b94ad10e2187443796b520b621b4bc291c11ffe21ac935926d246e12240b9969f0dae1c8432d963f28de12bc80c54ada95a5afca2b87030d6a0edc15392ef1e0a3e7c04283571a8235346a597971d9212d411993bf21a63c52a37cd071a2e4caca3786ab29de42fab5ad5b910d53b0e8978ec29cd339a4a33525780760cb417e4e4b9d4a39a47255503aa06495a984cbc52c2d5e36913978cab5f45749d18f2718b944ae6289256ac2f453c5ec93fd227a5e368ac941b225e54f4761ce3318ee456a862d1592a7a44bc63b8eb522b744b48984f4597de3d1288ad11518e93a86750915ab06b3a8463453a3a746456a92bd3a318d1453e5ee914ea27b2f745f95123a24644f2897cca9225d44ce6549132a26332a489851f58a1247d2861c0cb21855b56b6a8870aac73bd4ab154a1ae665282bb3d76710c9561625a9584ae172294b85581b831a606a811d02310cd34366869256aa5720aca954d0b9a1621aa94fd29f10dd5f8e31197e2a3430b448d04cf799ee60d2731ce6310d544a67579128aa9f218c90f80391d520eacaa7818b218a3b0a693d1d323aa349c1a2978ca17f08d485f54b587a2120ca5a4e2d826638b2bd7c2a52f5d392e72596169cdb11e4736574b807e11c4193974a9a573434695505bad465a7aaa5c1ff07aa552abb3c489009a3aa4bb38fff20b5525ea3b9832b007600c2d29496a2df217c283916ead3f5a7c89595af26120f4443896b523a65d54323944b2d3e56bc98488710c3a44341a0912b095e0f7c1f096d310d55d5632d88710c3a194cbaa910cad6b44acb4f88632b5e4c24438861d07a221b441583df07c2474ca67910d068221acb69c1a504da05ccb69984db09a5ad2bd1c08302114c26438930910da5e8c30e95af23a620ac43787e12ed63b64c2087770ede1b847aa95a2a61344acb4f930910d55e8e43188710c3a21bcad7969f22560694bd18ddd04be45ccbfd83b508e25dec01f937b1ace464c6aa8e851d9a3fa41f39671276a5d8c0428ec110d55fee984886a9bbb21bc895969f1bba0d04c20886d261221aa6eec86b10de377443197fb10be424c895969f10e221b441596ef240e1874c2086df0dc23aecac4847104da121416a981d299a)) (q (ReplayFast.packedGroup 6 0x59cba895332abe46ac0d396c3215d4fbe5fc86ff0e221c1c38789d71f7e4fbc7578f2d21d65c24b0e924f2d06450cb4c8aab2c2e57e4b7f54ab9a4e474c776980aa9771174a5d4d15b0163f5c69391d310c621c4b1f88690d6a117c13691731a2a21ac77686cf2fa24a5437f94750c4653d4a5586e3288e1df487096c91dea2364a5490031ab2560ca6982fd008234d2c05cfd71a4e474c43188712c7e21a4c05886b0d661ac4a548cf72d920ed413696cb23a60d0446e95092cea46e41ab8e212a0a46bc9c79428ad975b2c52e931f301658fc434887110c63f5c43586ab155644dc67b8d270d6645cc8ea8c5d208a31fca138bd11e9a2ef491c8b832062451c7a3914b0d6a0ed4b6492ef157e1ac4a548b6f23a62b9c9239545293621ac4318fd72c7e21a4438980b0d6609b435a86ab076a5b2497786b12952509c69391d30df60efc99e8d0b2d5246e4afa84c3098e4e1c0b3838106fa46dca128daf1f8608fcc19549b97f2526c25a93930dc23c0c710965114e63604976933b2c3a27aca8e8ea52cfe59ec8119764a7273d345de91d3236259d4625939327fa58f48ac9169225e5874719951d28da44c2a4dd137177a21c491c8b83228e3d1c5b794f529361b84914925b2c7a29cc8b494672c3a2acca8e8ac72cf65434bb2d24f2ec95b0e1f984992d860c1ac05cfd71a4e474c43188712c7e21a4435917319ee602c22e94bb208a51e4b65580b90e2218c7eb886b1a4e474cc058fe3177a21c4847923910d640c47eb963f10d2218c5c191471e8e349c8e9947514e6511c63f8e1d17f233dc5b7942717a245cc1368a5d263e2b9c8ea8aab18ba44dcb0890850682361ca8494f5246e356425a876f2a0e4bb4b338ec718e227acb0e95ff1d4a59fca8e83f1204659ec69f5085ac22297498f908f155644dcb1f886910d633dc693917323aa31747eb887110c6509c5e88f4d177a48e48188b83228e3d1c8a58a7318fe38745fc83b52d922dbc1368ae7210a4bbcaa28e5d10e2218c84796c910d60ed4b1f88691a4e3f5c136917319ee584484292ef23a651d4a2394af07f6388c78592929cbb312c9fe9159225e38cc898912d18ee54f4a0d92272cf65474976961c9fc721b47f194aea10b474ca3a9447284e3bd46ac932b210a399a857d583215d584652e931f211e2aac89b963f10d221ac67b8d2722e6475462e980b177a21c491c90311fae218c5c191471e8e474ca3a8a7318fe38745fc83b52d92509c5e88ae7034e067c123930f1a2a560c81b95091b024bbcb088c4b248e55149c2925b1cba27ac9828ab32cfe587485b924f1cc64c22c05d63f10d2218c1368d2723a6602c4388863211e5b2443583b52c7e349c434826d22e633dc74d92ef1fae509c5e88f4d177a48e48188b83228e3d1c8a591d314e631fc70e8bf916de297498f8ae723aa2aac62e913725da5874a8e967b244e506c721906718fe474c0d3819f206e4312833d06728f23574c3490c4b01721b43f09869252e602a862d509189655148624e9b9a2a3a6c8334e1dac7e21a443888631fae21ac69391d30192533470e8a5d263e58fc4348fd710e2218c43594271a1a032469391d31f4651d45398e5d26de2f447a68bbd211e48e48188b83228e3d1c8a59447299a131c26196c9076a5f44977963d18fe0cec67b8b6f22e609b457391d52a8a2aac62e930515665874a8e967b244e2afc563950d249e2f145ec96891c8645648978e33226244b463b953d18961f841fd92971ae24e2a70ec86d1c3a3f8e36f9284a11f58fc434887110c63f5c4358f4d177a349c8e98a5d15ce4594847845d297651e46ae8ed907b23f8a76cc7e710e221b4b9f976b10563b62847cbf910e238d4539942717a24c7ca3a93d317061fe42f485e11e06423ca7a86ff13ae20e43848eaf1e5a4fbc79b90eb2e125874a248e631e8e453c8e1d2272836390c8e1516581920eac19d978f22c95b2e43685cb10561f848458ed92d953f5e7eb887110da20ac43185cb2d960aa469391d30fc2422c437886b091205cc96683b525c61ad4977934110e24b8c311862128514d06bed91b120f64d041a08d0505765612971d63f10d221ac437817304da3f5c69391d310c621b43f088711056172c8458489252e4b8c4318fd710da1f8469391d32c7e21a494b886f02e609b4438882b0b96422c43584892fb651e46c486db29ea5bb4737932b2cce56141589826a5c70aec25790a926564e5404c8d05200e427a966c6ab1fae21c4436882b10c6172cb65869110de05ccb1f886904da349c8e987e1211621ac24492971b125f6c8d8907b26820d0415d8d05265656126c4d1d328f2188c833845d243138767d194ae9faf45f443550598786131c82c54af90e252bcc345523a4ce3b1ac34d0370bd221c441590370bc25b3a693c86310e258fc4348d2730d221b42e5882b0e721f8484596cb0552548c136886b2b723b64a3c86230c42419ca149285068237cc781982b1fae400c70e8fa3090a118c22991731b124b3470a92e302da389c7638d232e2a5d0a942c87110da20ac39c87e10b96422cb658ed90c461884a1494792c7e21a4136879d055253d469684b50ede60c46c484c1098a118c22985e920064a1471196e525de40847f195ff06525bda76cc8712d523b646f986e10ede1ddc8018ee91b11548e828886ab0d3) (q (ReplayFast.packedGroup 6 0x45cc4358871295621b439c882b04da602c0c695cf007e33dc1da967d0d6a1acc35894a91a62388470a829b060a4984760567d977a21acae79031170621c491c91471e8e58fc4348cf716de31fca55886d1fae3e2439c882b2e0a3124c05825f2cfa09b40c6817323160ed48b98d2b2bfe0a8477a841d0f3a55ec0ff9648a317462cc19567d98ba59f4438886d0e7252bca3a8d270fc240dcbb585e91b721b7c3b78ed4acfb297c98f9031170621a4136818d15ce4984758967d10d209b498583bf246e0ad47c3567da1d62fe4b3e54f7a9ee4c12ae7cb8318fe52ac4368fd71f1221c439c886b2e0a56e45de8c492c7e21a4136980b031a491457386ab0fbe36f4ae796fd1d22605c5399261291238647738e57055e34345fc931d2e0a21ac1578871295621b439c92b1105658fc434826d3016097c0c681730f024d443ba97cf20e65d6ca8c81e90682563496f82a9234e0f1c189922921663694726531d98ba4c7436f958d295e0f247908a5f1d6227ac4eb931f2cfe5d4cbe48f372d06398ca2496992f194c765fc94ab10e236f443597052b7221b439c87df1d22522453986ab170620ac55f8f8917a22ef4624963f10d2602c12f818d248a2b9c8d890730dfe4b1c3b78715017a5dac4eb89eb1556297c75891351d4e4b5c98e97532f9244dc89d8b79257e56dcb418e6328925064b0b4fd7ac7e21a48b9886b301621bc8288173095e3f5c94f92a29faf3f5c5fc963f10d2602c0c6886b10de05cc136848926c252ac4369705095e0aec85493952a1e27ac9b8961b18be2ef443887391056312412f924515ce31fc01f9239076a4444154957b2ed6297c6b58ea526de29ccb3f8b832f4e57ec7a390272f1a5c24b0e8e629faf58fc434980b031a21ac437817304da12249b09705095e494cafb570590e252ac4368739105658fc434980b04be0634bed86230c42549c9639429017a5c12784c08510e252ac4368739105658fc434826d3016097c0c680c91e12549c98583ab2fb646c483d8341096a02641c18fd706e60dd41548d7907364f3491b8031233e042490581d32429538e3f094e2a95721c443594ab0e8a45f2a55d4ab10e250d4367882d10d658fc434826d3016097c0c695d31dda472c83992c7096a02f406094a5250638f443083b7007e606caad96672ace05b47ce555b88f23b04aad91cf05463bd48c58153039d3e7615a8f9ca86b21ac43894350e8a45f2a1ac86b2c7e21a4a1a980b25ee09b412f818d10e245cc04c8ea31dfa0314c1183412fc2532c92384ad094e0ec41dc80e92c45608e751886b30164bdca1a963f10d21aac136982329ea05b425a96669d4750d4435980b25ee58fc43480990d5609b40c6887103fe608c1a097e1248e12b425382131d4550d64358871286a1d148be5435a95621acc0592f72c7e21a4136825f031a21c4a1a80bd018a030443093bd2ef2532c929969d06824bdc9208ee7055e0a94ba2958d234e126424d8f3b078e3c74a3b83b723d2038cab6577990d652aca1a980b25ee21c4b1f8869017a21849de917d13d64dc406080c517061aac5de8bf904be06349228ae729ea1bfc94a8dfd2ef212d441e88390e26275cae2917d10e253d455f8839107a12d47a68bd126e21aac136818d248a29cc93094671cae43ac79b961d228e3d1c8a593571a0205b40ff91df23d65484b5c8e6323854d5e355950926ae57d4a3a981727a5571652f969d1d5e57148758f372c3a40147a393bf1a02552c0b681ff18ba55f48ef97af18fe47aca908aab1d4e44a485b8e632f1a312c1fd918d01c635ca9dfc26d2a12494cafa54cb8dbe1b8435587e72572400ca6587d4a86b21acc0592f70d5658fc434826d04be063443892c71dfa07fc100917d284e50d49df83410dc21b7c95c92612d3a490477382af2e8a5634a8591a706e6126424d83c70422525a9dfd4ab10d6602c97b86ab2c7e21a4438825f031a4b1c1368efd03fe08048be9427286a47ac63f8aab17062ef45fc8ae7277e5aa48d886ff157e20f44138c4b0e2a1c244eb9135226e448c7df91692c3a44fc8028f4722ca2ef4b1f8869301606341368aab10d64bdca5586ab0dfe1c544eb9135226e097c77e8abf10e24efc41e92c72d52209c38481ff040250d48f58fbf22d2448c573961d227e40147a391b118963d3c6969555248a51d45398ea90f0249ac9ab94749d53519c62e8ab3158e58fc434826d10d6602c0c6926110e220f4a55942704be3bf40ff8b83177a2fe457394470fee1dbc7548fbf18e24a4ca8697231cc634528b2ca5f2d3a3abcae28ab3158e5434731978d18ba59e493591d4a86b50d4856548798ee3144631979aaa17542ca439744a95758fc434826d3016097c0c6930b10d6487c91b82b5077e21c4a5592f722ca509cb4e92532dad52ae8be886a9c5b07a471652a387c242b28adcc631c6631e48ad58239a0634240429823252a1bfc9238715254559f6b3e978c9a2b31fcbc652a3a5465422bcdd3a32f355e365e88f4d2f19349e438873930d13f5e042838306bd602ec058fd71a4e474c52e931f10c621c4b1f8ae710d2345455f94ab28f2188ca5d8c7f10d62e0ca1386cf2ba654d494a8bd129ea51d462584b5107a20e4a2387f70ede1df43c08a7318e2391c62e923920625b24b58914727de21b4136833b267a57dc68284c3098e) (ReplayFast.packedGroup 6 0x45f4257817304da414443696672152474ca938ec72e7e42d4222984b28fa1b0c362862b0c5a434292cd25910ca45f4436525990e21ce48d8834110de20aca67885f10ca21a4a93925918fe2b9c4ea913514e639a49b791232c1227acc14886125ce40a4813961d1cd640145c184890576317ca52886f10ca582424482bb2b160efc95a971326423e1c05181690dee3c8c8548fff1add52965fc94a51c4a3c849978bbd10c6297ca68972d2e825d747a392452ea6013470c95c31cc605a4bc694731891496643788652c12218424482bb10d221c442f82d524b221c439c91b1068221bc41594cf10ca5824430885f1b6e21bca1c886910ca122415d885f1b4240ec38a83e10d56545438092912e82464c1c197869b6f218c6db92d90bd25b3a92cc86d07a252d492c8f212d9a1c54355907f07061bfc153959305ee34ecab6549f90ca29cca4f4ff5844a3fd29bfc86310ca4914539885f10c24b9c4f58a5f15ce275455590969c3f387c430526da4da4fe2958cd0d10e21ce443292b12b12576c9bf96e2a54f11b41e892a6a8a7514c434511d97a23d3491353f9918e49ac91b52d793aa217c43089eb25ce4b5aa10ca7310ca217c43092e72ae1527e922949ea2332f4488c4e779cee5082be3d41b2f8e390c9fc8c4930695a1e5e38bd1266a489cb438eb7223a390c79f583598a260d4761980b1f1244bc62f915a9e7f3d1479f57c7a836390c79fd6331d854b764ff92dd1e7e042cbe3580390be600c93e850727cb217c93e910f27ca3d2c2a081eb2c9e3b4a6c2c5010aee49f2aedc8711056576cb544d3b9a760dda7cfc86504da494c437817324da49ac96593cf03da500c70c8f9f05620a946c290b321520cc493251c9aeba21b4415885f2392554c7ba8d46aaa71c7c391975d1b7a217c38a886d10563a448e48fab2aa65f8c93e86690ce2140479e947d243a4232948c7152b264a446a34da188c611742648865057636847c190a710c23c846da5527834e063496c541790de0aec24490a8aaa7554c42f583390ca05cc2579832a43b1a4490e573f90c621b4b9f8691282d554e2a09552a0d321a4a00827320d1396e5e88f4d1cb5514eb4f88649eeb217c38a97e30b1a3dd493e85c50d7a1ae4a29541790c6400c96c50ef90be14f42af4da190ca01541398da121dd4b6696c8862a573443c93e53d3a7f23122c06d11d301942d643281eb009a42d2ab8c9d513d660a4ab8542b90d60aeca15907e9ffb21ac15b82d11ff939de435848900a60ba473b50d9831a0b4c02980d521b13c1e3f38f0727a560ce9bf9832ab1b0abcac64e258e2a3dc43558e25257139f64308273019639f270fc0cd1c3d460689b91229cdb0cb473650a1a1425e32ad6c8212b5939b601e8e6cb0532754c14885eab9f3f449e7525d98a64972bcdcc772f35462619d84c92311497662f915d18c631e48998e3324ba44c2a55cc5330693b0e7508ec2b0174e8c8ae8f8918bd554e2c69552a7f33c9c9fc50f190e21b7c878563f90e258fc434980b295621b439c95cf2302505c435918110e252ac4368739105658fc434826d3016097c0c695272616487cbed907b246e12d404c9156a82f1b3cae991cb282e1bfc04c84b5076e1c446a491f11a8a3e828c0d5cf10e252ac43687392c7e21a4c05825f031a1b3c8c095d32396549c96392df10d6529494183b7007e48e4a5d82d508a6414494291e4a47331fc438980b295621b4ae791812a4e58fc434825f031a4b1ca5292390d9e2e0c4359031228e00fc05e89eb26e21ce4ae99283076e2dbc5fc960b282e5c145e8882b189209b49228ae714e64984a3394f72c3a5474b4c97671f1254d49218a5f229659fc9fe970916ee493c770941b274644bc7199131225a31dca9e8c5d2de61e0488892e90fa55d9eb1f88692b9e21c4367886b30160634a55886d2302097c963803f0e72574c9419417105621bc0b9848905765d9cac286e32221573e43894ab10da1ce4415963f10d209b4c05825f10d6573c04c8e2d1a064de4bf084b5095a129cbad92df0982118c9fb963f10e252ac436873910d209b443595cf288621bcc05825f031a4de468184851e1202141c195b91db221b439c83b526f655b49a1940ea7ef00fc9fb537990e252ac4368739105658fc434826d10d65c14ae780993016097c0c691b120e651e496384b5042a03149bc8d049a0721c4a55886d0e7220acb1f886904da21acae78f09010a3424681838322e6602c12f8cf7076a5d8ca17923702da4b7cb338ebf096a12b4839834121923694a1d84cb1fce133aa21c09910e212bc80394432361573eae7886b2c7e21a4136980b031a4984b998e191a56573cb1f886904da21acc05818d24c25ccc70c8b832e0a0abc539968517f2121443894ab10da1ce44158fd7157e3e247a695b917a22ef4624924515ce36f4b208d9118ba3b6452f8eb1263e43ac79b961d2f4e3d1c8a593fd252a56341e48f2113d6275cba9965b1cc64afca715295ac7e21a4c05886b2b9e09b40c692612e663864355929505aa5d2a695c2d51a55538e9138bc528362f64a9e93f3290d3b6643687df0d5621c439c882b031a4f3476c85cb2ed61a44311862129521e543cb94e32006347428187f92e2a3b748434d91a2e621b4136926b28425b643ce8d9128fa40949a190ad246e4422ae7d63f10d2)))) (q (q (ReplayFast.packedGroup 6 0x56b2839d0f12e5e5f449228b6f13aa217c43089eb25ce3bb47538bbd249a4cd4af5911d1cb556b662e8fea9ddb21c41d4818d21e2217c2a2882d0e223bb436795d32b5a4c1c8398705261a5c9c38f91ff2e3a373c8878591230e21b4a9b87d726055f5e878912f27465f5c7e855afa25e44ac62e95af1e4e47ea9f1cc5d22f23c9cbcd558fab1e5a6492693e327c23dfca864fd19fa231728abd4f5096a455c6c653a390da31247c493a3225647ea9d7c8712ba64eba897d63322ba44bc719913122964f748524f479f1237a4b3d8f47244e506c7219159225e38cc898914b2c664fcc5ec95eb170657c289ec86d1f1231245e8913d28364e8c7f5912f18ba38cc9b091312b2e540c8a54feb90da31247c49097aa7a4e8c8fd572f8e8a21c28abd157246d47ee897914b23f55ec6bd896352e5e58f2839c8710e8a20f48395107a46e4e2274fd17918e53a9e7538e4b2e123a7c573969f14e14c0e415887d260619c488350ed90be19ac876568fad1e425c5bc8fea9cd344d47348864a927524c6298e52a26731e489950a598f242927f8cc791fe13ff663b9132a29731dc852514f98a6318a8bccc5122f137a65bc8de8a25f31fc8974f479e8e453ab4cd6992295563eac7914aa7cb4f944314eb99d7221aa995d32b10d556b6ad68870ac2707fcb0954078fca501a9b0c17309124d82900d20110bd43c68788866a6572194244832d009a4cac7fe930ea1e343c482c96a310da21948be886aafaf0b7cbeb5059a0b25aec435505990ce43c443890590dae21b4415981f25aa188c31094290dce1bf282cd05910de5824432505990ce21ac169885f10c20ea443490f110de21c4432848904da05cc82c926d252e218c0c693612f9e494c98581e9037606c40dc82612a563e7c43687390dae59647379667205949b6a3c926d303e21b294bc85f10ca21ac43790f1252e218439088710dae45c44158739303e41ccbd08e6f0c4220fc41d94290e0a1c2c9475297a2fa21b2947c86502e621a4136866b303e172c3f09479251e4a5c98582152596399c05181bd1ef64c84844855720bd3f467e8826d3085480627f9200a9db09bc05094ed095e0f0481a8fb72625610ec2195ce9c97392c4325845819a6112b85cb831cc5610e91b9842b0b7217cb1a963d2c720a842c7985aa1e343c4432969f10cd43c6433886521e221b48be886aa1e343c4a3c887110de12bc432886904da05cc10a970b18fe60a442f903510c24b9c4ea913514e639a49b7912315ce49645b78ead29ee587498d966713d6188c4818c5f1d8e21ac5c19031091245f4a0b951d2d3254cc760921910c6297c922818d216a3a7cb0d8b77249e3124850521990ca21bc43584890d9e486435a942aa4331ce42e592190fc2548c72a4ec790e21ce4437886504da12bc5fc95d31d8e21acac5886324a60134afb582990ca60a4436917d10d560a6878947910de12bc432886904da05cc10a970b18fe3d345e889d5226a29cc734936f22462b9c92c8b6f1d5a53dcb0e931b177a3d1c8a58abf206a27acc14885f10c24b9c8148ac718be2aacab895df16ee4cd488e97c721e251e4438886f095e2194434826d02e60854b8586230c42240c5fc94291d8e218c0c6983310d55f1ebe3962729fd548e432826d10de12bc0b99667251e4a5ca914ec790e21ce4432826d10de12bc0b9966724321f8436f928f252e4b54763932b0566499cac2976aae17027c432886904da21bc0d2970b08ba358491050f190de43c4b048864a1e321c4878873910da21948be886aa1e33bb48788e2910d543c6878937f18922fe492c8b6f15ce275489a886514e639a49b789eb3052217c43092e72052409cb0e8bbd14be218c9229753266a4474a0d8c5f2a7a3d345e891231d5a4c6c7a3914b1c86493ca7f925d223258b45559096a1e349648788e2910d543c642f866b10c22194438886d10561f848d890f11bfe4f3483d976b0dc250b4801869b22d621ac70787d50fa21bc4c12886f090621c4415909f299e41ec8d48fe49c1f383c70397dc9fcb0aec0b98d052b094dfe7a68bd113aa44d44328a731cd24dbc8918ae724b22dbc75689eb3052217c43092e72052409cb0e931b177a3d1c8a5886918be21bc9bf8fe51be638a4435537f90c6297c9bf92452ea62ddcb1398351e4e52d463f962d2d0d60d692c8b6f15ce275489a886514e639a49b789eb3052217c43092e72052409cb0e8bbd14be218c9229753266a44747a68bd122463ab498d8f4722964dfc5bb9627178a396c7218bd910da3124c1a886510c60cec1d4886910de0b7426484712f225ab4435583598fe60d47a2962d1d6d37ce438885f0cd62184436882b23624f346f9886d10561bcc3709825a3fe60927f2cf4d17a2275489a886514e639a49b7912315ce49645b78ead13d660a442f886125ce40a4813961d26362ef47a3914b10d2317c43792451fca3c9ca5a8c7f224a21bc43292591fca21a4a5a9868a24b312c55591252f7e4cd45bb911d22aa45648978e33226244b463b953d1cb6589c5e24e29a2fa21927f2c8712d92217c33583a910da20ac8d88fe51bfe61a41d4885f05ba11c4a098e5f1dce38a4379933eb0d346c437d98689fcb20ac84f8fe4a4b3496443550ef90be19ac284871521dd4966434886510de21c442f82bb09124964a3c89030c46) (ReplayFast.packedGroup 6 0x1c54aa98d5b1a8e3eac93e930d1a161b148fa572fae5e509c8784ec19d82059c837821cae5f21a4878885f2e5e1aac38a88710e8a4c5c8f590eb1e0e53d437f93b707525f4419d978f1ebe54ba875c87121e21d1442f972f0e2a3d345e8886910ca09b455f8ae713aa44d44318a5f248a063475790eb1e6e5874b07886b2062581c42f886510d640c4431960f15ce275489a8a5f1d5e43acb0e8f3710d20634922972f10e24c5c87887450e2a3d345e8826d157e4b9c53992531e5a5c24a249593096a12bc45294f518ba1b7c3678bbd2dce5c2c1d497d11a1a0efc86c8e6d2dae4bcc70c82b52806351491b9408ae172fe4997970b0e464474c01941b255a425c6258f472b12596ca548d8513d5581e43089ed2c0e543c1e4805501a237f462e93472b1a2fe49d7916f177a29cc92992dd2aae3a9cb2d93e5289237a47a396e72cf6312c88e93fd2836425aa04d4091c29564e42f87150d56564c43184791a0a57dc9978f212e8257d4a4a94a1007a605c84d55f787525f4473695f6ac1f2194434818d2e5e09b4878886d2c1e21ac98388612c0e4e1473282b52e794c1e438886d10561f7c87887451ab6472498693072561356e42f871521e25d746ad509ba61a426cb4a8595219d5cbe57390f113aa44d45b7972f10d640c4438874517065dac5398e6921d65874a8e912f2a0212d4a7a86cf0dbe1b845de90032cf64474a0d8e5b17f257ac1d497d10df64934be29635309e5432a80c86b10d221941369501225e43c4b97887117062dbc57389d5226a29cc73490eb2c3a5474bb5874510be219443590310cd621a49739023249a583488e8e5b2bd62ef436795d3280e5c74a7a96f928e954064308e1f2a020f24050932aa25f5cbc435903121e221c45c18ae713aa44d45398e691e6e451c5e88f4d16de43acb0e951d2d325dac3a2885f0cd62194434912f1896407425a84af114a53d462e86cf0dbe1b845de90032cf644748aa95af212e31bc63887a70f521124c1f966b13aa29cc7348abf2a1a2aac907566ba49a57ac5ec93f317f259ac87883a92fa21bec379972b267e443c7c7501da25e312cb97886b206243c44388b8315ce275489a8a731cd23cdc8a38bd11e9a2dbc875961d2a3a5a64bb58745157e21a480e91cb040207fc5558bbd1dea483cb3d911d22aa56bca1e90f12e5e5dac4388b8310d640c45b78f4d17a22194573886918de31c422587a7089260fca86924d2bd65b245ec88612c0e4e249f9543da12e3174a1e93f8a03b44bc625972f10d640c4878887117062b9c4ea913514e639a479b914717a23d345b790eb2c3a5474b4c976b10d22194136885f203a3174a8092e720464934b06911d22aa425cad78c6f2a665b229c4c0d117f15406430960707920284a8093892bc55b2663790f118e21ea43d396c910be40c43358f4d17a23eacb8e8bbd2bd62f649f98bf907525f4419d95f71cbe3414196804d29324d9c69c97e2a25f21c487887452e5e1f8489784b52b1253d4310982aa25f21c4415972f10d640c48788b8315ce275489a8a731cd23cdc8a38bd11e9a2dbc875961d2a3a5a64bb5874510be2194434826d225e5cbc3f0887121e21d14435886910ca09b4be8986928f2188431198312852511ca6396b12ea257da897cbf9255a44bc136926b203a51e410093f9213e47549e2512fa75e31745de912f27e62f64af5924d20464b9c4308e1f07920284aec932baa020ad491b501d84da49ac0b98215203a027c8ea932b2cf1408e4ea8e69157e5ae44f583c90142540415a95d9246e408c8bb9776abb30f240509501056a0abc02a89d51cd209b4aec9389280204846a4925b1c325c2468f8f2d2e4a297419f93a71aa60d449d0576b90e21d1443687e110565dac69388710e8a21b43f0976b0c42188cc1598310ede53d2693cd2720f634c43bb85e11de15f8ebf19830ae5f2dbc4328ae721e2275489a885f10c6297c9228eaf21d65874b978bf910e21d149d78bbd2636506c88e93352e1229cc796531b95ce275489a8a5f1d5e3cdc5b790eb2c3a4c6c7a68bd110be2194435972f21e221c43a293af177a5b9c8188bf910c6491443492ad227a0d0419f833d29ea12d49e3833d014245dc8839508a78f4f1cb848b832bda43c4438874504da44bc9d195af18ba312c24482bb2c264f3c8d892332f660dac803513d95ce275489a8a5f1d5e3cdc5b790eb2c3a4c6c7a68bd110be2194435972f21e221c43a293af177a5b9c5fc92ad206221a4431818d248a09b453992531e5a5c2499a8b83249a57ac5ec93f3227a44bc62e8173095e5da4935984d279d5cbe57389d5226a297c75790eb2c3a218c5b7886910ca2afc87897d12e5e2aac907886b20622e0ca8e97d720e60284b358eed177a59ec88e8e5b2bd64934a4f95deafaf2b9c4ea913514be3abc79b8b6f21d6587498d886b20622f447a690f110d22194136886310e22e0ca8e9699077e436442f833b2e5e5f441d497d729da0284068805502423174b3585951dda2ef4b3d911d1c863fac23c918728e2443c93e86f322ad5f5e57389d5226a297c7578f3716de43acb0e931b10d640c45e88f4d21e221a4432886317065474b4c83bf10be2aacb9797d10752491455f886113d64b5c9738ea7249a583488e8e432fae3bb45de95eb17b23d1475b962d223e54a4ad897b12d9a)) (q (ReplayFast.packedGroup 6 0x219c8ae9043034a5a7c13b83c905aa520415a8f4100aa43c49ae8fdb2dba576ca00947924464b142608d7526c95b7eb97886b10ca1214776915d20865a7c13b83c905aa520415a96df1e820154b5896e122ee48dc75f84c104c24b8275fc2771d7e3424194947726ca09747fa525390c6219c4358eed07925cbc16a886529020ad48ae9177246e1214821969f00aa494cb6e84c120d14806b978eed2402217c438882d0d9e462487896a90c463b5c9d74eed90be2184438886721e23bb468695530e2a38d49db90ef1ee2164c2c88745265e1aac80187230ae65c546f686212da9554eb97955308d6217c43394532f4213042628d0d17f2218477688651e9a2e0c435903113aa27ac9738e4b226a4dbc555969f15ce44ec8a393052c3a09b424282d52d6219ac55f920f17a243c45b7985b2a3a563ca86924d2c1a4474a0d8e4327c60a9cb97846b10be21c4a29826d0cd621ac16a90f10d9e480441685452b3a5aa49d4941328f2188c1a68ed5096a341476053e3977a57ac5ec93f308ba4f8c88c962d2842447aaa9cd0d1dda2184433887121e221b4399955310e2218477690ed177a312442f886728a65cbcbd084c1098a34345fc88651e9a2e0c435903113aa27ac9738e4b226a4dbc555969f15ce44ec8a393052c3a2afc9078bd116de5474ac793fd2cf64474a0d8a7328425ae492695eb17b24fcc8bc50ed90be219c388920121da517c8d957a19a1a217c43888671dda218487887452f423e2438a93b721de3dc499786ab20061c8c2b997151bda48ea7c4cb8310d640c44ea89eb10be21849738e4b226a4dbc555886710ca5a7c573913b228e2f447768f4d2e5e1214878887105aa514c0d287451a1a3e249d78bbd2dce49d462e846b17f24c14b0e96b10cd62afc9078b6f30b65474a86967b249a4474af5941b17b2390c9f99633229e4464b169421223d3e26b97886b10ca1214878887105aa217c43387451a1a2fe44308eed1e9a2e0c81889d513d64b9c725913526de2aacb4f8ae72276451c982961d2d6219ac55f920f17a221b46248f891056172c3f091c91a325dcc8458b6f1f561e74a8e971d2bfe5a645de963d24964ff4b3d950d223a4934a0d95eb17b24fcc8958a73284240ec52e94932f3534364308eed10ca3d345c1886b206227544f5885f25ce392c89a936f1556219cb4f8ae72276451c982961d2e5e21c4a2981a5090a0b54b58866b157e483c5e890f109923434a6687452c7a0354069950d29ca5a0c4368c491b7a20ac2e587e11a325dcc8458fab0f3a5c749db8bbd16de398c926911d2bd645545ec8e5b2842447cb168eb71e8a521c62e8e772db146ce42f88670a8a43c4436873323664dcca2e4eed90c2219c42f887128a65cbc431819b10ca3bb42648bf915562afc52f92d713aa27ac9738e4b241e44d49b793051d7a3e9c89f9005248a3a9c5c1886b090a0b54b5890f10e8a5a7c57396831b7a4c1c5de8e63223a506c72197b11e9a2f44818975d2c72447caf895eb17b24fcc748826d08ba4f8c5398eb922313a467488870af635cbca2984c917f22e0c5de8e63223a506c7a6969f15ce09b4435848505aa5ac48188bd121e22dbc92695eb17b24fcc8bc97b1223e58b488c94ab27c6453c1e88c5caf63217cb9782d52f614f8ea5593e3229e312c62e96790132401caed5179ae5e13245fc84c1098a5a7c573886b090a0b54b5890f110da3124a438f8922565e6c22e8c5d22f25b6415d911924e658b488f8f0d1c9a58f2983d3af10bd3bb64ea913513d6217c43092e71c964dbc55593051f4e2afc9078a5f25ae3af489f900510ce218c43292451d4e2e0cb418dbd2d3e2b9ca29826d2e5e21ac24282d52d62066c81890f11dda2ef4731911d260e21844338aab157e297c96b89d513d6217c9738e4b241e44d49b793051d7a3e9c89f900510ca218c9228ea717063bb45de8e63223a21c443596831b7a3d34b4f8ae72e5e121416a96b128a6066c238903117a243c468694cd21b258f40699791223e569c62e95f118923a44af5915520e658b45ec93d2a60f2fe4a0d8e4320765d749838f4b2c7229ccb478eb92bd64464c068ea0a0773bb45de886b2e5e40ec7a6969f15ce121416a96b110be514c0cd903117062f445b7924d2bd62f649f98dc724ea3174b198eb5223258b4bd8911e9b8f5cbc43582d521e221b4a438f8918ba3a8420e91192bfe371cb1657b1ac6a5ec4b1c9789076e4ae2776c86b10e25cbc16a90f10e8a217ca29826d03364ebca668eed2b424c1a9f1d12b27c6453a750cea129563ff475a8e3318ba44c495390b918923a7a980d72f10c2219413981a526021214a0a80551cfa0f2470f9731268e385469291a11dce37da8aec8692d3e2192900c85f0e224802bd0c8272f41453e8a7915d22663fc4719525390ca09b4929972f2e663b9c242819101424c048fe9731308a0f24a84905706ee084c8614eb5a2ba3ad291dc62124754f4e75b8f45290d5686b9784c903220b7406a80d32b425392a43d63310da31247c494869d6b453c8998eb51fe344c47f88c7327a6445295cc58f2571554e3f891c8a7a74f4c625572fae5e219a6decbd11e9a21ac8189698ae5f5cbca1390f0a3032aac8c0572fae5e5a7c43250c3856a0abc8618e149c3f09bc70f4e9190da20ac878873110be1f7c7488dbd0d56) (q (ReplayFast.packedGroup 2 0x5ac47a6903117062f44878886715564574b4f866b226e4624573916917f2587489f90052dbe2974757920f2a1a5a0cb4c904310da312c9fe9201177a398c88e941b2a7a29cc98096dd1e5a5004090859527622dbc92695eb17b24fcc8a7923f22325e6cb168f4b223e52e4afc5043ae5e21ac43284851dda) (ReplayFast.packedGroup 1 0x86721e258fc43250f1a1e2219ca13925310be2194435972f1dda0f2416a8f412c6a028413b89d5226a460455f94a718ba520415a8055090a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800400000404000040000000004000000a020000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800400000404000040000000004000000a020000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800400000404000040000000004000000a020000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 77, 85, 87, 114, 154, 174, 182, 206, 219, 235, 250] 0x40008000800400000404000040000000004000000a020000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
