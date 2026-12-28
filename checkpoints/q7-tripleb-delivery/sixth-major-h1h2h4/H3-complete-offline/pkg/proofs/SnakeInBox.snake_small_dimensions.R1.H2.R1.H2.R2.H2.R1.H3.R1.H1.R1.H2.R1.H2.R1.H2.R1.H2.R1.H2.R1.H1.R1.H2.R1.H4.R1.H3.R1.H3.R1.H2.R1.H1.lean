import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xe6dc638a)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x153ea028e)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x13783e)) (leaf 0x1aa334648c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1be36c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x102dfe260)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17def42a6)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13766727e)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15224444809) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xf5de4258)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xb212422809) (leaf 0x14d8ea)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x128e4a276)) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439835) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x10de14426)) (leaf 0x1722dc5a899)) (.fork (leaf 0xce19431823) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x14267d4f8)) (leaf 0x1ba3546685d)) (.fork (leaf 0x16a2744a893) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 15 5 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 46 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 19 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 52 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 26 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xeddd4254)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15e6b5568)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12163b272)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc35867) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x10960b264)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x18bf102ae)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13be704de)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e27c4888f) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xfcdf225c)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1508f0)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x130e5a27a)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x113e2026a)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x17a2d44e895))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x14968b514)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x12789e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 17 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 32 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 25 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 39 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 21 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(inc h 36 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 28 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 43 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xe9dcc252)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1498e2)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1388c0)) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x105603262)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x184f022aa)) (leaf 0x7e0dc0f817))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x139e6c280)) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2444688b) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12e82c)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x16c6d129c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12ce52278)) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d432855) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x110e1a268)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619c31823) (leaf 0xde1ac33863))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x145e84506)) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 16 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 24 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 39 3 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 35 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 27 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 42 6 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xf1ddc256)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1626bd578)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x125643274)) (leaf 0x1a233464851)) (.fork (leaf 0x1e61cc31833) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x133836)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2bd)) (leaf 0xda1ac1682b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13f677282)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224446889) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xffdf825e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1776e72a2)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13466127c)) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x20220438861) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13683c)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a433865) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14685c)) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0xe45c124e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 18 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 33 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(start h 6 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 40 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 37 6 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xe7dc838e)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x156ea6290)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11b62f26e)) (leaf 0x1aa33462845)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x103e00260)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1816fb2a8)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13866927e)) (leaf 0x1c23646b899)) (.fork (leaf 0x1922a444809) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xf7de825a)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1696cb594)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13c848)) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1348b8)) (leaf 0x1822e45b899)) (.fork (leaf 0xe61ac33863) (leaf 0xea1cc2a853))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x144e82286)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 15 7 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 30 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 23 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 20 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 52 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 42 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x12b8a6)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1616bb296)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x12363f272)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x10a60d264)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2b5)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x13de74282)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x11018f) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xfedf625e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x151872)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x13365f27c)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b839) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x114e2226a)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x14c69128a)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722844c889) (leaf 0xe35bf24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 32 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 25 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(start h 2 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 40 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 22 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 37 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 28 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x12a824)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14a864)) (leaf 0x1fa3d4798e5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11f637270)) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x106e06262)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1887092ac)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13ae6e4da)) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2744680d) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xfb5ef3dc)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x16f6d729e)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x13d8ca)) (leaf 0x1e636c69893)) (.fork (leaf 0x1ea1d432835) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x111e1c268)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1448d8)) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 31 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 24 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 39 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 21 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 27 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xf3de0258)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1656c3298)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x126e46274)) (leaf 0x1e234466851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10ce12422)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2781f) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14167b4f4)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12e25449883) (leaf 0xdbdb024a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1308b0)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a6ed2a4)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13f8ce)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x14624c41803) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11762744c)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21a433865) (leaf 0x1da394668c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x150e9a28c)) (leaf 0x2023c4778d1)) (.fork (leaf 0x1762744d893) (leaf 0xe5dc4250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 19 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 33 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 26 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 41 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 29 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 45 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xe75c738c)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x148860)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x11a62d26e)) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1f63cc6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1035ff260)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xba15429845) (leaf 0x154878)) (leaf 0x7e0bc0f80f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x137e6827e)) (leaf 0x1b235c6a859)) (.fork (leaf 0x15226444809) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x12d8aa)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xb214424809) (leaf 0x168eca29a)) (leaf 0x2023fc60881))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x129e4c276)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x10e615428)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431843) (leaf 0xda1ac2684b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x142e7e4fa)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 15 6 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 23 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 52 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 26 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 41 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xeedd63aa)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1021041f839) (leaf 0x15eeb656a)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12263d272)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x109e0c264)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x18ff1862e)) (leaf 0xda19416825))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1418d2)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15e27c4780f) (leaf 0x124818))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x12f8ae)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1736df2a0)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13e84c)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1dc33837) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x11462126a)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3545a895))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x149e8c516)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644a889) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 17 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 32 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 25 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 55 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 28 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 43 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xeadce252)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x15aeae292)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x11e635270)) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b435865) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x105e04406)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15687c)) (leaf 0x4207c0e81b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13a66d4d8)) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2344580d) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xfadee25c)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x14f86e)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x12de54278)) (leaf 0x1e635c69893)) (.fork (leaf 0xea1942a835) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x11161b268)) (leaf 0x1f22e45b839)) (.fork (leaf 0xe61ac31823) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x146685508)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4b893) (leaf 0xdfdb836e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 16 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 48 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 31 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 24 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 39 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 21 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 27 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 42 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x12c828)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x14c8e8)) (leaf 0x1fa3ec798db))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x125e44274)) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x10c611266)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x63e)) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1428d4)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a228448889) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1005f93f0)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x152874)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x134e6227c)) (leaf 0x1ee37c6b897)) (.fork (leaf 0x14622c41803) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x116e2626c)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c32849) (leaf 0x1f63cc5d8b3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x14fe9828c)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 33 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 26 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(finish h)⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 22 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 37 7 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 29 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1298a2)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x157ea8290)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11c63126e)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x131832)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15587a)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x140850)) (leaf 0x1f23646b899)) (.fork (leaf 0x13623445883) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xf8dea25a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x14e8ec)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x12be50278)) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ea1d439835) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x110619268)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619c31823) (leaf 0xd219c32863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x145683504)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744a815) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 30 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 20 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 35 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 27 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 42 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xf0dda256)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xca15422843) (leaf 0x161ebc576)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x13a8c4)) (leaf 0x1c2344668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x10ae0e264)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2b9)) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x13e675282)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xff5f725e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x176ee62a2)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x133e6027c)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3b83f) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x11562326a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1f636c5d89b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x14d69328a)) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22e44c889) (leaf 0xe3dc024e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 18 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 25 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(start h 4 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 40 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 22 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 56 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 37 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 28 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xecdd2254)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15deb4294)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x139842)) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21bc35867) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1328b4)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x15787e)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x13b66f4dc)) (leaf 0x1f636c6585b)) (.fork (leaf 0x10f18d) (leaf 0xd55a3246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xfbdf03de)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1706d929e)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x12fe5827a)) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc39867) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1358ba)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x148e8a512)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe0dba372))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 17 3 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 39 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 36 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 43 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xf4de2258)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd212423809) (leaf 0x165ec4298)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x13b8c6)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10d613424)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xd619c32863) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x141e7c4f6)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdc5b124a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1025fd260)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe615429843) (leaf 0x153876)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x136e6627e)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x11862926c)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba36c668cb))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1478de)) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1762744d88b) (leaf 0xe65c5388))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 19 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 51 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 26 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 41 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 23 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 38 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 29 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xe75c7250)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1546a128e)) (leaf 0x1f63cc718b3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1378be)) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x102dfe3fa)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e6f52a6)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1376674cc)) (leaf 0x1b235c6a899)) (.fork (leaf 0x19224444809) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x12d82a)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xd212422809) (leaf 0x1686c929a)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12964b276)) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d439855) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x10e615266)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x142e7e284)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2744a893) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 15 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 23 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 52 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 26 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xee5d53a8)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15eeb6294)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x121e3c272)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x10960b414)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x18c7112ae)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x141852)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x12f82e)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x172ede2a0)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13165b27a)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x113e2043e)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee1a433827) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x149e8c288)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0xe25bd24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 17 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 32 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 25 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 55 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 36 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 28 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 43 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xea5cd252)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x15a6ad292)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x11de34270)) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3282d) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x105e04262)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1857032aa)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13a66d280)) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744688b) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x12e8ac)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x16ced229c)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x12d653278)) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d42a835) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x110e1a432)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe61ac31843) (leaf 0xee1cc33863))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x146685286)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 16 5 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 31 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 24 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 39 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(prev h 27 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 42 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xf25dd256)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14c868)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x125643484)) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1338b6)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2bf)) (leaf 0x7e0ec1782b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x142854)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a224446889) (leaf 0x12581a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xffdf83ee)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1776e75cc)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1346614c0)) (leaf 0x1be35c63897)) (.fork (leaf 0x12622c41803) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1368bc)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21a433865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1468dc)) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4e89b) (leaf 0xe45c1380))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 18 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 33 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(start h 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 22 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 37 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x129822)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1576a7290)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x11be3026e)) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x103e003fe)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x181efc2a8)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1386694d0)) (leaf 0x1b235c64859)) (.fork (leaf 0x11e23445883) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xf85e925a)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14e86c)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x13c8c8)) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc2a835) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x10fe18268)) (leaf 0x1822e45b839)) (.fork (leaf 0xd619c31843) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x145683286)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 30 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 23 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 38 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 20 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 27 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 42 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xf05d9256)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x161ebc296)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a844)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1bc3584f) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x10a60d418)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2b7)) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x13de744e6)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12223c46889) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xfedf63ea)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1518f2)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x13365f4bc)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x114e22442)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1be36c4f89b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x14ce9228a)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22844c889) (leaf 0xe35bf37c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 25 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(start h 3 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 40 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 56 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 37 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 28 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x12a8a4)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14a8e4)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11fe38270)) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x107607262)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x188f0a2ac)) (leaf 0x7e0ec0f81b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13b66f280)) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xfbdf025c)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x16fed829e)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x12f65727a)) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39867) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x111e1c436)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x148e8a288)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 31 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 24 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 39 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 21 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 36 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 27 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 43 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xf45e1258)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xa212423809) (leaf 0x1656c3584)) (leaf 0x1fe3ec798db))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13b846)) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x10d613266)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1be17c2781f) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x141e7c284)) (leaf 0x1c23746689d)) (.fork (leaf 0x16625c49883) (leaf 0xdbdb035e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x101dfc260)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xb615429813) (leaf 0x17aeee2a4)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13666527e)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x18624c41803) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x117e2826c)) (leaf 0x19631461883)) (.fork (leaf 0x1d21a433849) (leaf 0x1ea3946a8c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x14785e)) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b62744d893) (leaf 0xe65c5250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 51 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 26 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 41 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 23 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 38 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 29 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xe7dc8250)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1488e0)) (leaf 0x1f63cc59873))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11ae2e26e)) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1035ff3fc)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1548f8)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x137e684ce)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19226444809) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xf75e725a)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xd214424809) (leaf 0x1696cb29a)) (leaf 0x2023c460881))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x12a64d276)) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32835) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x134838)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619431823) (leaf 0xde1ac2784b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x143856)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2744c895) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 15 7 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 30 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 23 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 20 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 52 7 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x12b826)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x9611421803) (leaf 0x14b8e6)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x122e3e272)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x109e0c416)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2b3)) (leaf 0xea1941a825))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13d673282)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x124898))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xfe5f525e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x173ee02a0)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x132e5e27c)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x114621440)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x14585a)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22644a889) (leaf 0xe2dbe37a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 32 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 25 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(start h 1 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 40 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 55 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 37 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 28 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xeb5cf252)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x15b6af292)) (leaf 0x1f23d4798e5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11ee36270)) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43582d) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x106605262)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1568fc)) (leaf 0x7a0ec0e81b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13ae6e280)) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19a2744888d) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xfb5ef25c)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x14f8ee)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x13d84a)) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x11161b434)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x144858)) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 16 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 31 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 24 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 39 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 21 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(prev h 27 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x12c8a8)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x164ec2298)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x126645274)) (leaf 0x1e234466891)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10ce12266)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2d84f) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x14167b284)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a22c448889) (leaf 0xdb5af24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x130830)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x1528f4)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x134e624c2)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18622c41803) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x11762726c)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c32829) (leaf 0x1ba354668c5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x15069928c)) (leaf 0x1da3946686d)) (.fork (leaf 0x13e2744d81b) (leaf 0x1288a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 51 5 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 26 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 41 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 37 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 29 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xe95cb252)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x149862)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x138840)) (leaf 0x1b232463889)) (.fork (leaf 0xe21b43582d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1318b2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1558fa)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1408d0)) (leaf 0x1b235c4c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xf95eb25a)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x16bed029c)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x12c651278)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x110619430)) (leaf 0x1722dc54839)) (.fork (leaf 0x1c61ac33863) (leaf 0xda1ac32863))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x145e84286)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 16 3 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 20 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 53 5 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 27 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 42 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xf15db256)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xca15424845) (leaf 0x1626bd296)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x124e42274)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61d439863) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x10ae0e41a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2bb)) (leaf 0x7a0ec1682b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x13ee76282)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a224447889) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xff5f73ec)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x176ee65ca)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x133e604be)) (leaf 0x1ee3646b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x115623444)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x17e2dc578a7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14d693524)) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe3dc037e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 18 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 33 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 25 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(start h 5 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 40 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 22 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 37 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 28 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xed5d3254)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x15e6b5294)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1398c2)) (leaf 0x1da3346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x108e0a264)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1578fe)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13be70280)) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xd5da4246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xfc5f13e0)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x150870)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x13065927a)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33837) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x11361f26a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17e2bc4f88f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14968b288)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12781e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 17 4 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 25 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 39 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 21 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 36 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 28 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 43 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xf55e3258)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xa212422809) (leaf 0x165ec4586)) (leaf 0x1f63cc6d8bb))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x128649276)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10de14266)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x14267d284)) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2644a893) (leaf 0xdc5b1360))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1025fd3f8)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe615429813) (leaf 0x1538f6)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x136e664ca)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13224444809) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x118e2a26c)) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1b43584b) (leaf 0x1b235c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x15369f28e)) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b62744d88b) (leaf 0xe6dc6250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 19 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 51 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 26 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 41 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 23 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 38 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 29 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dd2624c1a103d9311e32c84bb0de612ca5a7cb4f16f130de61b8658988b18b4317866c98870b7436082de9883141c30d85de96c72d8c32e4c3f8aae2dd261ec65b187a1b0c1304c3d84ca196a61dc4a30cc130e603c83df0cb130de2518c30986b09341248b729867195c0908325177d2d862bb8b610af130c632c8631096130be09082e4985b198424d8c2b8c42182a614c18903ed309e0b78656984b198430887050c19308e328806b040202f2610c1a7029e07b260fc4250ca130761648c1b86be0cca60cc5c70b9a19b260bc3630c661962609c57f18253056140828316e52d8e5b185651827160c5bc4c1180ee0712607c35f06c212da606c0e701d22dda605c659039e1aac0e54b638cba15845b18564981309ec13b8b72980f09fc13e8b72980b0ae415d853d0b4d300e134826b16ed30065528ab497872f0c4944bff9786249a5fecbc312492fee5e1892297f32f0c4904ba9975221025fbcba9107d2fd65d4883c97e72ea441d4bf1975220e25d3cba710652fbe5d3883097db2e9c4174beb974e20b25f4cba710552e665cc881697cf2e6440a4be59732204a5f1cb9910212f865cc880e97bf2ef44034bdd974a1eba5edcba50f592f665d287aa97af2e943d44bd597621e325d5cbab0ef92f4e5d5877a975b2eb43b74ba1975a1db25dbc75f176e2e843a84bd1976e1d325e7c64f074d2f36325839a9797103431f84e697931124225866c978f2df41e2854707792f1606e8652978724745c0891e978312f425f84c109862de429985370cd92efe0b586569663018402d4b9d8f0a1e1c5cbc3cd00de19725ccc80b16fe20325d3c82710522e8e5d18467024a19625d1c1230cad2e7e42188451737050432a4ba9906a2e1c41b4bbb8fee1fd43e4869f0f952ed63ef80c70fc12ef65de87f10fbe1f845d78bbd17662e943f88bb50f3e1ebc3e08bbd174a2ec43f88bb50fe61f5c3ec87c90f961ef43d68bbb0f392ebe3d9869d0f692ed63f087df0f2a1a4c3cb4bbd977a2ed45d287b117661e8c5d7879317561e0c5d48b9b173e2e8c5d38b99172e2acc5588712972f2e5c3904b9997321cba5d3cba70e712e8e5d18746973f2e7c3ab4b9b97361d9a5d4cba90ee92ed65d28bb317622eac5d687c50f8e1ecc3da87af0f3e1e843ca87970f1e1df43b78bb517422e743a787510e961cfc598873c976b1d7c3ac875b019a2ed25decba517662ec43ed87dd0f921f2c5dc87c10f5e1e845ddc78d0f0a1a343c34bb98f961f243d986990f692ede5db873b16f61cf25dbcb9d0e7d2ed62168652974b1e945c287a697672ec45d7879097632ec45d98ba517422e743b087630eb61d3c3a8874b0e7e2cbc39e4bb3975a1dc25d8cbab0efd2ebe5d78bad17521dca5d7cbab0f012eb63b48b830ed52eae3bb8b7d0ef12ea65cd8ba50ec92e6e5cf8b9b0ea92e7e5d18b9f0e892e8e5d38ba30e6d2e9e5d38ba915622abc3884ba9972e1c7a5d3cb990e592e965cd8ba10ea52e6e5cf8b9b0e852e7e5d18b9f0e692e8e5d18ba5155e2ab43874ba5972e1c725d1cb990e552e865cd8b9d0e812e6e5cf8b9b0e652e7e5cf8ba1155a2aac3864ba1972e1c6a5cfcb990e512e765cd8731173a2e7c5548aa70e112e7e5cb8716973b2e643924b9b97362e745558aa90e152e765cb871897371c9c5ccc64d0e452e5e3248714972b002436d800a9727002436c800a9723002436b800a971f002436a800a971b0024365800a9717002435f800a9713001433e8006970f001433d8006970b001433c80069707001433b80069703000433a800296ff0004339800296fb0004338800296f70004337800296f3193c325866896ef1934324866696eb192c327866496e71924326866296e3002c323800896df002c322800896db17ec0054b6b8bf2002a5b4c517000d2d9e28a800696cb144c0034b638a22001a5b0c50f000d2d7e27d800296bb11c40034b5b88de001a5acc46d000d2d5e235800696ab11a40034b5388ae000a5a8c3ed000d2d3e1f58006969b0fa40034b4b87ce001a5a4c3e5000d2d1e1f18006968b0f840034b438776000a5a0c3b900052cfe1db8006967b0ed40034b3b8766001a59cc3b1000d2cde1d78006966b0eb40034b338756001a598c38d00052cbe1c58002965b001c1c480049657001c1c380049653001c1c28004964f001c1c18004964b001c1c080049647001c1bf80049643000c1be8000963f000c1bd8000963b000c1bc80009637000c1bb80009633000c1ba8000962f000c1b98000962b00241b8800a96270db40044b1186d20022587c24700092c3612280049617090c0024b0984820012583c23f00092c1611e8004960708ec0024b018472001257fc22900012bf6113800095f708940044af9825e001257bc12d00092bd6095800495e704a40024af1824e0012577c08900092bb6043800495d702140024ae981060012573c08100092b9603f800495c701f40024ae180f6001256fc05900012b7602b800095b701540004ad980a6001256bc05100092b56027800495a701340024ad180960012567c02500012b360028023000d2b2e0028021000d2b26002801f000d2b1e002801d000d2b16002801b000d2b0e0028019000d2b06000801700052afe000801500052af6000801300052aee000801100052ae6000800f00052ade000800d0005) (ReplayFast.packedGroup 6 0x2df402d4d97816e19426cac0c10ca1364e05c86509b2302ec3284d8f817e19426c6cb7b004d362e0b886569b130b8432f4d8785ae197a6c2c2db0cbd360e16f865e9b0305b432b4d7f82ce19526bec1650ca935ee5bf84589af3072432c4d77838e19626bac1cd0cb135ce2f1865e9ae3179432f4d6f8bce197a6b6cb930c8535ae133865a9ad3097c32d4d678c1a19826b2c6110cc1358e30486609ac3177432f4d5f8c2619826aec60f0cc1356e30586609ab3036c3294d5781b2194a6aac3350cc1354e21986529a9f2df41de4d51886e194a683c42f0ca52ebe21886529a7300dc32a4be597ca34e43ff88010fee1fd45dd8baf1a721ffc5dd87f50fee200422086530fc21f943e78d070f6602b43da4baf8ca203bc32987df0fca1f3c6838bab8f6610443da4d399a722eac3f087df175e2eac3ef8d511a72353c68387d10f6e2f5c67a8b9d17a62e846828bd10e921a0c3a54d5197561f7c69c86510f961f3c6a78d06975f1f243e78baf1a0d353e3d980950f6935360c48d4b842a07e26a4c9d7193e27626a3c1630ca93516128825516e5350e05480a516e535062d086fd0b4d3106620865e9a7f0b1c5b94d3d81be194a682cd050eb92eae5d587e898a7314c53d4d3b98a629e269ccbab0fd52e765ce878899eb33d43cc4d378cba141c2e085609a6b06dc35381ba9a67141c2b44d31931a09b44c74cf196fa09ec6784d2f918e13144644d2d93ae16144ec4d2b8b6a32942d1851b16e934a629483990caa00dc3284d27997e094c2d14d25891606145bc8b8916ed348e4818bb51201348646a88d7118e232445d86bd1165347e25886589a3b194405c8695016d346e195865a9a3304841764d17864a343a68ac1730cad344e5da84f109e6195c329832d008a2efa688c11f023a196427886569a1f0c2436283009a1b16042be866c983714fc2a18c1b0cc1342e32880c10d0202f2684c13f03fe07d2618c65907b630c25efc329026e0c325dac219043e196427c86529773080c0f74ba584062ece0f78bb18352069c5b94bbd87b610ba5edc13f03dd2f7614b85850cb92e66131865a974f2dec1c74ba9822619525dbc98d04ea263a681cd03176e2ea45d38be7104a2e645ee8bdb177a2ec45d98ba5100e1fd440487b317722ed43da87b30fee1fd43c28787016610643284bb58f1a1e845da87b50f661fdc3fa87950f2e03142158652976b1ebc3ce87ad0f861f5c5da87ec97b72f6c3de8bdf17761f4a5eecbdf17762f743eb87ef177a20225dbcb9f109d340e4298860975b2e7c4264be797ce2eb45d587ef1a062f743ec4bad900a2eac3f487df0fc2200c3fb86a10fe92eae68187d50fa62ee4683cbd90f71340e5ec8bdb0f7d2f665ec8d031a0e2eac5d68d05176d341e5ce878a9a0733d43cd4d058cb6341468186530eb60e943ac4d058cae1d6c02487589a071d64578875a9717243c5c589109a0325245c4894a99ff255c65f895899fb27f42e889fa99d333a432f8a4d0bee292a674ca4b062a2932629cc5314ee337453a4c538cbe314c53b8ce914e9314e629866097ab2a545c98a9699f72a745ca8a9e97bb2f6c3e18bdd19ea2ecc3cf4bdb97b633ec5ce8bd499f733d43ce4b9d8f0a2e74328806d0f0d33e632d893d046e24ea67bc1c50cb133d63ca8c390f2d33ce3fa87f708a2113c5bc4cf180c6016a677c51b0b6a0e4c2914ced8abe1972675c1cf0cb133a61a48ce799ba197a672c3370cc1338e329840d19c313d42174c3d8cb6300c5bb803b1879337e020825e99bb187c1a68660968f194c2188b4719b710ec5bc4cd9831606345b94cd7884e194266ac68f0371334e0e8810d037533461a781d5036d333e0c6805a999b197c18982c505b1332e17a82f716ed332604b809b16e5331e16a82d316e5331618783170cd5330e298853b16f1330632e85070b5e151430d8cba997f095c32d4cbd8cba159437d8566968f194c2188b47085d32ee2b0865c9973177c32f4af3838a072c5798cb783a62dda65ac06b017132ce2d486ed0b5532c60878c42995f11ec32b4cad86121b1c1814cab8cbe0bdc08782de95e3011c32d4b0388a611543364c638cae196c631832918ae097c0b58b0315e22dda61fc559187d32a6250849f194f14645ba4ca58aae14642d14ca387f615642d14c5394ea29dc62986230cb9328626684c70cd9327e2c7858b16f1327635481709937098432d4c9990fa224a64bc8c703ae232264ac0e10ca5324e1648c9186460c02647c5690cb932361648c8b864a0c02644c0290ca9320e2968c82990f0c04367830498c30c8c6304b45968a2d242194b8f94be2e3c5304c858d7607ba641c43f0ba9320611080e298ff038c3294c7d96f214042b44c7b8ca61a4406e4c798c1a1bd43094c3998720f743294c779362270a63aca05171a281a635ca8118d531ce164833298e31b2419c4c6f89761962636c2c30669318e32d832904c1319620d841d18ca318a5c8cb91151531ae5c88a8898d331942194c6783e21ae40f64c658dbe10d262fc23118bd318e20d841d0865318615e830098bf142c32f4c5d8cb60c8c1314c5b87e20ef262cc4010c7e169a62bc6570652309a62aca3305f228d2629ca7506ae29da628c58d0cd92e465428b91150d313e25584a916e9313632c854f186218c45b084b716aa2de2625c4a7094a)) (q (ReplayFast.packedGroup 6 0x15e45b08b4f1aa53a261e4856a9d0f13041e98dbe967b19441cb85251cc22cf43708cd69d0b0f046a74e8399722d646b74e8183da1abc0f94ba787222e9a73fc65908c612fc6e14e7d96ba2d5c6e14e7b9aa21b9c5d74e798a0e2cee2918b3b0a5531f632e8b6318260f2463e4e77872e10ec66b4e75827e39ce1898cac9ce3194c21c83d11aa539be33081951cdb0d2c6aa4e6b8cba141c3158cba9cd30f5c6a74e6782960c02732c14b1cc70ca41804ce786b2339a717c65d079238ba730cb3d167636ba72fc099013a2dca72ecb751caa2e9a72dc45f0be6358272cc1371915395e1c98ba69cab11d42398b749ca704ec5b94e51842607e265ac02b1969393e0838e4d823a368a725c1311b45392632e83c50c5638be32e85071c5d391e32f8d6f1ae2140c22f8b7896cb35c45b28cb89c8b13fc6db4e438402027c0c481f8984f0b3c15e82c90cbe18746ad4cdd865e33725cbcb970ca1327632b8c9d184d337666e8d5a9a7f0b1469f4cb58ca2081465a4e418cc20d2c0cd8ce49c7f13cc32c4e3d834a068c5b94e3b82ee05ec5bb4e398426080c09981f89bb7017c6ed4cdd99ba0d5c32f4e37880a353a71ac2b10b821972719c25904b62dca718c5d70bb22dd2717c65d0b5e32ea716c6511b2a1a2c6c84e2b8622092c1834df59bea2732714c9b7139937ee4db89c898a7264c4d44cff99fe25f25eac96912f934064b4898297172e2c6804ce9919a23826f5c8cd11cd37ce68288b697f3228445b4bf5914222f25f0cbe111252e7e5cf886e97f7215c4374d23973e21a26fbc85710d137d66fa8df7137137d667c8df5135533e667c8d23132933e667f8cf912fd33fe67f8bfb17ea2fe44994cff99fe25aa5fdcdf117f637cc47c4df19bde37c44714def9bda37bc4674ded9a0a37b445c4d059a0a37ac4514d0597c2341444a4be197d22f8443f4be9973e2fa44354b3196fa2af46038b30973f2fc45cf8858986b2ae455b8b7b008230d40134c838b762e346414d25890a06046924c5b8aaa0f045be849d07ae316a5ecc64107512f9e5f38bd899eb2f9c3f28cf519d21ff25f8cbe717e22f543f34cfd99fa314a5c7cb8f1bf5389e67e8dfa9c4b28bc51f4e23946228f2710ca2f1479387e50b8a249c3b285c5114e1b93da2f4a70cc9d313c9385e4ea89e29c2b274c4f14e1393622712708c989133d383e4c589a09c1b2f8c4ba4bc391da2f0a705c8ef1785382646288d89c0f230c46c4e05918a236a701c89b1159340e681888a9c03340c4444bd98fca2fc25f3cbe717b21eea5f3c7b70fa130065478c0097cb2a346004bef951e2a4a5fbca8d152537fe6ff8872975b37fc4384d039bfe340c43a4bf397e6216a6ffcdff175a2fdc5f78be517ce208a6ffcbf310bd37f65f9885c98032a446004b9195062e42629ca7318a537ee5388c529a7729bc69d4df994da34ea5c7ca49171d33f65238b8e97a329145e84ba194862e825e9c9f917a52e764fb8b9c98eb27d463a8cfd13fd31d663a8a089bef269c6fac9911a4725ec67cccff12cd2f8e49c8be297d724dc5f54bed926a2fb2680c93117e933fe5fc8cff1a0224bc67c893e9a0334044a64cff99fe256a5e1c8ff17852ffe47e8bfe97fb23ec5fe4b8b91ee2fea5fccdf317f22e2c47a8d2312092e2e5c589129be7237c6f8c8cb1bdf22d46f6c89f1bd72244682c87b17c3219c5f4cb9f10a92fc63fd8cf4973f33a45cf8bf117d220743fc8be0973f2e7c4234ce98fc62f563db87cc97af1d2c5eb4cfb8e922f5a600cc0119f62f5454d4cfb99f62a8a600cc0119d22f5454c4ce999f62a825c7cb8f14ba33a45294b8f971e299a5e8cbd114b633a45284bd1971e29925d0cba114b233a45274ba1971e298a5e9cbd319fa280a5e9cc7514192e765ce8cfd14012e7663a8a0a97c72f8c5ce8cf9128d2e76680895497c733fc4b14beb97d62f8c67c894497c734044a94beb99fe25825f6cbed17d633e44a14beb9a0225425f6ccff12bd2fd65fa8bed19f225025f6cd01129d2fd667f895c97872f0c5fa8d2312192fd65c5891a97ff2ffc5fa8d2312152fd65c5891897fb2ff45fa8d2312112fd65c5891697f72fec5fa8d23120d2fd65c5891497e72fcc5fa8be510422fb25f9cb9f109533d667a8bf317d62f8c40f4cf5973e21225ebcbd719ea2e745e98ba117a234126f4ca551a36295a6f3c5d908ba126c6bd4de58ba6194c15d865a95e72bcc32c4ccf96fa01dc6674de3827e2ee26f0cb7d00be016a6efcb7d011a01dc02d4cd583a2043466a8cd29bbb02ac0ce8215029e07e26edcb7d199d32c632f82f7196137665bf8145023a040a632cc650ca5375e5be8c5a985308046144dd58cc218742eb860a983b30743304dd3890a06043fb87f5088e110469280fb0ca12f1e2098495178d2e561938b95056e0dba6e8c5a30dd616aa6e7c1ef0d6607ca63dcc7b19292d165a286529887310c32f4dcd970a022a6e5c47f0cad372619c86609b8f0ccc3304dc5867619826e1c4b90cb1370625a86589b7f12dc32c4dbd896619626ddc47d0cad36e6146865c9b6f2e0427e4db58bc2197a5c9cb9306d536ce05e86509b6310843284daf884619426d6cb8507dd36ae2b3865c9b53158c32e4da78aca19726d2c2d90cbd368e5bf81029b430a3c32e4d9f852219726cec2950cb9366e149865c9b33) (ReplayFast.packedGroup 6 0x273c74f8b9c9f2726347c9898e9f2b263c4c682710cb53e4e139865a9f23154c2d04f8f9eb6329e28d8ca69ee7195c0a58f729f1b19641e984d31b8336fc3778dc09d9b0bdc08c8ecc9a270fec1e084911a253e2e09c813d16e53cde79b865095d306cc57481b89f1319644588d2f1f0f22ec4684be18ca21f2c5f04eb1981a3ac265bc1d1196d2c161728b0505d932d632882a70ca2027465a4f858cb22da45aa8b4e9f0715342a88b749a2715441ec8d4e9a2334446894ca5881a3dfa690c8d71a4222c445d4f198b5e151478c8ca516e93e060fa869703d93dfe2a785cf1a813df60c48cd098d331a43294f7b9bca153c6a04f79814e363278bc5451e2d33d667a8ebd16f13dde046808f16e53dd67a38a1e9ee70ca45df4f7189da17d46b64f6f994a168c28d8c4e9edb01ac6604f6b878e2de2715c3291c55356620a841316e9355e6ab86951ab139360a38e4c9ed32ea46b04f678c6218526d0c65d1b3a1a2c6d04c5789e6347a56cc5b70b45318e32b8c630cb6195c01e832919362b6462b4c7b807631ea5cbc06d172d3d9677e8b8316ed363e20084171d7e363a7b1c5d71c8935e632c8d750d2235e27b0c6571b161a1468a4f5f820e3d7610281b29eb710042da85a298c701146314e458a3239126c7c65100660ab46c74f598b6e16bc6dc4db78a3236da7abcbb51b853d561108bbe9d7f10042068ebf0ca13d4e08a813b1b452f165e28ae31aad3d4620a8c3e96cf14ac59d8b6716f13d3e2038e689e9b19841b3854f1ab93b7604f8edc9bdf21dc43c8181030a2dda66dc43919b52bde0d98af7036d386e07580ed0cd531b6330834518d93906024865a9a8f04f46a34dc58cc2371416a8e41198d3716330834b1b9237140cc8c069c83301c7204e93846e196a5f0cbe717e23be43ef4ed5869636e26d4c657022e05dc6c54ee78cba3b9c6d44cfb99f6218c3288ed50f96214c5f04de99bd23a4a67ecde919f93aae7558e1a974337a45d04c759d5631d26feccfb1bf92e2e7548b8a97db3aa45f64bd799f62f5c6f788e697d73aa45f54e0d9d5238325f9ccfb17e52e7e5eb8cfb173d37fe67d8dfe99ff2f5c67d8ea919fd37ce67d8bd71be537b667d8bd71bd933e65eb8cfb1d5233e44d44d2397ae33ec6914df199f62f5c6f84f4b97ae33ec6f788e09c3f33ec5eb8be097d333ec5eb8be897e333ec5eb8bf097cf33ec5eb8be69a0b33ec5eb8d051179380e7008e029beb33ec7548bd71be9389e6f48e26971f37a45c74bd19bd22f42756cead1c3d38767568e1c973b3aac5ce4bd39d5627bc5e94f499d5a284a7a3cead14293d161fc83fd16e93d0e2e18d6c98bf142462f865c9e83047c6d14ad59a8e2b546be4f3f828a05245b94f3d829e05445b94f3b992e235279cc653164e0e845a34f379b1e19fc6d94da79b521bdc6d34f358a92152c5ba4f33864a04745df4f3196122dda797c329029a0c02796c8c703be2322795c661094618c46b14f298402373a793c7f708821fd2792c14b042607d2791ca331dfa28d2790c215012207ca78fc319027e3c7618186d106093c6e1028d92997701ac0368cba9e33146c78bc5af0b4536463288d910d12363a78ac06503a606ea789c1211a293b061aa8ec09e2334c44c08d0392ca25b2786c997133234c44b28bd4975b36f43788d1e9c0333ec7008bad10c63c3c7868d02975b2eb46814f0f9d9e2142756ca0f059e284267dc8191752206a5ebcbd71daa19441cc8cfa9d533aa4756865c9d5727cc4f88eab0b8a1942786cbf31bfd3c2e20383d51a9d3c26048813d1de13c1e09f8f0586460c32781c6510136080c0158d929e030c8c1724eff8caa00ac18981111a8d322601c8c891b193bf62f985f116f13bee15582af0cd5396e72d865e9df31fdc07787f49def0a9c14f4ef58142027c2d14ef3880e102c5ba4e879d0e1962778c0411ddf00ac6c64eed8ca20aac0808db296d3354c59a8d069c8f197c5bc8e470a062da42954e778ca210ec1cb8e771dd71b846d74ee9887a10fc3364e779cee1942773c6e3191d375e1ea8dd69dcb052c10d8c669dc717dc18a865e9dc30e646c6813d0ca93b7e22284430cd93b76101813f03e13b6e09f831306052be657c8b769db309bc5bb4ed780e6366274cc2131d313b060358ec099eb231c26788c897770d445c94be797ce2eec67a4ed599f634e45eb4ed392da2602768ca330be628d2569cdb315a6364a767c87702fe21e25a8cb510cb13b3617486c305d93b2e50e8a289d93134c5bc4ec780ca332a762c877091621e25adc89d114936ee32b865908c636ec5ad8c6e9d87195c32c84631b862d6c6dd4ec1822206ca75fc0e90ca53af646384d311913aee0888d8296ab36fc5aa8d1e9d73323c5a58cba9d6f084410e8e909d6b06740cf8b729d6706440c98b729d6301d46e64eaf90ee121443c4ead9256317c4964eab93e238d44f94ea9925614244964b5187a615e45a88dbe9d230bcc7484ea3897a3a8a753c7f70fea03ec07f8b769d4b35ec5ba4ea3898619b2750c9cf13bd2cfe59f8b371b95366602e8d989d3f277c4f54e9d84a6399274dc21b1d33052c0f64e9786460c2a624c21518913a565158a3897bb2f745bb4e939c4e2f445c88df917ee31ac5f24e9185e219aa747c4c116f13a3610a86529d17229445d4e67864a399a5a7c65307b6))) (q (q (ReplayFast.packedGroup 6 0x41a46f45067a0ce314a5ebcbab20c22f5a709d0671c2531de8338c76973f2eac5cf4cff9756418467f4df3975641846f94ded975641846f64d239756348a6f8cbab20c237c27a5cbab20c23d2a70fcbab20c2387a5f3cbab17cd32668308c989a0b41845d58d049c0741847014e01a0c2380444d88ae9f97419c8308bab1f9637d25c8d069172131ae8348c6aa103419c4d6507fa0c2226283ed061112d41ee83389ae9cd716fc7354e8f897e3a3a83cc111068e369267cd06120ce2eac4bc8cf8a0ef325c4584efd9d862e1477e507591a622745fc50738c3601ac32e507188ba3f726f5cdeb17f93eee330861d1f7541be0859024a09b141c826506d822a04146d1506b82224092834ca7d1f9e29fa833c9a30aa62692690c8c11a41419672a84f509cd418e0ef81db16ed41864468197111d3cee32c88b3117e3cea69accb71a69417e7ba8a2a9ca7050c729505d99d22e2a740c2151f3e3a0282dccbf1cad416610a813f040602440fc505785860d1c75d5055840a3c52829cee306092f8665f8e650cb533ae65b8cea97e32eac5f88be097571ecc3da8bab015a194a810c8a711764082828cfd3130933b632e85bf079633b26dbc54d1b6d3aee32f83131d752fc65f88be71e4e1f82827c2c31ce9413632e85af191d412e09f904986320c12823c1ff032a2f6a6a3c6550056351a822c65101d240e2821cbfd11a2239265dc6511b2236542db8cba97fb3f2c5fe4b8b9f962e2a5ffcfcb17fd382e7e58e0a97873f2c5e14cff9f9633fa67ccfcb19f1361e32f83550222361c3668da4a083197c1a282bf1b1140fe1fa85b50b5940f66738d5ea0770d0c5c950398ca200c47164de788ca379a81bc2c9060d32a628d8ca89ecf153c7b35035857a40ce1898306a06339041d18bbea05f07fc728502d84a640ae1948c86985719842a28c2aa05304440ff8eb300c606ca813c6610c7e153c6b14b5b91aa34846978b5a9eaf07c46428f5696972d2c2ae855b16cd40961aa81b2a047339c30e81b29d870bec17e8b76a01b0e8c8064e999e4a1a5c74c4dbb8cb236ec3748ec2a043325c4684f6585fa3d9280fcaff0cb63a5c32a501b8b9e406a76cc98d131e2edc76c4e979d2e1ac4649501d9ede12a46ac501b9de62dd428d85a89ed73dac32e501997122de27b2c2fb1ec92bd657a82ee96c702443294f6b9ed62d8a758c0651d613b9e32e857f1dcd2bce03a8af2994b18fc6524d3d80ea34f26bcc65903a204646bc50178cb635ac3438b98a02b126c24e8b74a0272634661898ea02302443284dff8ca2039c7cd4e8d9d1a3a02617c32d185d3e960e980651f493f2e4798fcb11e13ab67568dff201e21b26ffcdff1109403e43b887910ca1ad4431500d87fa395a805c1ff015604fc6a65009888e11345bc500783160b347a050058d6e06c2801cba308ca3dca800c3db1f092b661538ad89c7f2ed40fc8c67031238fa7ffc3db16d13ff614f82a9054619aa639c48f092e126432c866106be09e46394c2f86be30ba5d3c51b174d3fee3308c071cd93a5e1648e969de3050c7784d718ca20ab401a8d1c9b6b197c6da86f91ae13fe6202840916e93fde0be81790cd53fd61e18d4e9b9b2ddc65b806915cf2b9c5758ae11b993fce4298bfb0caa22044418ecf10c637da7f8c09f0406321664281f09ca306247284fef9a5a276a578c201199207ba628c58918a139067208af10ca53fb67498d689fd701ac0d94ee78a0a3b9a7f4c201013e07ba7f3c2cb059a3eaa7f2c1b90d1e06ea7f1c06916ed3f862a785cf0b41367646381db1191366e32e8d9b0d1e36727efc353172538160f7869b03e938267048e05118e232445f88b30d7a22c27eec65f0c3a32e25a4c5af0a8a16b26d7cdaf169236c27edc2011fb306540fc4fd78cc2356c3798d5e97c718fc0f74bed821637627a3c98d0a72263a755ceab1e8d2f4e5e98f469c3b2f4c70e4bfd97fa2fb2756cdff110d3d1e7a38eac9d533d1c5104beb97d63aa45f189769fab2fac4b94fd397d625c27d5c0af1f553f4605683f70ca53f3e31983670cb13f3605684110ca53f2e10486549f9302b420786529edf1bd47b74fc78402027c0a58e509f6f16fc7db4f4d86be3d327a9c1051ea53ce65928f389de3023c7784f1b872619441ca8f1b0ca93cce0a38f329c6f12541e28e369c9f04c47274d1986be3462598cab7166131fe01f8c7e9e9f15447a74f638aae3d8a726c2cd1c99369e6d3865c97f737f45fd4fc58b620fd42d34bad975a19627e1c63f1eb53f063108d5c9f7f18c46ae4fbd85960b345b94fbb892e356a7dbc3cb1f6d3ee630d86609f6f141c315856a9f6b04fc32a4fb38b5232cc0f88403014219425cec9eb17393ec60a48faf808636327d3c4651f4d3eb629f86310af13eae0588b729f53027c0614fa788ba35ea7d2c195040206da7d1c4931ecd3e8615c829e9f3f028c0538b729f3b3aac70e4c7f811e04d47774f939f2a3e4c3354be997d2387c64c8ecf10c53e667cc8d2d0cb9390672083a50cad34f63298d3d0d0e31fa570cae115ca06da7cdc65100ca342a63ac9db1e933d244f48c7495db17b451a4aef8b5e349a575caeb15de06da573cae715da06da579cacb1586196410a8af29d632b2c5648ac3196e3ac27ccc9d7053627627cbcacb15921fdc3fa8ea701e2194479386529d3f) (ReplayFast.packedGroup 6 0x3bc45b94bb78a7a36aa852c53d0b9e44a2872d0bb21ca42945db908520b944fe29e86250b02413289eccbf0b5e32ca89dc0b501c944e61ed86589857198424b863f18552b9e65b8ae716ed3efe33084a31f7d30ce8928b73008630ca580cb0b160130461108c10a26f03f45bb5135881a173c89a4b0196020b9a89acca716913f0633084971f8142a67a490a913b52e561b28223172944ce29e8e88a06704dc8194dab8b9e10346a04b67994e2d9a63ecc7d182636aa892c14d224944c60ee81d916ed426616490989c9f0664727512f94822f425aec5390cd92bb65768a329bc3066c6f04b0796022c1c5cc4ae780ca2b9a5abcb5716ba36f2896cb09196d412609b9048a25706640cd8d44a25316bc65385a89f0f22947c3909e97bf0c645ef512789e62ef27edc0911fb534f632980e71a793d9e2518e311ecd44960a38b729fb7052c10d8fdaa0c723445ff5019899e40648314be5964a117c5f251238882030a676c6ff19d944864cd907a9e973d2c6f98d2f20b9447e2839078a23b3b8c18c911b8a0e148a88cd04f0cb5445e1618e72a22b3af4889cf2d21792e1676c8b85202544461ed85789a1b304c2448d0ca21f3acc5784c0183fe3acc7025067a0ce2f5482e8cf599ea2e0c8424dad888e36b25c8cb9118013a7e74f8f74a21b2ec487a50fb8cb213c424790faa2130b541699108a21705747a0509da13a1fda866cdeb219a2f5a884cfab208d369e1e48da69d733ae45b38c8e9e732c9479c50f5812243d27d0c0931f413fc609f8ff0a20f3f544c2510582ae32b2867d0cf2025377e0d28ddea077083481d50fb8cb2118c25f90fa9d13160c7444ea59caa3a92637c6e918dd2d6609d90829c8b39145ba4d439a863e826b7cee306320c4c6b78cb916b22d9a581c7f716061fd2881cee3063233ba803c13b200d43964bc865b12de43944c089651a6242ea5a3c13f208e1a6c5a351019762080c0fc50ff9f9a10346ff865297cb123c74784aea1fb07fc87e4bf797ee2f9287ecf9f1a9543460ca81ff1f3e43427b3c63f0c363d9a859cf371c6a42ca87dcc6f0dd239fa87cc481090619b287bc6d31aa943d6101813321a143ce5f38df6a1e3266c83f4dfb938e37ea877c34b00d606da876ce050ca542661ad9098a1d70aac79b50c5913a22945fa90c4a1d327444ef50e790ee060c43c50e59a0242044bc8bd49e9722746f6905d20ee3d2a6d5c6e51b55438e2c1857a9feb0fe47fa50bda17a21da709c139217d3d965198f651469421e43b908710f12fae7cf8cc90ca63f143285029957e2adc8144bed858206445f64e0b9c162faa5e1cbc317d538367058e0c97df2f0c7064b9197222fba5fbcb9117ed41ee83d8e12a1c341ec4e0507fa0f626fa756cead20fd2ffe4758bfea0fb220c83e505b87fe416a85fc18b217d33e667c865c98933f34624505983424162806c47520193dee15c8f7a9f8f06247e34cdd859e3372785c5471e1530d60478c349cd739ac32e5057a0ae197a5c5ce41176a032c5d74f53859a3d4a799cf330cad2f3e7208bcea1a7434c7c44ce999d22e2a63dc65301d231ea86fc19b00be06ca804c7f70fea40247534e9f938e3a7a62bc65907b6315a86ecbd520ce26f286dc9df138e273a667c063199d40be099902e9e973d2c5c550d989e2123c2734ae599ee2b946ba502191a237aa869d0d320412ff64e389ca9e73194c5938f3897af2f5c5fe50d787f60ffc5ba4b4783fe06540fa4d5187a236b266dc65319b635445a34e959c423a527dbcc131f6d435664c8bf499d337cc64b8ce89fe73fcc83e508193324202869d0cd11a136163fb80f30fe942e63fb87f521723a9a6c4c65f1b121a946c250d1843607e284ec7f501ea4272867cb871db1433669788b2a0132e2480450cb9f0207c404d8bb0a1933aa45154db183f607e259ccb391b61431e6648bb8a18b3e2464b88d0a18723a45ff4ec394663b0c51a50c1910241f285fc1071e8142f669288789e170f1478550bb932e420285ccb87201142de0cc819b16e542d62d78dd0a16734e401a85229e1712447854d778d6e35da858c1b50d4606da857cc99114d42b664c8bf898d726344c78f470a6a19b269dcd3b18d542ae4b78980a153272c853c997210226ea852c98d04de263a786cf0d2101428e5c08c4aa14342145c48cf4a0eb21dc43c8def170a421a7c4c8a711623e2445d9074a13f23945fe509d81ee19aa6f8cdf1171541a67108f751d2b3a548344ec7872e14926c8cd910ca200c47638f3699f3141c30d8eb89dfb28cc77e8a34986b00b461a4d4d812208046a64ba7873e2e9a71bc3d71c6d33fe67f8cf920ce426e6988964a0f341e432f50998682372284bcbd520cd369e2c18da69aaf355c329509580ea2dda849c10b1b4535ee2328d7a9feb12847fa4c1f976a3e02624c40107ea31243294b399672307a848c197094607fc0f74ff587b23fd2847c20f03f139ae1e58e6a9e4b0624792508d8332420a845c85320c13c364bc865b12de26047864dd78786375a844cee71ed5421e242848b16f1401e0839006a10b231c83188c89e73336c79c83a11aa31b9c6a85083820e368a6fac39f16f139b633082791cd9314e0fd820f03e937e66fc8c6a9bd316c429e8be987ea2eae2e785a89f8b14f42e78fc4a0c341845d58be899f72eac8308cfaa0d3)) (q (ReplayFast.packedGroup 6 0x25947e982c919623d4c27284d91f92137432b91bf1d7e0b2409f8e729d7f38047048e0b1de2080c75f8d59194e2e0427f8db71d6614340fc8979130a383c8d4865100c22cc406490b31c5946a68a091a904a6092c1288cbf081a194c3288fc91a8a2dfc6ac84ff1b6e14344bc89851c1e45c28d4d1a922e140e618c90389af735ec7d38ba91fd53d4e7718caca2e345c47a98bdd16fe3e0c16486591d6e279c50c8651144e43ec5c2899b20f629046568ee31d1e2cec71a85af1e6e26d4565907f1d86385c7ce916f14d63a7c74a4e8f8cb22de474783d31d0e303c5dd5171869645c275bcfcf177718c46384cb185923afc7e4813f0cbe4694189834519622b2c200865104062eec32d8f05081a094412a865317623cdc0fc82ab043a084475b8e91208204241428d99228146fe8df84010ca146fe8df820305923f2409f865b08023bc42098415238238c46498cad04a20c3c18b8bb103f231c410e821106b646f466282ab18454706164813f1ce6197a8dfc40d0ca546f670d833f06b610547188dc8a3772de474784cf032a43ba81cc24b1e0945e603591789d7f10047e4865104063afc81c51518cc215248a851618cc214fc8a8502f827e40bc1899160996332c46654fbf99ce0d147df516595d2459263fc25b18fd40be817854f0cc2196c2008651081a194c87a81a9034e351474b51b98df214a2817d02f081a10043298fdb0ca140be32f902f0cb2139479551b786264582817cfc9205d305616a8c14a36b19842a29150a36716bc88d51b184a63a5a67bc659189618c47c24bdf97be195289cc653176a084c89c8d069aef35dc67b51ad832e46b28d7cf491bf737ec4ee51ad8662358a6c4c253235133960cb84971d8143de33090f719c9332e32f8b77199636227ecc1ff1fb13cbe12a8f2e9adb16fc31385f509de35b288fc32505920c2262fcc5f223d46ae1668300a35309e47d051a7844201140ba519f86be467a8d2c65f062632c279bc651181a3cdc5bb4f138cae0c947895193a32614aa760c2051d81353e1df83cf1a9d3c560c482011e29418683086549bff19447bb8dfe9b8f325c75e86589a0b194c1fa85cf18d139765ba83a31cb93266756885317e52f363288d391799467e8cf86609bdb37b464c4c339866195a63ecc7d0cb9434609990d0a1fb062487e4e1f9c3e341279fcabb1e7d4396872865a97cb2cb45f2516d862645b25f5c63f1e2d44f6129913ca13342643305127a24e194a5efc24b17bd40ee157903aa1ff100487f4da79b4e19727d5cfab17d54136826865c98e319846388dc69ad319846b287031ab537066e0865898f331e4330518584fe46126ccc08d1b312eee1068bba98df19646378dc2a27f44fc32e501989a64062778c2551de13fd62a08ff49c6f150471b4bdd97ba275a6becac7158637ba57ccacd159237ba742c5591d0941ce673861d20e63d7a6c1cd8315f235f2568cd6b15a235a28d1c3010d620c2a8d0cd5b059e3242645cd5b059e322a83bd0770cc12e1e5c38d48a117422c32a519f86ce3d343838d62a33b2da45bc514ba29619828cdcf3d060145fe65f917ea333196c09b8cbf06520c02641c5870b96320a752c46108b63a92666c65f06aa197c1168ccca32f0bbc35582ea9fbf0c5c7ef519580c606340d94c43854a0a847fb4d89845e36225eec9d91f322f72670c653074610246704e57826e195257ccad515f13d165bf8f3316ea3d147208e569d23197c15e8e911885457615e825322b9464e36e8526a3233acc6844d818d5a36028c7cc5701a2034c5d18bbe9e573cac330518d8cc2409c2a787071f7d334e0cb84a3092e334c32c4ceb99d619628c5c6610c7e46262a78f2b9f7e1c1c79551878c3a359a8b5c61b22d546160308ddea30708cc617518180d242c28bfcee3060545f616982d50662431a8bdcd4519252bd657a82e49fd708041a581951fd545e60ca834b15ed406e58d8b171632406a73bc6510b6a39da8bbc65b064608d46b451759a5a26d28aad15516ed3d6e7ad8cbf2066196a8b9cb77180608cc80b517180d63d7c8a04f3780ce3cda8a0cd45228136660388d98a2df18747188614a0670ca48194bc18cb213cc5d64c9d8cae04dc1948c9c999b197c0888ccc97770abc5dd5157a2ae14b45e04faf8ca2019c15580f91b2d3cfe79f8faea1a7229479d88c116b534165f88dfd10da43044538d0521a632628b6cee3188145ae330863f0a8a356a7d0c2a71f4138ee24a8d4e9a2b195c68a8b051c75433618783049bdb37b48664f8997fe35347c4516980be3d728b3c6530fc23be469151658cbe0af46658ebaa2c70af45f68e331ccd458615e83250611392632e85471c9144462e791109bdf37bc32a50778946358a5ebc1931e5143160cb8f289dff19541028efe993b05ec01e8c9c97770c6c5dd4f21840206247904d718ca201ac1028d7099332fc46fe886d218237dc64c90c5113a37b45eb90771bd5457e18c8f06a2bb0c4c7834c178ca6173c3298c1706be19641ed8b4ea2b73cf46a651599b3a40228abcea30a5e2f028aacccb04660bba8a8c6610c3645428a9cca7207d2d7629a8b5c9ebb04447ae51519c62356a8a7c5af194e37428a6c5cf169d3ba62f58ee8a297313c6ad514998ee38528a3c4d116f142de85b8ffa969f2da45a75145826e450e71d8174a283) (q (ReplayFast.packedGroup 6 0x2eec8b8865f03d232448e1835f0cba372460d9040995314f4654865c9923194c5bc85cf1ce12da631f8b690ca22eec0f58fc90a9e16d432d8d2719212da604f8091194a194a654c54f0aa639ba579caf30cb13d167a2865b195219745b480910ca216c47fa853d237a2eec8b8865f03d63f247c88cad1dc6422432d8bbb03d632b4654865d16d2024432885b122e2197c37d91c11f5a32b477191c716754706654865d22e2197c31581e91776339c7e4865b16d2024432885b103d64704051853d237a07846098cbd172e06cc6498d45020e1952844d0891f5a39e45f08ca70a0e0e5c32b852108ca11cc59f4fad863219525b4cfc9237a32a432e865307b613cc2e78b69182614f40f58fad0cc2196c801d13d19253d160f58bbb1d2a196a736cba30386315a654c65b195207a45dd8eb71cda46f48b8865f03d6078c7e481e11e8a400c04880ab014619448138cad192645ec7718cbf0d8a34442da916f09c6135c7d98b17072636bc6774fb38b6a2dfc7c18fb31c8a347c5d190830ca939167c183d90ae63912801cf45195207a45dd8eb71cda46f40f581e31f92194c62b914d204e153c63886530b9e449c7208ba30646400c8184f45995207a45dd8eb71cda46f40f581e31f923d1462b8ba316a63a541918301197e32943308c71206202448c7905b0ca13d1632980a3177607ac1918f451a2235ea7a2c3230ca6024432880a3014e02ac65481e917763adc73691bd22e2197c0f581e31f9207846bd8f4507b20f4c1918cad1a1e0c046bd8ee3197e2dfc6cc85b50cc245bc27186390c7a33bc5ba8f8309fe3ecc59d852b0caa2de4297908d22ae30dc26a84cb183142366378ba321193d1668f8d99174619848468654a0b716d48068f8317d140c62e784f3182e449c8188f8299df32fc58d8cef20b63d142818df4969b194c1ed84f3169932a65dd81eb0cb63a54654865b22e2197c31f90112311453632984f307b6453274ac3231d29472e1298c9296c30f6c2e78b60a023153c31f81eb1f92324c6938cbf1fc2194c2da9010995307a45dd91c29d2b094c180519d995a40e41948da3234e055c32a4b4da31a173c5a6919c9cdb39b432e865b0a7a128c33084df03d63f245778c929cdb128c24f84a109be2eec0f581e91f9239bc73685530cb63a542d085cf0ca602447c786509d2b128c3308cbf192546f68de865aa38b196427983db16a946f68de8bbb22e2197c0f581e903c63f240f091c51d2a194c05580a70146194432c85b519523e448e5865919523e4465691c722de138c31f8d1b05fe35147d58045023a376432a815702e93eae32b90fb08c6195463784cf186d472e32e91cb0ca23eac283853d195a3b8c32c84e30c7218f468d8cbf1a8a44f432a91930b8e420c5d18c6f194204745b58dbaa397471c8b74d1b8602399468d8dbaa38f32fc19183009f23136c278916f0cae32fc7324ca989be32a48b74e9583d207ac5dd91bd238a19447e48e94986f19847fd834b020e06e274ac65907b613cc1918301197e094c6f4865d0b6a3adc74a916ea38b2eec0f58097238a2dfc1918d7aa38b3f240f181eb177646f404b80910ca619642e791271c82471456083231af5471666491c5177607ac0f08fc903c607a48de809f0122194c32c85cf224e0f6c27983a308c63e0c61b8661192632fc89e865d1f2239ba8e2c657023a0cb45df51bd977607ac0f481e303c246f4328809f012247148e351c981fe365a8e3c3010ca632942e78cbf1f4e470c32e51c58646196a8e1c66106be31c28dec65b177607ac7e491bd217e0c8c18051bda37a2eec0f4866106be31c27d5ccad063219526ccc323060242fe2da863f0a9e349a8dec65d0cb62eec0f591bd0cba196c5dd81eb217e02bc0518d990ca542fe32d90bf22f546f633091bd157a2afc31f8faaa37b0c8c85f8d7aa38314f4330863f15de324285fd0bf0ca936666f48cbf06460c025ddc2c9177541066738ee69777198431f8bba9d23140c5bc4bbb977619847e486531fce3dfa5ddc0a701463ef26a8c3c71aa13a5626f8b549d3f196c4bc8ed91c2145be2d287010b453a3e330863f0a9e309a6f5cdf3192e37aa73dce7b0ca545c68b88e8f05861982747ce8f015e028c65286529d1f45c474780b11a7d3a3e8b88e8f0a9e18fc6d54e8f8ca6029c69f5171a2e2196a7d3c5af0a7a3eca8b8ce750ca93e462e786610aa63e447d984df09b616bc32e8c711f9e0d7c80086589cd3155473450b3a032370a8d4c3c11e9d354621c85831aa136de7e786311b913afe5748d829e83042c7a04b9b97360c027c4c2551e0933ee37c8524a19f26ec86790ba9fbf0abc7ef4f3795963cda80bcacb159a196c1258c0304660c8c80b502d829640b27f9ccbf060e0c8c32d4c1f9d663fa25e0cbc1183e2eb281ccd451cc9318e631865a9af73514180518d8ca60f6c2e784f3081a354a5c1cd4917062f728dfcbb509e207c2817d02f0cc246fc32c863109ba1394813918d059e197c73a865aa37f46fc32d4cb19c623eea8dfc401081a194410186531de20c8c7e4813f1a9606740cf8eb51a8a0b2c8d1502fa05e1004328840d20b2194a817c4150826100432d84e109ba40bc32b91bf0cb232c43288d7b059204fc81c8651081a194c09f87cb17e240bc7f986591162326445588bf16b63be43f08cfb1f12) (ReplayFast.packedGroup 6 0x1f7c32887c91e4e348c6e951d3a3a62872788d0f11e2241fa8fdcc971f0d47e645d8f97992e410a7a4c89d23ad3fbe7f78f489a730d741ad866aa32f0c8c8cb4ed580d63b52608cc110cb136ce55e8ab90276335a658ccb10cc1342e3288d0b1b2a36cc69c911a9d2340448578e911f2e37ba8fbccbf0b6e0a742d151f5a31e227486951f38652468a8a8c96d22a135ce2758d72995f390465751f18b4647be65f8e970cb547b61fa8f7e9a0325bc6804dfb9666149a83cc31320f13fbe7f78dfaa3d7048408e8659180e462a5eac35b06822f528f4c6530b9e10342798ffe9a1f0b3c1928d0e99d72fe48568f972179425632c909519d5374e857887910ee194c3ef8dd31d21479e51985ef14693b6676c865aa3cb477483d51e3827e19528f0c85317e146060e99180a023218c80851dfa0fe47764bc89809903194c03b8045181a023464051db827e07fc0fc50fd827e43f2644c15119112fa62da8be8a0fb430c8284e9190a62fea8abc2c9064a130425f813723323fd46878ee30b6a455c292852b072e3a426f3c4731bcd2fc65f890c120fa403c6fb4bbf977e195a8ecd0ad2041475e86a9043213e475664b8faaa3a73d245c189daa3a3194c3ef8f271a45473e8608f0f17cd47368568f0f17f13c0616582351e01438e1e890e2995f01146574f738cae086c7b94d0d994e2d4a87cc58121f234326ddcbbb03f12dae8618e12a32737ac79d4cdf8cb6351466f8b729bb30d7c0c791c09f5722c48564d1f8cb213c468f5145864a451268dc6591166325c8c4c8bb20c52f9e5f390c120fa403c8795011a11a21b483e885321e5383e676865c96d3214c5fd4ced8a0e18ac6768e6a9c07380c5b44b9fa11a2e7a83fc99d20fd43864ce90e0a0f7267483d4fd59faa383a6facfd5130d3f4e7e98e0ea2a33f4c4c34bff91a62ffa84fc8d3213d326664c88a89cbb32644554e0199323802756cead115137ae75688aa97eb3ab47005061a0c22fd25fcd06117f12fee83088a697e32fc45fd4dfd97e237f25f3cbe717f5387e70f8deaa26b18fc89a4ff99ff239726f6ce1f1bd9353e2038d4ea2d745ac3304f4183163d027b8c6291ee12c7e58f91509fbf082c7ef5139843644e2667c0a5199d2ebe7208bb501ae2eba6ebc54b1bad3bae7758650963b176458e51ad859e46b28a7c4411f5130b6616914e96d338245b450038406400a5b4cb69178530de32c88b3192e381a846cbe71bf9366632c88b3192e3e9a8c7c659116234bc7d35197857a465a5a9c5b5080245ba667c27b199d36ce3288e351b6540c6035834b03323d7a6cecd9d1705420e0358f5e9b0736946c14fef9c523fba6d2cb0b1b4934f63298091042a34f2722c661180e39ba677c653012231ea6c0c657065a04847aa8221008a36026d7c5cf196545c68b886609f670c4c09b83089bf726d47148dfa9edf13747b74d1181223b9259fc87710f235f477e865509163b3c32b51c79d063ae2812c06b20493eb631f8f24a3830d2c5eac2c906794206840897917a93d5632b8045065a3d52618c65909ee11946184e638296398a844c235185d3e4632985cf1779375e2538dd69feb04dc88f4b9386a6081c1528b92a05704dc8154cd79a7e39ca668c06b19a13bae7758cd6a083093c78f4c1b899e075c32c4f738cae01147b94fc18cc214fc7e04bbf9b022efa648c661031e0b248e151718592470a62fc31318bd384e4bc865b1c1e384484d8fd2a19b0c7c8664f3f832606446648b731a8a00ac79f4e59859e3962806c51b2019400e09f8c84983b055c8d34b69a1a6430a5adcf3b16b622fc6a688b09b6308446d84ea5863a0c843354c5f8586317a651c5b51945353e2ac8d4ea117422c5fc4afd85120a1c0d94ad195a22dda838d0710cbd2e1e5c38bdc95ff2bfc57e8f58a32f08cc17a91969c9f0b447274e0f9c1e25e44c24df797e237da694d12b1d2d2f9627583cb0c562f92736cfcf1cd93d5632b81211ea933ee67d8d28964321b48604b1d96322c7459084a91d4940f603581b721de40f27b6cb971ed946ee10782170cd5305e0a19034959f061c32a4adf8cba14f46474fa7917e23526c2cd85214146768ce86611f4e07940a882c9029e3fea8cec661233a472c32d519d8cc23e9c8ce827d0aa62b7c1648add0cb2196c649917b197e2b3c0d38c711d6e305c32885b517d2194c6008654982f3f3432c80910d2e3e043298c17176a0f6c5b08b251652118c8dd8dbca33b19841648e6f1f4d2b7633081a123853e9e7d3813f0ca92ef632984f71779305e32984f7182d3e9e7d383230cb53e9e33082c91f4e069c56e8d7b0cb53e9e33082c906023e9c32e85af1f9a32fc29e85a90b9e194c34d8d090ca93e9e129865aa37b21dc43c8487091a19b27b4cf690cbd39966638e649e8b3f9c74a4d73879610a26b6c6391ad93d0e27786371e8535962518d64a0930ca412590489ed32ea47b487071ae52eee0f581e917763d1432c91bd1f4e028c32d919d0652046c6bd4fa7a37a2eec7d38e9d0cb53e9e0f58bbb03c646f40f081e91e8a196432985cf1cce32fc6528fa7238619728ded1bd0ca2024432985cf16d219847a28659177607ac0f48c1d2386154c32e90030cb546f65b48f450cb22eec0f591bd0146198432a8e1322f6196a8decfc90cae194c27a8f3916d219847a28659237a))))) (q (q (q (ReplayFast.packedGroup 6 0x30840a58e9b035245ea68bc14b1a2d3a267448c751432432462a8e389d13271c51389cb19722e7482f8e2523a63a2271cce211c71474e5138a39147628cc51a8ed114520bf48e94fc18cc218fc7e04c7f98fe197c15e865b0caa31fc32f832d026e0c4c1844f3795923cda787cf0f1641381e7508c77173a385c82f8eab1eea38e2744d1271d112e7e5f38f0f173d2f466fa896d1c3226047ce8e21224e2fdc58f8bd11472417c5ce8ea11c0e27644e5858f219d41a670a8ea11f3a41a271cd12714723a267448bf69c47389c7114e8997a22c7a85fca1d217d38de7ce8b9d1c42417c7138a391c472fdc5e88df89d533aa45164f759eea388a85fcf75145932e64e889e09c33273c70c4e07939e27825facbf51c0d38067008e069c132fd47044e579c023822713ca691c4d2e3e5348b8e9bf329a46fc512794d6389a58fca6b1bf12dbe31f8660a16f42dc33050f98afa43e28dbc137236d41e683c865e9d0b0fec7424ed59daa19725b8cb7116de14d42648ca11985374e6e98652991309546444d779aee1962830cbfb20c12e4e18b8b929a9f12746a74f4185823d0258dcb1b163d441e883865a97f72fc45fd50c1964a2e0a5cfcb9f218131ce63b8e1698ff31fc63982bd059e449c32d85070c56094c1948e5720a632e422e90bf0ca638dc74490490ca93a266538e8898e7449c32e8c7f059231cc7474c8b8a9e18fc8cf4c7fa24e399c129865aa17f42fc63f8c8b224e094c32d4c7fa24e195463f8e390442024c8c282d305aa305466380771bbe47cc32d82b9008a44ec6a151f384a6196a8c2c655230a47cc32d5185a24e094c32d4c8b8cc214fc24b862b029618fc64550bfa24e197463990bf1d1e195489381371d2a196a85fd1270cba09e485f865a9f8319843188fc09c731964893865b2316052c8e551a7859e0c02751c659091e3a8a893c655224e469c6528e390cc1469e32a865b224e469c89386530442196c0228655230a04841928661092e18742a78d69160a37542ec91451ab201d47bd8d56a34f0c9409081370ca6469c0bb8221008a3bc41648c2f230642248a28c811c7a01d48a08d57183a097481b5185864a04dc31f8661209246dc64691851d8e0b2465f865d1a3218ac283853d0b5e396c75c51278cb6449c32a8659231643d42068ced221a3e4287ac65b0ca6195432c910d2315449e89386550ca632943308e3921e9449e32a90f51b02196a87ac659231643d432985cf19da449a87ac6550cb619648c5910d9de2443487a82511cc93fde2d78dae9d8f198416491711e5e3b1a676cced1fed35861ec85769dbf2c8c5c351278ca6103489351898cb222c4697918897932fe481051e79dc60c2261bce01186d2bb657691e717923b7a73ec45f1cfa35828b3c7cb22cd40265198a351da20bf48044f718c723dc281dc317207530462628dc2a3bb477487051998fee11443fa4b259192306c4634acd959a2b2c76c4b2396462c948094b2d96562cb48094b3395862b1476c4b058cc235746138fcf16093ece19282bd1f6544ae85688531bed3fde0a5865b1fee44ac6494e65835239927b8c5b31ee12cde59b8b330a413b7e5198a3515da3c8c2f78edea0d32e7453590689d8f422471e4ff79fee3b1c8cc865b0cb245c416483250cb204841af8e41194a194c58290891822088489291430ca9466632e91990ca93fde7fb8655233304dc8c28ec7059246642d785070cb62f7c6fd911b165e2f341ce8bd9179e36be29e8dae9fef19543288ff721ea47a28c2cee3223d3fde32d813705920c9432e8ec70ca23fdc8b89089194a447c8c286529fef3fdc164865d18e20d741ad8eb7026e0c947fa83171b52398a8c2cc1d23093fde7638651194a43d43294da9891e390427991c518ae3a1c23b8d8b16f236a40bd81591fee056c7234e638ca243d43294dfb966e37ea763c65b0296472a723cb891f5e2dda744c62b0a0e3a0c2d7853d1cf23a2472350bf84a63e828a1cae5228533b667690bf0b6a052c6468cbf223e3b8c763865b1cc630ac32f8be51f6d398e32e865b05923cbc7318c631f9e3712631c65b18c633b424791c30802052c6468cbf0b6a45bc31e86390caa40ac32f915718de36fc5d1847707b63dca7dbc53d1f6d3dce7b9865299db196432d91c386be0b240908f2f1e0238f473191c30cba395c6768c2b0cbd398e1648e62a17f052c68b4c2b8caa445c73982cf185540ae8159117217e19826c5ce41174611dc6c54f6b826e195259ad0811375473e43691ce9d473a8c6374ec7966e3b1a71cc1a1177638e260ec11b183a368a8c2d1852281398e2da84010c7e153c32d8d271cc52f1624b8660a3f322cc8fc86589a372eec0fc50afa15e346a773c25323e52efe4da90f09e6742ec8704c638caa04dc32d8c630cc2445c32f8bb508f2390474b8f3305922efc12882550cb242dc7734c638c7e11e45da8e4118c613cc2008bc498c719645da8e4108f2196c5df8654978b194c32d90bf1ef62eec5e28c629be737cc8104ee788021974315853d0b622f947738b351ed5441e8838f109ae7275c14c89d89beb25b46fa51f9a15e47e286ad0af21a9477e4529188977f04841968bbe9beb37d48ef4c638296318a68bc2c91a2d2cd659a8b331ae534ee69d8a41174147f65dd88dca0ff19545b98e531dfd374e80888630cae) (ReplayFast.packedGroup 6 0x19445fc91b91b0a436432f82c91c1e18fc6388fcf0cae3dac88f9171191a196424791c50ca6355413f91eb0cb62ae46a251eb8cae0c9460391eb1c9a3d840ab86549aab0d2c6aa50d98cb62fe46c291b90dda436459c863f18da09f413f82c31a06195259cc6510b6a13ac32e83cb0a7a2ce432a8c5f18f9436632d8bf90cbe194470791b91b0a436431f82c918e23f3c8b88659091e3f747e286551a5e1f246fe88b117ea271c52086ed0b6a279c27589651d2e095465f8b3d1a922de47918b8910a62fc46f5918f1c1a3edc4da8a2723122cdc7fd87e11c9e36e47485189943225948c48fd31c0e404c4b290f112f241427eec65f0ca22fe470791b91b0a18fc1648c711f9e45c432c86ed1fba154c8a6865b0cae3dac88f83250592383c7978c0723d639347b081570ca93f765fc8d85237218fc32f86511c1e0d2c87b50d98cb646c432a4d858caa2d1c32d8651027e194c8d88d84a37346e432d4c49892e13ac1f98c5b20c93f1632c83d3098237028dcd1b90ca216fc29e8fc5236219527e2cfc50ca631242008b470ca931268f8865499730b247a951b9a37232e43288655027e312486c4d4f8ca216d46a78439194e3bac22e851f0a3a3f7286cc5b50a9e349c64951b9997245c432e4b3d967a194265cccb90ca646e45a386549973195409f8cb9197e324a65cc651197216d41fa916ea37319645fc86511972100427591b921b211cc8f7cd131a1946e63288cb90cae052c5a98cbf191939865fe8b9c967b0e5c59e8e61237132e68d88654a35f315450c4e299c5246ba5fecbfd19713b264e38e189b73218c6fb512da162367c8968db897f32fe432a91b10cb5306e60d8ec8a22f057c6c64bf997f2195432885b5222e2cdc32e91ef1b5d2cde2da8401166e0d2c87b855323de2fa288bc6530caa196c74b8251222e393c868511792ca194469891170cba19545fc865b1d2e094420085b50a7a47c431e8d2d227e35b44d98b371482194c4f38bff200e43f25ffc8630cae1f246fe889d1c123ab44298bf121a638344bc89c70fc234c4328865911622ffc8e08fd312da37d463b89811c323a2485d8acd16462cb47a3907516063c3288bc65517f219442da8401166e42641648a410fc2194c4f389650f9237f444e8e091d5a0d2c8b88c7121ee271c32c88b106ba09f413f865b12f2445c729917b143232b47278b5920da041c18783170cae218c8f08e2305c6427445290d31c163f4c5138a331a46422c45d91d9136a07fc57e51d992ca414463b91d91f3241a48609020966f18fc2a791f09f3325946fa8f9920d1352e652865303fe2eec6a54b27964e2cdc66d4b9f8ca2194c79387df0f9222945cf8dd297f3195409f8bf922123a5432d4bf98caa19445a38653027e3612850c6531e723ffc8504e718ca6173c7384d85859232a45f48cbf1be3324c32d50a18cae3c9432c4ee59f3e3b92898cb3322623e4a5ccc65b046a09245cc51118a9e18c48884c31986219628b9d1730cb5321e1fa8c871efd3b7e5998ede9e1b227485d8f0d166642846f850e592f2427c76990e4990f40b4194814b190e1c1465f8be89b670ca40a58db297ff22743f08be7114a22c445d86590f9237f475690d30ca619448318bff1b0a2fe2704cead1c11418644e87c910a641826e5ce411b95459632f811122c942de1919034a3b3441c8ec90f0962f2c6458b83ff1a5536ce6a28c86a1bb437471b51178cc20b0c88b8db3028642da83cc65f0586195483c905716160c4c0888347032a04fc0ff8ebe9a07394c7394d318cbe196c32a82bd1ce942560c482151a1130c62528c309e2343c47888acd166642148214bc98f922f243284af38cb208540c48ac915962bcc3559094a3a31f248e88650a3cb44848f28d311a05476644e8acd16662cb4842907523b1470632b889d0fc2195445888630f92214c6fb91c10ca6478445288bb0cb2194481091d31d7a466488951d38cae2274429865510c61f246fb91d323c2229445d90211e5a33aa87cd0f915bd470642991d29c4722743e491e1114a22ec6fe8ead21a619448318bff1b0a422a76ccd791db12f2632987df1e4e422a8ead06323aa2ffa6f6c28b1b0d3b665798ed89e9f0f0c7a74cf3829e46aa6c2d1991b09371e7eb8658965309f413f8f3ca3a71f2432891d3215933ae44e87c923c2229445d865119d62ca45958dc719e533ae44e91e1114a22ec4318df70cae42f46758dec99e733cc5e44ded9bda361481051d39d5e2fe46758b2b19e5444e44e88630cae40848898dec9b3b367463a4ea9943a3aa45e891d31c453a966628ea5061134e669c91c0a3af475c429906097a3289c7124bdb83fe2f6a8ebcf9723ad38de4e38e19139632e471b51d7916222ec32c9043222a475a74cc6610c6214fc6ae4c2181da194a7fecdf917ed35863188d609fc33bcc7f04fb184aa3ec27ffc5cf1ffd3c3e7878bf097832f0429e8ffd1842173c32d8c7f029632348e58cbf0b5e16a47e68f2897833ff463f8bc11d3219627ccc9d71f322f425e0cc2107b619747fe85cf0cb60cb463f814b1f02084c646911f0592094475b8bc1174619545dc90c71f9a392c89c81571b153ff632d81a70352052c8bd4b15962a0acc7fe4f8388ca3e0a74dcef31a813a2651389c7220e3a845ce8bd31376272c7444c218ca6196c63f80910436)) (q (ReplayFast.packedGroup 6 0x406e3308493230d2ef61d18bbc9d33198431084931d31358e330863109263a32698c2cb1ccd457e125915ea1b30b3408e819116b136166c2865aa2f704fc8bd4d859b0a065486c4f0786260af47834d859b0a19446988d6321b2197c32a901b162e344c0ce819f1a8a04fc1918f1d1af60b2c7de8f9f008232140b08f789a2743640cb8d630cc2153c32886550c3a16d432c8d130c6230941678bf91c61406e32a8d310ca619441fa865f0b6a19846b190d9032e153c80d91a91c6239da698c6551a62457432f4d31864619846b1861d04a643640cb865523460b3c6128631031219627a4cf491d9e19526b1d0d9032a358c69890d92316062432c5039859e3a526b1c65b21b2065c0c981950cc2062432c8631032235141918d6312ca43646988193032a19840c4819120723c3c46e87c9113a3aa445889e70c3637f409f86549bfb25e48f088a5117637f475690d3218641444da8f111c122fbc7e98c771d92218c1918d451482318478e830114323ef47ce80411ef238a432a815b10ee44aa6b1cc25059e468c32a4e8d8cc23a346b14f0fa072436469886511e1e065c0ca81930312196433086310a9e06446a283231e4e0654330819103260ae40cb83231fc602ac6a285b50312196435c86190c2e1c1c6b1863b0b3216747728f3d1d66337c8df8b7b00823de47708e931ac22d4464d8cfb16ea330c5ae8465098e3d5a793cc25059e468c32a4ee586460b2c8d18654a07343640cb81950cc2062432c86310a9e3c3c328865307ea13dc2e783db1f093c3e32d90d90cae064c0c88f0f20720b2c7724f0f8f9237f444e8e0912ca23745f78ead0cae219478790d321863f4c32890d9032e34c40ca81890d72064c0c886610cb218c42a7897920a222c445288bb0ca63c9c8e887df239a427c8f2896d21ca47742e79039059e359c30d8ec9190e28644da89bb17fa38741ed83f514823674329814b1e8a38fc7c24d9d93ce38a2754d03905963b92714ca1921ca26ec4e38e291d52272c5928d9ca1b334c486c8e832316360258bc6610c3a125c31f85b50a9e2c5c6588c591aba15d47424d81a1b2198474186551b02196409f8d4a9b033a0c86c918b0caa360480586589fc72e047f18f629b034364741918b1b021944741865521b2196432984f5201a19847a184010c7e153c65285cf1ce23ce432d8253207e14646248c4f23c607fc191903520ca0c8c330863f0ca6478c12985cf0a9e13d42008b7d1cd20f5c5cb8ce318ca39045e58bbb17363c748d08fbd222e408a832d06522a638c48b08bbb09d22c74813914b0cba414c1808b790c5e18b46738cd51712140c641866d1b9a17a46448f69232a3ef26c0c6570ca23a0c86c86610c7e360424b814b0a9e3a3c32d8f4f0ca63d5432c918b0cbe3d6c86c86611d06195c6c0865b092e3a3c74e4f5b9eb619527a7c6610cb618fc74e91ec9b0334c474190d92316196c32886590caa36043298d311d064364330863f0a9e173c8f6903f0a3614646278c8b1e9e195c32c82130cae19640908f01172a32748038137064a19847898ae51aea35dc6198d1503aa2b6c5be827b19ba310c8b0912c9e9f19747a791b4970f2e1c750514786460af48d14f438c3217d47a14b71931a263c7a38b711942451c3364e2992f2271c82e90e5137638a27f1ce9319bd3a0e74186549d1b1c1c6ae4e29939628647148ea9212e3b7c63a4d338cba186c6994e838cb63a0c09f81ff21b21984328854f1c0a194c5f48cbf18c225943288e8321b219842a7813f1d1a07fc7f18be31fa225e446e87c91bfa22747568e05173e348486190511c122fbc7e9865317d232fc4f38d31189619644598c9711762f2482190e520ba25b48f291dd1a12085c09f8c53143207fc7028bb51ce242847918a410cc2153c4b28a2706463c747409053062e0b3c647913121b9312e86c86610a9e3a0c3288e8d03fe04fc7f18e050ca62fa428c8cbf1a622f8c7e88d09176a39c48508f230b6a406c4f388dd0ca2194c2e783db1aa610f43308c4b0c6228644b289790f9237f444e8ead173e348486190511c122fbc7e98f270fbe290431d86350a9e34c4513832306020b3c6b3861b0c2e26d46358c7721e238dc4dd90bb130225b467b8c9720c2410a7f1d0d90cc23a0c09f865103fe47b47028652964f0af473a4e838cb604fc7a28bda991f19742df853f0c36141c6478e83164e304a898cacd16663e4c898834f1fca42c40868fe29d532ff44e58ea89d1b196c32a8e8d057a39d26c2cd850ca9321e8168c869b0b0af473a4bfb97f622ea735c65d1e6a39aa746c6510caa43643308e8d059e36142a7865b1d0304fc74a8323060232fc128825517d2194c7028e81157a442a746c65b0ca2195486c8d851d1a425432a813f1d2a3f9c5ed50959cee4254329510b86463ef4184910b1af539de330854f0ca216d432f861d1cee316c8f68be9203618d431d8cbf0a32353c6539015027e11746128db50c5a0c8c829907116ca14745bc8ee91dd5361686c86610a9e194432f86550b6a187432c8d13092618c461282cf1c62196c5fccb7b027e0c8c74a83012036094460086529d1b3f441fa8e8c9d532e747544e299432197c4de8bfd13962e74754917598ea45d471450d9a1b21954827865aa1b343643288bf91b0a46e432f8e0f0c7e3dac8b890fa9ed7) (q (ReplayFast.packedGroup 6 0x2b74249854f1946309c32f861d1ac63e8c2eb85d91d36194c0488655027e378c0d381a916c2196a56ecadd0cc239bc5d886549cdf19841648bc10cae39bc32c84f1091e34bc87d88b11776328c32a902f027e214c6f88b5322de16dc70081951d6e31c47e28df31a1e196a700c9c712ca2f0432c8d2f1162328c73786610caa04fc6f88b530f963eac8f091f50cae28641648a2721f638046548daa9c03380470686531df240bc1018bbb13ce2d4c8b787cb208a16dc2d791331e6e26d48318ec31bea3f4c8ea8c771a922f4c5918b2921c137ce3e588630cae194c3f08ef91e6e44cc85e8df29be332fc6f84b2992f23b4a74dc5cf1d3539be5e08657233a19841648661040239bc0ca8b28961f2c3c5684add8cc20b2456e51338fc22fee4298bfa9947328c32a813f2266195465191710cb618fc801809b012e3ef409f900716c144ce32e85af0a7a196c5d9863f2006025c04d8bab1f7a0c8c8994bb38cb614f41018bc10cae198482c86530b9e198409f8c93227a2eca8b8cca30cc206848b85133997e0c0264ac6610696065487b4ca38cb21954651813f192a197431591330a7a3f0432e853d203604fc32c8bc10cae38ac87d84930c0239fa80dcb631dc6196c09f82c919593f063308fc12036124c31882cf0bb239fc5b38f530cb52ec616191d696c7197428385af0c563ae465f8e970cb53d5e32e85af19f2141c3158b670bb241c2779c19709be378a64ac65b1782196464a86610c7e328c24987050caa04fc32b83230c62406c73f82cf0bae1764180825504a2300432c86310ca613dc1ed85cf1de62d3a64acc950cb539fe32c8bc10cae118c73f8f5709ee2d8a64ac655027e325431f86010cb2124c38282031782195c7e28e97197e09541288bb121962e947028bb51f9a2eac3298fff0b220f6c6264c958caa3254715cbc10cae43ec8ce8e2a992b196c1648655207604fc5e086571d2e32b412a8251061e2ec46388fcf06ba0d6c64a86ed0c72136c26f84e30c7a2eec68791010ca6084470d8ea5171a0ad45d68ba31d4532568ce8ba49d472d647224bad8ca62eb47518c39192a32bc5b68dca9a1f0d6c1ae8fcf027e3a5c12a8bbb04a244041918d0f197e32b4187903b0cb2080c1ed8c571cda303c2328b4d1c360354598917b1b46057c82d8e2c969b173c32c8b4d177a3e0a5d9c13f1d2e467412a8251176534066808b3520f63982715c1951bc52d861918d7a96cf1974724904d0b5e141c5b34f838cb2315c7c18b609a1f06a40d381e71af544ce31585af0a0e44ca651c65f0caa04fc15e8e730cb539867308f7497d347845f49010a3ab3f4c8ea4f57897e08047ab4b29965207ba5f4c7cb17d21f825e0cbc119463f1c32c4c299d4231fe5ce8f759f3a3dd25e0cca30cb2052c5e0866118fe3c84614865299472f04651814b1a1e328c0a5865f057a38ac32d4ca397821984651814b18fe2fb404f8fe917ae06b40c88e330cba18840a5832522c6399c829865f059e3ef42838c4116f641c432a84ad1cd63cd469b8f0297db328c32e8bed0a0e31fc68886531e160c945e08661029619548db90d91cb242d4717809701363ef473e4e2f978219840a5832519461974283865518fe34443298f0b236e396466084ad0c4215148268e2f04023c942d784931c7e2f5c79491e71f7a06ac167916d1a8d2fb663f83250296197c5f682bd1cfa2f5c6bd865a9cfb025c6bd865a9cb332fc65390531cb241c28f3c65d0a0e188418491e71ade3ae42ff8e7c975702447e68bab0ca5328e6518f2f19462f048168d2b04a6196a797cfc70cb140b6651865f205a196a651cc7f19462f043308f2f0ca6052c614c213040230a47d68fcd1efd3cbe32c8ca31782198424986530a9e18c42e783db1e5e34ac80d8cbf0bae176477985a91f0a2ed40a58c7f1f0201ac0c881af18ce2bfc6644f2f8cb6197c15e8659178219843188e671e5e09447594d2b8cc2153c80d82cf1ccd358e330854f1ac530466809080a16b151485a50938a323bca759cbc10cc21964249814b18fe080403583551d6607d45788bb5058e042c84981bd17463042651c0910436052c63f8c66a1af435c6518d2aa0371984318901a970f41448838ed318ee3ff47ce8b3316462e1c7ba4bf9a1e225e48284d0f8cc218c42a78d0f203536ee0ff813f1b7634227fed07b1f3a429c7308f74a3ab45246fa91d4971f07fc09f8e049eeb417c7ba8e19171e3ff27bcce191bf146be70c912f235e3b2a8eacea117a5427e82f8e189caf326472b4e5d9cba395a7d5d1e11cb93e5e8e78e5ca1ab43547cb8fab213d42165668b33210943867508bfd1a5a438271dc4010782154471d4bbd977a194a59acd011669385e6968e16a1c326d48534bd3973a2f4c710912721c22fda83dc9c720f54456831911523a9438682f8e19163d2da644e8b690ca92dc65918b2d16e1473e808908d239d44be51d912e971f28e45c74e19947244ba893ca41224d389e5208e2699fb290467e5121a242386283dd07b1c3131de63b8e189c2b448470a4e17a0f6385a840d08121c13e7e84089bc9a270b3c1814dcb976a05a46e54cff99fe196a8ebce750cb52da65b491d69e932da47a44f3795863cda7ffcfff0ca52da68f08b68970f2e1c5ce515f8592457a58bcb170cb52bce5618af2962f36141258f1f0ca9) (ReplayFast.packedGroup 6 0x12942538f2b2102359432b865510f221dc7af865d162e01ac32a81ff194639548e58f2b15d6367c1538e35194e2eac5ed4f5f9bde34941e98d650cae195443b81ff162e328c32e806b0366054c76286591afa06dc80c8f5f10f22b3c7578fdf1b42327c88890ec9b432c5c65181b70cb219746cf8da1055608ac664865b03ee426c1918b11188e2e8c5804e9b8caa04fc7f481ff1d3638143295081832e06248408e8c9cab197458b806b194619540ff865f20d641bc0c98ecaa39719742a9854f19293d466099110a10318c432c4d659d9e19527a0c54f0cc12dfe31882c90cc1370e577865a9b2f128c3188d5c994319642318ca11b792afe55d8abf158204fc7a9865aa26f2b0455f813f15763d4c32d4faf85563ebc89b8d96a21f2adc55f910e9a033f3420681ee96a319642a783db16a13e065da84f31f012d665da84f51f013cc67e6840d1e512b4e6cf8ad315d63cc2589cdf521e242148104d0b972e107c685514f8402027c8a78d929837075c60d8658a36319548d8865a96232bec5888b130cd53e2e330863120ed47f68fe8661157a2ae456086551f162c5c65182030322041c7de8b5919ce41cc6804b5991ba198432a90070cb2128c08381911c9a195c2788631157a2ae47de8b591746370c1018ac11f162dfc31f8f411aca357432f85d7210215647a891cb1caa2e9c7f28c1b2032140c56a8031220638b456b8d7e9a032ba46c14f418cc218fc7a08ec10cb2197431884a30a8a35726b2cd650cc13e1e64b889d11ba3c8486187df1f0e441a8efc659192e22cc44e908d1d5a36648ef4c11982234028d5c323235533ce32d83230cc219740a7819123963fa42a282010b5e33cc0f78cbf175535963188d64a397472c55e8ab91f7a198432e814f0cb60c8c74a91ab197e18fc85a51cb8cba194c0a78d4d0cb2313633084a30c62151431f8e8ca10338c42ac8e8c9ea73ef45b04f87a39e3e1a7dacfb51ea5477e5f391dea107328c0c89082a2b303b415580c2964b2c948ac506f832241ba8e3c65f0a0e471a8e4c0312391426e5da84f103e53b2e32f8655199a41fa83dd0f1214e41ec5fe8ecaa25314f489450aba1563ccc84d90809d973e745ce8e2120be449c7654f799c4e3de45fb4ecb9c322c7c5fb508f83fa423a651c65b1946094c76591470ca92d465a88c4c9d97196c7658ca30cbe472c09f8654a397472c74a8661059e124c2a78631230d3b2e7658ca30caa46c432d4ecb9946196c12983231d96198424b86551d1e468a5b1cc091f413b2e32c8ca3013e400c32a4ca39946195263fd0511da6271c79990e120f631fa651cca30cb6092c78f512fa25e289c7654b5ba02e30f2651cca316b619745b18e750a8a3a6432f8e490a0e195409f8cef0a36329c6588e3120e20b248bf4cef99de39d45e086571d32197c5ad865d1c922d8c6518de71e3210547b34cef8cb22d6c73a8e990caa197c724865d0a8a2d8c6518beb216a1054329905919613a665b18e75092e2d6c32e862119463a6432d82bd176e32fc191830b062619525dbcbb71a7a0af42a285af1966379467783231e9a3b3274ccb5b0cba328c32c8e990cb6413c32a4e758cc239d45b18b5b0cba328c32a9059176e194a73ac6611cea32fc32d8e970ca939d65ad865d1cea197c283866116c616bc5e086570cb6195409f853d21f632e459d4e758cb619841618e750ca92cee59d8c7c96c7328c5ad865d16c63a6432c8661144e196c29e88dd0b5e0c8c32a8203027e369c15e8313206a3fcc12a8251216a3bd475a91189b4f25945e0886319462d6c32e8e99186e2fbc29e86610c42369c4bc8d2d0b5e26cc4f386570cbe28647078d3310a61f2c2bf8bf323c237dc8439193215e47e47e98df51da631cc7ab8ed11eea2e744e38ea09eaf2d6c32f8e491432197429e86610c42369c6518e990cb2196c69689b313ce3d5c80990a721d22e747ba8a351eca176c6168d3ca233194c10a81f296c7328c5ad865d0a7a16bc5b1865520063f348f84b6385922d6c32e8b630cb614f432c84930c62195409f91191cfe197c7a98f5696c719545ad865d0cb614f4164813f2232197c7a98b63176638aa6c1c65f062604446c18eba96b719541018b5b15ba309c6528653092e2eec2a78ca3205e3a3c09f865b064639741898ff316a62b648228f371ac619648cb8ecd16ee322c8d24e5d99462b742a78655184e40bc6a089790cb617342e38de5144e2d6c5e08863194a1f848088e5d211a194c77c849712ca279c32b865f14323cac7b88fbb1d1a196445991930bb218b42ba8cef1a7a38348de89c71d86214c87990af1fa62e1c5e38f18970f26d45c38e1f0f9638ec6864d639ac63efc8d28cca96b719545ad82bf23ad2d6e32a8a271782218c56e8c27194a1f848088e5d1f2e194c77c84971776153c651896513ce195c32f8a19059240bc09f903b20b22d6c32c88b121f6383469784f10c62379c32d89791d0e47bc6498ef1195a214c80987cb04a22bbc8fb830f1c222fec88089b51e6e37cc831821d1eca45447698df520f6429c7ce8bfd1c422e7482f8e1919fa2e4469d8a371d96308c4e38e1b139635cc63a51559f9a3dfc3294ecd9d9a4552613cadd184e328c32a8fa31efe3f348014c278caa3e8c329809120053e8e56e854f1f46195465186590926309c8eb4fa38cb2)))) (q (q (ReplayFast.packedGroup 6 0x2e242bf8505197a2b7c5cb8ce715ee30345bf824b1f6a342c8d94b7f8cb63a5c32a4f8d9f1a2dfc6db50f9962e472c6b2863f0cc23b3c32b8ca320f218f431c887910ee121c673834b0cba16bc28390f89b77472c6b2863f0cc206547678657162e328c83c8655027e18f431c84df10f221dc24382010cb6331c6568dbb02ae3fac32e85af0a0e2ba467390f895d306e45748dc91a4a3f3c0df8f8ca1f343e432e4d659aca198476786570caa46748234d65962e3b3c32b86551d8a472c09f8d651e3e19748be8b61059e2b0432d90c7059a2d82863d0c719924504633865b23962d8456082cf1e3e19748be8ecf0cae2c5c6668655027e359431d86351992450480186530c2e17248de4c67832e062463390030ca62ed42fe8b5095832afc32a4b618cb621dc76786570caa04fc6568157162e3c7c32e8d6519463b141008d7d16c22ae456081911b46401c8c88c011fca2e8c32c8bb50ca618c480c83db1b7945f658b8655027e328c43b917d0cb644147f54f1f8caa472c09f87051e3e2c5c65188770b5e3bcc32a813f1aca2c5c77f8cd70cb53bce32f8ef30c36196c1648605195a3ed40ab8feb1be2471a779c655239604fc6b28b170cbe3bcc75786030bfe3d4476786570caa04fc7628b170402328c6be88770122194c32d8cad16c2055c0c88cf31b46401c5ac8fe5174642cc32c4f519bc606445b0865a9d5f3bcc32f861b1d9e195c32a813f1aca3abc7628b1720060244329865b16c2401c7a886589de7197c30d8655027e359458b82cf2006026c7de5003a396195458b90031de619643188c249d9f3b3c32a4d65962e2af48874f1f9e3e092c32d4f1f9e3e19528e5cb170cb6195409f91cb1aca06540c881930cc2351429f9081216e197a6b2cca32396359432b86551d5e350457c907918322d1c57c8d410caa04fc8e581ff1a022bbc6494b478ca62d1c8d8813f22be0b247da85af0a0e47c46f8902f1d71306657c8d650cae328c83c8d410caa472c43c8877090e12348d8813f0b5e37c43128627183216aa57ccd7d23962be46a090390cc2195409f8f6f0caa04fc77f8bb90cc204fc65181ff1b2e31a432c4bb99772025c66b4f6f8cbe186c7468d5f059e0c8c18085af197e3dbc77a8bb8a07319548e58af91a8204fc7f4903922ba197a81cc6610c3640e463c4d978cc207fc2518d971d1a339c8b24d418a7a472a57cd1cb0a7a195457c8661032a46c409f81ff1a82472c57c86611aca195c32a8ca320f231147e78eaf1d8a3bc46e28c13209935063298d010b9e3502622c661032a3f3c67382c91b912be632a813f1946472c0ff8af91afa18c432c8189188a339c30d8ae70cbe2b2c77f91691a7d311631886592396359432b865510f221dc6228cbf04a63c5c85a85af0a8a194c69e8f211a4a40bc7b78cf9176e197a622cc45013e4552622c87910ee359432b848d090e472c622853f0c6219640c48655027e328c0ff8eaf1d8a304c6dd8d4d190a3c1c5da86530cbe173c2838d330ad633448178def168a2b2c85e4d3f9a7e360a622c5bd0b7231126f7cdef0caa3f7c09f8ca310ee19645798f151a36194c0aa80f91f5d42060ca90810cc133360358ca30caa07fc32f8ccd06aa41bc814907ea0e7198480390731b8d472e32e8b17194619540ff91cb192a439c7c4906b054e0abc155828522aa361c840813f17b6334468d4bdba10219647958bdaa0d7197458b806b194619540ff906b0caa04fc8e5865d192a439c7c49081162e01ac0ff914f200e47b404f8fe904f6402c60481f9205e36328f6d1cb0cba32548738f892102453c32a8b171fbe04fc65181ff19a2346c035915523da2c5c87391551aca472c32e8c951f1242048a786551fbe04fc65181ff19a2346c7ca8c971d82286444e8c9900d626d443b803502b605544b281b31fca408c82a89c71ab63cac0e081f69ab722cc6cc8d5b201e2c5c651889d1cae38344f38b3f1afa2be45ee8c99144e2fe437e89791d3e3dbc8a48f8718512fe64f38be921a6383474590631fa645247ba8b9d17f23a826adcd5b19ba175c2ec8ff321ae3f846108c22a3db364c8ac91ed0ca541ae32f906b20de064c7654d878caa197c1898d86a29f19748e58c9521ce195458b813f1f12420432c8f2b1fd22f6c8aac09122a936367198653005636348a785cf175d3e2658b8ca30caa21dc8188feb180e055c0a98f890cb5439e64a8b171946197432a88770cc240c47f58c0702ae054c32d8f8985923e2264ac65d192a197458b806b194619540ff90e710f221dc5678e55032a0d2c7ef8d3905563b5272ace552396197458b8ca30caa07fc43c8877159e42047af8cd11dda39548e586311d1a12947958b172102328c32a81ff0cba3d7c81e85d71d3540f681e81c11a113bb67768acb23022bcc0e98f1506a6194c0aa815315c63eba776cd650cae21e443b8acf0caa197458b91cb1caa42047af8ca303fe33446928eed027e31a276aced51b3e2c245758dee9f5f01ac32a81ff15f2346c1558faf1f5247b268dc65503fe21e443b8acf2376346c6844ae3962e03e457191bb181531a66a686531a023dfa776cfdf027e01ac0ff809f1fd2402c721902f0ca62ed48dd8e710b9e0f447768c689ebf472c72a9081162e19643188f2b1d1a12947af8ce71fae175c74d4f5f8cb239548e586311d1a) (ReplayFast.packedGroup 6 0x2e145c190a8a21f37942e78c7a9ffb408476790aca13f388484f8df8a0f743c483d8ffc957b2af48874df99bf2449c7134dd99bb22f4a561cac51585455604f91550cc12eae04f8baa9e933d246914e459bb23912666cccd162d41be651906ea053328c81450aba156196a804d009162d41e665190789fd7328c7f54e03a1a6380c5b54d2390c6195c6918b689bf337e45fb4ca399462c5a58fcca3162d37e66fc8dd9163d370e6e186609acb35943304be38c62198283dcdd920f5449e6ec9126986330c43304dd79bae1982648cdd919213db67b68660a33b37648ce51db8a9e198287bcdd921ed334e6698660a133376484c501da03a1982652cca50cc12d265a486609ef73dec3304f639ec619827bfcf7f0cc137266ec8dc8971f175c3304f858c061982798c4ab0cc145e62a28660a03f176433051c58c761982680c6350cc130f625486609b8710342a28dc2a2d32c5c651865f032645a2563d17315872b0c5638c3c9bb3376468091c5203d400632990010cb1471632c84a30c62153c8e2501fa03e052c0ca8d010ca6376432c863107b6153c2e791790c0e2c5c7c08f311f0945e680f819523622c5c8aa8f289a032c5c7ed901ea38b194c20691c4a03f2c5c80f91b1197e19540ff813f032a195c6ec86590c6240c42a78d012362153c03581ff197e45e40ca834b206204fc0488b8f1b62476c5f1902f043a196c7788c07059237a45ea90eb1be23f0a875d0eb198a3c1469391f715a63d62680c65309ee340465285cf07b62bc47c28bbd2145407e6f4865ca1d703b48754dd9a362063c6f4865d1bb20d2c13f901f23363cf48ad8653194a2bc48418654a33737a432e8dd904fe196c80f8d8504960b24191919a997f328c58b4de98cb637a465f8e970ca937a658b8ca320f246c458b8de90ca632cc5f5841508263d9c32c90590ca932ce6f48653032a2e3c32a4de98b9e14fc8d881951bd216bc65985a91f9a378c32a4de99bd219427bcc35f1ef1471632c8653238a453255dcabb16c53fc632a915d962e45747f8813f236219647f486610c6206440c98e332122167c2cd9081235a3b6c32f5091a36219842a7915d162e04fc7f48191032638cc8d886611fe21964318809f21223b745da90411e3a3b8c189865f1eda3a342c985990b3a44dc60f8b7b1dde3ea432e8cc11a6633e4283861b169635bc5aa8b411c613ea60158201054e3ea40658b8b2246194a8aecb17013e196c8ae91b10cc218fc6898c392362198458b8f6d040a40cc32b8fa10ca613d42068cb502a200ac7778e4123420a9c6c98e7aa34346c45bd86610c7e4684689865d1982186c5a0904d1c6215bc6af4c39987219746608b41226a2c6425491b4a2bb457432f5135a36219847d091350ca530e68d88661162e3db47d086531a2630e48198657054e30240cb8b43094612a46788659194e401c5b98b811e36313a604cb17040a46c4330863f23423a343188659200e302477b4f1b9e363fe277bcef70cba4684330865b0c7e32d41918f8b0cb6344c61c8cb5162e376c7de91a29f1719647c58c4d059e197c09f83130619468e19191a29def344c61c8cb5162e3bdc5c98de1198e196c19191a297272e4c8d08cb5162e198432d82b3027e41dc866865900d6328c7218f7d23753e867d091b10cc13e868d88fa1228e197c626900b0cb1451e32d8cb5228d3e8658b865d1f42362432d4fa18cba468465a8fa104ee09ec72990771dcd3e867d0865c9dcf3b9c32c50778c7e18c483b918b059e197c18983029f432c5c65a8fa10cb546862a791b10cc1344e81986572362198468991a1095233942ca8ce1187d3396672865d236219848d084ab0952344c89a865299cb46c433091a1095612a46898653226a468458b91b10cc2339432f849700d6128c32c8197040a335415384ab095240cc32b8d130cb6194c27a840d0c7e32d42e78ce11a0e354c6278e311c82448c5c0832320e630245b98e5f1dae454c7b191c91d262ddc62e8b0d160e366a8d0d1b10cc2153c31f813f0cb632d48d08d1f1a26194c20690330cae13d409f8b171c86085c04f8189211e328c65a85cf1a0e39048e582030cb62e4c0358f7d200e302458a90cd0cd5468632e91a10c36197c15e8e729a3f40cc32b8d130ca610348d886610cb2347c3188463169a37026b2c197094635e2689cd1320161962773d007196a2c5c32d8ef116c5344e8d886610a9e18fc65a918b1f16197c189813f1a25347e25186311a3d472e0a1809d1ddd32d6129865a9b27030c2208d92a2470274015820500d6448c65a5033a066472c32c918b05923b9a819c65f057a196c12990329dcf3b9c32d4f019e0233628e5cfc7162d369632f83130222369475d4ecf9d9e19548e58d65156e2ae431f866122f6196a767d1cb1aca18fc33091b1032a3b3c32b8b17194641e427284db09be19541008dbb16fa025c02f90f92162421c43b8ecf0cae19548e58d650c7e198458b82011b76328c87c90df02aa065402f90b1012e18f431c84e509b621e4243848d1d8a2cac6288c1b1f1a41643298e710b9e0f446ca8b451b593e368e58d650c7e19840ca8b17194636ec02f8ecf0cae195487c90b109be3e3432c5087a10e42f47d28ae103be19646378b3108ca197489491b10cba14f42c88b170b2e2eac32d85cf0ca608041648ca3032a)) (q (ReplayFast.packedGroup 6 0x4144810885321e535366a6815116c5414658b8b1f143225e48b5896520a238547ce8b6f0cb63dec32f8a2723b62bcc1918ed318fe43847618f65136a00ec8878c7b21c62bbc7f64ef9962e2c7c32f8c3d0cb619645138b6f23b6467c7288863186e22cc8b589651df225e450c8ff10802103420a841313ce1f2c8b39133236a32c48f08fab1b3226d48548e0d192e3b4c8318e13220e31dc7ce81891af24382579cb1f0cbe462c57950e1a20e43828b5d16b15e62c5c32d8c3522d62c7c32f8c3d22f219645b791db233e3c040358323049645cc6c78ac6a2d72c7c8c5865e9e03196408c8f011af145e68bc8653194a457432a5179962e2dbc32e91790cb62c7c32f8c3d22d6407c58d8d5915de0c8c7468fcf059e313432c8fb91ef641342c2856d1d622d2457a8ca7046a2df48add15b162d30f632a8c3d22ba329261ed15d187a3cc458f865f16de329c5e291791f7216bc2d5901d171e3d8c2b88c78978b2c5c5e28205163e197c6b88f6d19a639444318c3b186e227464c8d990cb2325c45987e1239e3a2c8318e0b12ca3f4c7988c3d0ca63be48ae8ce914322dbc4da8a271a1a1f2c8b3865b12f2422c854905116263b4c63b8f9d21c3286432f89c721c22e7485f905f170a38947684d71a2ba30f47988b6f1ae2476c7c74d719ca2218c61d8c37178a227464c8d990cb2325c45987e1239e3a2c8318e0b0ca633a458f8a1922ce35c4854865d13663f5486a8c731f3a2b1458b865b0646405c58f865f1ae219747dc9179187619648038035040a457461e819716de30345618de50d0e300c58b8b6f21fe019468e8c049807300c2d78b990b4e16ac7bb8d5916be32ea561cb17202e303432d824b0cb22b0c5ad8cb71f3601d46ff8c0b019e45da562ca27187619645628ac91aca3b0c7108b0f1ef12c7e58b865b163e19541028f2b22f22dbc6ae8659200e465c60b8cab15de094489e8d451f92336402f910f1a6932ae32a865b06460af4189830a982f0c8c12a8c169abb2c5c15e865506263cac626917918762dbc5f18d5d19ce32ac58f8da51d4e3aec32d8e5110c6401468b8aef0496194c3f08fc90802259460687cb22ce36446f689b321a647f48b48d44a1a7227464c91cf21a633a48618e031e9237d463990db1d55401615e86550626196c191830a9e573cac58b865d0caa0d540358b1f20093cae7a08b6f0cb23cac6664e51962e39447d98fc70cb139466528b171f6619643298201029602447284fb3a3163eca61acb1702a230d2600cabf1801370e7998e169a2f345c6e14ac79a2e2b1a6b2cd171ac9313668b8c4ca2ab345c8aa51fd9a2e47f2679cd1719e52f8e68b8be29823345c6084c7f9a2e31fa7bacd171ee93a3668b8e8c9863345c6184cb19a2e32c26ebcd171bad3db668b8f6ca3b7345c8ed516b9a2e45aa8c5cd1723152c6e68b8b1aa36b345c8da4f2b9a2e3caa669cd1719a531e668b8c78a03b345c80e4ca59a2e32925a4cd1716913dee68b8f7a9ec7345c7b14f7f9a2e3dfa5c7cd17171d3d0668b8f409f0b345c7c24c3b9a2e30ea798cd171e6145e668b9178a03f345c80f4fb99a2e3ee26b3cd171acd471668b91c49a03345c6804b6f9a2e2dba6aecd171ab930f668b8c3c978b2f1468bc6551a2e197458b8cbf206246c432b81370696196c1648d7b1a5243da6bdd1b10cae0ca468b865d04fe35ea68bc65b1a2e195429e90490ca6173c74b5049a09236148d88fdb0cad41268d886572092195268bd1b10cae065468b8d8502963ca455e809b198e2f8472285af1755391668b91b10cae36140a58abd197e0654794809b198e197472290310ca92eae29e8baa9a2f46c468b8656a08f00ac0178d84a1c3271c8704e179c2e31da854c89d0cb222cc64b90a8a2cf459c3284bbb977623728d8c6552362411c8ce91b18cb646c48af8654a36346c46d886530caa04fc6f88bbb0caa04fc7ec8db10ca636141008195197e0d2c0358feb21de2bec6488659195a4634187815f1b260b246e490991df532b632d82c9195937c632e8df11fed36c632a8db1059232a26d8cbbb027e3f6410e81951b6236141008cbf059242645f4806b207640c47228ea5005645625f4d1b1197e22746c28fdb1cae259464c813f1be22fa48698e0d032a42641648a2717763f6410e8db1040241e44f3865d136634b42d78bf30cb625e44e38fd320a2413c6568fb52292286418b830f223a39e47c98e1b1a1643c465e90db0b063c8c6ec50e1a1c23b7c75050c9a19238948d78df8a0cf419c7f74bf3a3623fdc5f98d849d2f44f474b50d592f2441a578c13f15e13ff644e8e8b1ffa435446388c91afa3b1480c507da0fa3c425f9ccbf113a214c5f98ead0caa194c3f08be721a63f6c82c8863116243cc745911497cf214c5f350bfa17e2f448978df89ad7373c5f08baa961f417c86d8b9c95eb0bbc57a8b0f1ad5436e69690da9c2b271c70a5005822208148028f5c9aa335443e54c739a5a31ca6e4c19506ba372288ac89d222a477a68ec5b70b6234727d9c6551f66197a666cccd0cb93b466fc8ed11c313aae5ce8eab18a9385670a91211a5a2efa674d15d13cd3d2e7a58ce90cb1315650d865f144e315484f4c77936a271c63b51fb8cb222cc8fd50218cb222cc76790ad192e4082854ce8b1ff92e0e100906e958f196c7bd8ac6970b) (q (ReplayFast.packedGroup 5 0x3d4a673cce70cb6195458b8b1f1dfe052c55e9047157e420c5b94ce7962e339c58f8eff0296457455e8f6d1f9a3c243298f410cb22f8c32d90c51ea606447268f8117520f6c2e79001169e3e145ab8db4a18b2c5c77f832902962c7c04d8255218a469a8aed15d1f9a3c247bf86529edb2c5c7b68b831dfe052c58f8abd1b66196a5c1cb17170633ca823cb171dfe026c8238fb09f9b2c5c77f8b1f1f9a08046e78b171dfe064c0c8865b1a8a34c479f86549a6334c477fc65b0caa3bfc125832320953bfe58b8b1f0caa04fc32d8eff162e333432d8655027e2c7c7dc8cd7162e3db432a820120220d548378abf205241fa808ca19162e457466685af1e121f7c8088657194619644588b1f11ba218c42990f31ffa25944bc8ed3113a423475691f52186454476790ad1cae194c27b89e717c6289c6e1898d131e2b345998b23165a42147a3853521723bf482e90ab1c2e3dd41ed8dd1173a47146808bfd19422dc47cf90131aa233fa6e1cccd1e121f7c32b8ca30cb222c48ae8b1f11ba218c42990f3113a3b3c85686531b862c943e583f51bae30c48524dc3a2ba279c78487df2022195c651865911622c7c46e886310a643cc7fe896512f23b4c44e908d1d5a47d486191511cae370c7ce8f33144e33342d786531d9e425c7cf8bfd173a43247ba9175146628d480483db1ba20bec2f891c51a0233d45768fcb1a0a1f2a66bccf3157e2af45788d45032e0c8c8d34eff8cbe3bfc58b8abd19ad333632d8f090fbe404432b8ca30cb222c48ae8b1f11ba218c42990f31ffa25944bc8ed3113a423475691f52186454476790ad0caa395c4f389b5199a3a2c63b8a27164e28647ce8c11214e41ec5fe8a33146a2e7417d85f120ce4322608d15d163e23744f38b331646421477e905d18213a2e4b28b1f11ba3c243ef901112f2196c651889d1e121f7c8468ead11623a2c8fa907ca34f3d0432c8be3234e359a8aed15d0ca93c267848655163e04fc6004dd19e8237447bf8c3121253c2658b865b04aa3c2432a4e57963e2374651889d1cae2f0c7094b25962e41745928f4a963f2c7c3298ca522ba195258fcb1f0cbe462c58b91790cb6196472889e7199e080458b82531bba2aec8ad4e51962e39444318c3722d625948fe8bef0cb23be46a687e11f2e473c79d90c31c262dbc61e8b1f0cbe476c8cf8ca322aa062444e8d791db247ec8284d4d962e45e432d8ca504a608046ee8d4ca3fb2c5c8bc865b0cb247f457987e1194a094c6a64af38cb22dbc61e8b1f0cbe476c8cf8ca3031235e45798e5110c630dc8b58965192e22cc44e8c991f4e383474f8ed917763be48e78e8b20c6) (ReplayFast.packedGroup 2 0x1dfe2c5c58f865b031246ac1288655200e2bc28d5d1ab157e19528d5c65b029e46aa55fceff162e2c7c0c48abf15e13bfe32d8b171dfe339c32f814b163e328c7a08201157a36cc0c8810b058e409432e85af1ad5339e58b8eff02962c7c673865d19e63ee432d90c5157a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008806000000010000000000004000880004000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008806000000010000000000004000880004000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008806000000010000000000004000880004000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 103, 107, 122, 172, 205, 206, 215, 219, 230, 234] 0x44008806000000010000000000004000880004000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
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
