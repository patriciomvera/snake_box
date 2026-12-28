import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x176ee65ca)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1021842f85d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d22e454889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b42682d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13e2444788b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2e45a895) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2b9)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744a81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e635c698c3)) (.fork (leaf 0x20220438841) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc48831) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc39833) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1558fa)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xd219c31827) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021c436869) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844e899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x16224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2dc53837) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15623c45883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x5)) (.fork (leaf 0x1e62d459893) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc53827) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1538f6)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1c61ac33863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e43b839) (leaf 0x12689c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a433829) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3646a855)) (.fork (leaf 0x15224444809) (leaf 0x129822))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc29833) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1822e45a899) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15787e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee19c23827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ba2744d895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1de2bc5582f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e61d439863) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da394668ad)) (.fork (leaf 0x1c629451883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13625449883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be3646b897)) (.fork (leaf 0x19a2b44888d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5a034)) (.fork (leaf 0x1e62ec59893) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1d42a835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf61cc35863)) (.fork (leaf 0x1762cc5589b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1528f4)) (leaf 0x17a2d45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x104177) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2f45a895) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x63e)) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21a433849) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba35469855)) (.fork (leaf 0x14624c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c456891) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61ec39833) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d452825) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746689d)) (.fork (leaf 0x16a25449815) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x620bc1682b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(finish h)⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x15687c)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x104a07) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0xf61d439863) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1be3746d85b)) (.fork (leaf 0x1a224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x13a2540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x1606b9296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c72869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2444688b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4e01c)) (.fork (leaf 0x1762dc59833) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c6384f)) (.fork (leaf 0xea1cc2a835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x104147) (leaf 0x1e634c59873)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec598ab) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1548f8)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1c22844f891) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x10d18f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1922a444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc778df)) (.fork (leaf 0x1762d459893) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63d479873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45a899) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18ff1862e)) (leaf 0x2023045f8b9)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61dc39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c62cc51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a62cc49883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232463889)) (.fork (leaf 0xe21b43582d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x73066)) (.fork (leaf 0x16a2cc52895) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc39867) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622a452889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822f45d89d) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1776e75cc)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842f821) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc3384f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15e27c4888f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722d452835) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2bd)) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e635c69853)) (.fork (leaf 0x14622c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622b454831) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec39863) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1857032aa)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1a433827) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61dc3a873) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744c821) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235464859)) (.fork (leaf 0x14224446889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61bc35863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4d897) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15626c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7)) (.fork (leaf 0x1762dc59893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1d439855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec5589b) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e6f52a6)) (leaf 0x10f1bd)) (.fork (leaf 0xe619c31823) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e42c839) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d638c5586b)) (.fork (leaf 0x14227c4c821) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x15222414809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x102169) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235462895)) (.fork (leaf 0x15226444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x102145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744a815) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 58 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x18bf102ae)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13a26c4681d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61d439833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16629c51883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625449883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239464869)) (.fork (leaf 0x1be27c4781f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2744680d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5d03a)) (.fork (leaf 0x1722d459895) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422644b889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023e440879)) (.fork (leaf 0x1822f45d8b5) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 62 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17aeee2a4)) (leaf 0x17a2d45683d)) (.fork (leaf 0xd619c31843) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43b875) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434867) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x18628c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ea1b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61cc31853) (leaf 0x122894))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de33c5786f)) (.fork (leaf 0x10f1a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744c895) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45b839) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1887092ac)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee1bc33827) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d2394718a5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43a85d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2744888d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5602c)) (.fork (leaf 0x1e62dc59893) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d439835) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x20238440861)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x181efc2a8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1a433863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d639c71863)) (.fork (leaf 0x17627c4d893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233464851)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1822844f821) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2e45b837) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61b435863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3544a855)) (.fork (leaf 0x13623445883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc60881)) (.fork (leaf 0x1762d459833) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x123896))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e2644b893) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45a839) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2b5)) (leaf 0x2023045e8b9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2844e895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043c871) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc56831) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3446684d)) (.fork (leaf 0x1e61dc39863) (leaf 0x121812))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2644a893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x14227c1081f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0x10f18d) (leaf 0x12c828))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2d459835) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1cc33837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722644a889) (leaf 0x133836))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 2 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1776e72a2)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f859) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1dc33837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3582f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19e2444788b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1722d452895) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2bb)) (leaf 0x1a631461883)) (.fork (leaf 0xe21a433849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2844e88d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c69893)) (.fork (leaf 0x12622c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1e22c457831) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19a3144684d)) (.fork (leaf 0xf61cc31833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744a893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b899) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x184f022aa)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc34867) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc3585b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1d62ec5588b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1c22844e899) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xde13c1780f)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3184b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19623c45883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x85)) (.fork (leaf 0x1762dc598a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be33c6588f)) (.fork (leaf 0xf21d439835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2ec598ab) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17def42a6)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe619c31843) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43a859) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc558a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c22844f899) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e27c4780f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744681d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19224444809) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e2d459893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de344678c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822e45a839) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 58 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1578fe)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635469893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3946686d)) (.fork (leaf 0x15629c51883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16625449883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23a472869)) (.fork (leaf 0x17e27c4781f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5b036)) (.fork (leaf 0x1722d4598a5) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21dc39867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x13225c4a889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023c440871)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a6ed2a4)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d88b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x10c177) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac3384f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1822844f89d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15e27c4788b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a433829) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea35469855)) (.fork (leaf 0x18624c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe618c29833) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de39c6786f)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa25449815) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc4c839) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1568fc)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee1bc33847) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d2394718c5)) (.fork (leaf 0x1422744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ae35469893)) (.fork (leaf 0x1021f43d875) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2c4578ab) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61d439833) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227448821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1a228448889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xea1541a815)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4d897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1e62dc598a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ea1d439855) (leaf 0x124818))) (.fork (.fork (leaf 0x10c147) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10d1a7) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1816fb2a8)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d639c718a3)) (.fork (leaf 0x1762744d81b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d632c5586b)) (.fork (leaf 0x14227c48821) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x11018f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ca33462845)) (.fork (leaf 0xf61b435863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b23544a855)) (.fork (leaf 0x11e23445883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x123816))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e2644b893) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x20230440841)) (.fork (leaf 0x1722d44c839) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2b3)) (leaf 0x2023045f8a1)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744a88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2022043f871) (leaf 0x128820))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a899) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43582d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1101e9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x10e18d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x79072)) (.fork (leaf 0x16a2cc52835) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722a452889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023846e8d1)) (.fork (leaf 0x1422644a889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x152874)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842c821) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c668c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc3382f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14227c4e899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19e27c4888f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2d452895) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bf)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21c434867) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744681d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x18622c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c456891) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61ec39853) (leaf 0xced96242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2b452825) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc54839) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x185703604)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae354698c3)) (.fork (leaf 0x102a03) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1822844e891) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x16224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xba1540e815)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d88f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19626c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x87)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1d439835) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x101147) (leaf 0x1e638c59873)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 60 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x154878)) (leaf 0x1141bd)) (.fork (leaf 0x1c61cc33863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844f891) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b43584b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235462855)) (.fork (leaf 0x19226444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762d4598a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd259d338))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1aa2744a815) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1722d41c835)) (.fork (leaf 0x1722d454839) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18c7112ae)) (leaf 0x1141bf)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3785f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c629c51883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746d89d)) (.fork (leaf 0x16625c49883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2b44680d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x6a054)) (.fork (leaf 0x17a2d4598a5) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21dc33837) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644b889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x153876)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xd619c31823) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e43b859) (leaf 0x12681c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45582b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc35867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14227c4e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x18620c21803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2544681d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba3646a895)) (.fork (leaf 0x13224444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x110a1f)) (.fork (leaf 0x10e1b1) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61cc31833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x114a27)) (.fork (leaf 0x1131a5) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2744c895) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x188f0a2ac)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea394718c5)) (.fork (leaf 0x17a2744d895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2ac4782f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1cc31833) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16629451883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a472869)) (.fork (leaf 0x13e25c4781f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19a2744888d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5702e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1131a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15587a)) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1a433863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c234466891)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x108a0f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844f821) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x14224447889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xda1341680d)) (.fork (leaf 0x17e2dc53897) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa3144a855)) (.fork (leaf 0x13623c45883) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023f460881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de3446784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2b7)) (leaf 0x2023045e8a1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c69853)) (.fork (leaf 0x20220438861) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622bc54831) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61dc39853) (leaf 0x121892))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2644a893) (leaf 0x130830))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7a0d416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x11318d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x202384688a1)) (.fork (leaf 0x1b22644a889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10815f) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xce626b8b7a862307f418588631201024e0498b7685ef0c4417b41ad92fe06b44c2433796e62c843d543358dba07e2198c86d12fd0cbe0e88b6e86531f3c185431b91fa30f44804315943e28840fc430b921a241c0fe4301914e2af447c42ff8cba2da217ecb3116e50bee1ba837703b10be63308b6885ef0c2c0ec42f589fe1ec2179c127025207ea178c4e909d61e32177c36d06d20762176cb6907ca0bae04280e885cf0c3412d42e596d20f9404980e885c70dcc1b881d885ab0d1c1a681fa85a740e4824425784ae39da168c2571ce90b3e12b8e72859b095c73842bf84ae39ba115c22b1b110af61158d86857708ac6c242b98456360a15bc22b1b0108ee11d8d7a856b08ec6bc42b1847635da157c23b1ae90a9e11d8d72847f08fc6ae42a5847e356a151c23f1ab10a7e11f8d56851308fc6aa42798016353213bc24f19e909d61278cf284e7093c6784271849e33ba137c24119a5091e1238cc284db091c6604249849232d2129c249196508f66528253047a325a135c253192509a65b386e684cf2d8c365426596ce165a131cb630af109865b282e484bf2d84168425d90e2294a12dc3d30781096634b8699170d014e42a8a65147d013e029804f00a219e44178b6e823b04745b542579cd600047364251839a2dba125c08500f509165118a2503f1090e6658ccd012b17545b8809516ed08fe6a882071aa508ee6b78d7102fb05f43708b7282fb2dbc0be8b730dca2de211ccd5f17823582115cd7d043635fa113c61b16e9041e69e8d3b1a1e2eec68840f99a4a03e4693400b801634dc6928d27027a002c126824f1a6e041c6728cf51a0e002c12782411a6e041c69c8d1d1a3e343c6888d0319e6095c671413d99f22ee467d41079a4e349466d8baf19b9002e12c8107049e33dc1268ce9049633641238cc9027a08ac11c823b047e089c0059047208a3162005c00b18cd089e1138c74847f090c63f423b847e323211cc23b193908ae1158cac827b091465d4107849e093412082470492342c6868cf919f633d46728ce719b6337466a8cc3196a041c11e8239192a325c6488c85027a320a083cca5193e3284083825084b3093c12682411a42348c6878d1104aa341c67a8ce704af334c6658ba9199909566888d0f19f22ed467d425384a632040ff8c8284a708e464242518cd22daa127cceb043233b2126c2410496335a120c24d049e090411e8239194e32a46508c95192e324464281351905093e1248cb6849b091c662424b849609241228cb88497091c6634249995e000c6584247997a081465f424584560904655422b847608ac64d423b847e08ec645423f848608fc63e424384860914822904318ad09160058c648487089c6394241845608f464c422b847608ac644423b847e08ec63d423f847e0904821904118a909060058c62847f089c638423d845608e4643422b847608ac63c423b847608f4820903f18a508f60058c608477089c6374239845631dc11c823b207a40ec627423b8016317211cc22718d508ae1158239207e40f462842398016317a115cc6d044f2d94634400b96c2316a004c00917f2002a112c00917ee002a110c00917ea002a10fc00917e6002a10ec00917da002a003c00917b6002a002c005172e001a10dc005172a001a10cc0051726001a001c0051722001a000c001171e000a103c001171a000a102c0011716000a0ffc0011712000a0fecb6716c62e0a0fdcb6516c22e020fccb6316ce2dfa0eccb6116ca2df20e5c00b16ba00220e4cb530015071e59a800a838b2b4400541c393fa002a0e0c9fb001506d64428006835f21fc00341ad90f2001a0d5c845000506a64218002834b20fc00541a1907a002a0c9c701000d064637e8006831f1bec003418d8dee001a0c5c6f5000d06263798006830f1acc00141858c0a001a0c1c603000d0606300800682ff17fc003417b8bfa001a0bcc5fb000d05de2fb800682e717d400341718be6001a0b6c5b1000505ae2d5800682cf16a400341658b4a001a0afc5a3000d05662d0800682ab167c00341538b3a001a0a8c5650005053e2b08002829b157c001413d8aba000a09ac55b0005048600385590009047e00385570009045600385550009043e00385530009039600385510009038e003854f00090386001854d0001037e001854b0001037600185490001036e00185470001036600185430001035e29a800881a7145400440cf8a22002205cc50f001102de2018008816b0bfc00240b385f60012058c2f9000902be17b8004815b0bd400240ab85e60012054c2f10009029e1768004814b0ae4000409f856e000204ec2b50001026e15780088133064c0024091831a0012044c18b000901e60c4800480ef0614002407583060012039c181000901c60aa800080df0544000406d829e0002034c14d0001019e05b800480cb02d4002406381620012030c0a90009017e053800480bb0294002405b80ee000202cc073000101260378000808b01a4002404180ce0012019c065000900ae031800480530184002402780be0012012c05d0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x156e52b8b788ab3294c5bc455794b62de2297c2250a5d03b60768b688aab19645b445538cb62da22a8c7f316e909a60be826881430cfc5b280a085830004160421d843a2802118c23116e1055e1038156845f08bc5b8438987122dda1c5c38b16ed0e3e1c78b76871b0e345bb454f840a01ea073c0e716d103c60788b6881d303a45b440eb81d62da2077c0ef16d100b60ff802c83a7074c5b74437886e2de221fc43f16f110f621e8b78887710ec5bc419584360652251c21f0945073e0e78b6e837f06fc5b6406b800601aa2a6c1bb16d906f60de8b6c8567001c159422d845a2dc211bc23716e108d611a8b70846708cc5b8454b8e522db22a4c22516a9151e5798b7a8a8b00245ad454395d62dea2a0c78d16e114fe57a8b7a8a7b2bc45bd453b95da2dea08dc11b16d5135626a8b7a8a7319fc5b54537840a16ea293c68316d5112633c8b6a88871a045b542a38cf62daa139c67d16d509260048538827b110c2248b84807f00fc2bb8b6c81830a8c0608d451a8e34f469d8107027a03046a281071a7634f46a3868f1a4e34ac68a824919f2089c67d413d96d204bc6928d2b1a2a092467c80c719f5030629382731a4e349409e82731a4a14dc29380c10492345c67e82710976090c13682530a0209ac6478b9d192114de1398d250a4e2da46888d150182092209ecd0f1a2a04f412440c199f2030467d45359e561044796453396ea309c3f941b7836e2db2298c0cb01920762296cdbf0e7a3702280c501194509ce1398d2e89eb13d4806452b89ea402a293c2731a61090e1218cce897712ec66f452196e21eec3c8436d9fce2b047f4434f9db60d3c76e41d1840a0db40e8451d9c261efc70a451793d62daa28ac8cf119a2ac42ba8b6d007e2da2289c74103ee07f4288c00503f5143e72882551c9d143676d890f1db914163d58b728a070efc5d983c887eb2da40748bb101cd015e02b859316d507560ea8b6e87db0954410882316de2dac24c805504a10e960ba8b7310422dba19bc5c90b862ddc5b483d701d10aae1e683ed079109e65b985ed066d09d624a819b08ed09be5a6857a84ab2dd412a82ab10522dba12ac82d16d5093e1f983f516d609362f6867884830e945bd423f96da058c14881b684770e6c5bb42398e421c8c0fc422b8e3a1c540fc416382c61b1c5b640f9911a2a9446740f596e21e5460d8790801708e4281822b0476091c6b6823f04ea09bc0058241049a093c6a68d3b1a9e33e412a80f519f633e469e8d3b19963334066862b16d103d66698ce701f233ec67c8d3d1a76336c66e80f50cca2daa07cccf519c633cc6848d1d01f234ca137c26f1a0609e40838d1884eb09e408382751a3a34d40058d4e8a0713ac6ca42399b52369c2818d9704723662281c2471ad20ad415e82a589d6364a123c2a50a0609cc69a824704ea347a281cd4b04e634bc6928d271a9234f45de8d3a84e7091c68d8d1904aa092611e8cfe848f08f41378d04847b09cc2818505048e0924280823c8a0b090c668450389763382280c50116d6327c2c98ca08a03327c02b8ca089ff39740038e5e89fb3a5c0028e9889f73a944488ea687f313ec5b58f6507f23d9a27dcf6513f23d9a27bcfdf15663f7227ad00908d6401a276d029044a40aa13bd031001240ca13ac26f1a1209dc25d824d19c909be13a84ed048609ba276c4bb19c5090e6658ccd0486024c5b444eb9b161c945ba44d99d1221cc74544d196e61b7c41087b2897f05bc0ed81d4897b2dbc0ef8047065d12ee66d833f19b912de69d8d3d0d561a940fe41d1810e01ea0e6cb6f039a01d40e844b3937e0da2255cb7b15fe1d5457944a988d62b5c26e44a18f761ee4185449d8f262dc2248cb7316d6178433d81810f61111e7dd84471f79123e24487d106b112263ea87d9061512166148a9c88eb13645bd447396f62c7450b8aea88e3283c50881f888db1c3c5ba446b96222c045b884ed16f505ce5b5867d02e6119e34481fc88c721c44c444618cbe2da201cc2f303f600e4079445f913e22940fc445b817e2daa02bc59500ae2dba0d2c1c3034a07245c34459883610640ec445788f211ec5c2417396d619f40b9867888ab023c07444538d4e1aa45c3444194ce298c5308a6503fa1a843518b8688733eec5348fbc885f10fc5e28438885b224c0fc441f8c1e26ca20ecb7510461d9c3f94411934626740fe43918f922e1a017c02f07222dd2204ca1b143207e2203c895118d101618588c8880737146ed44018bc21ec20d5cc030d0506a60d481ab118d0fee5b781d7178a0cba1f5ca57187a296a1eec35911910f3e7f8821f1fe50e064388b1d07010ed61e18be7077d0ece77f8f1287633dcc10e8f748753404c1d443af97d2136a1d5c7b516e50886110901c8753088480d43a794c629845c343a589ba2f4c26943a394b22de21c8c70d16d90e16317863d0cfd0e0e4ea89bf07810e061ad897e86f713a426c437796de12541974369918e31044624367933e2e1a110d017044240621afc35f16d50d963b8876f03f10d6e4a1835a86c72dac31b86490cfd0d8659f8b5a86bf19e4608867a86bb1db43b581f886a726fc1a9435b928207e20ebc1d716dd0d66484890b170d0d5e0c181fc86ab21a447c435393aa2ddc1b583c086a323ec62088f886831d9c5bd433f8be22dca19dc70d16d9) (ReplayFast.packedGroup 6 0x5ac60284608d6b170c29b46b396e61b4c3dc85708d63064c0c685708d5f15bc34484608bc72dac34385e30a711ab627484d48d5315cc55888c68d4f17a429b46a596e61b7c2f68b2b0a09059e0b581670aa505ee2a0817b09391a8632b86608cb7196c5b94699818603140ec469795722a7c54e46838186031430846818dae15c233fcac30a8919f655c85f995422a72075cb69006e051c07541c7838e2e1a0a5c30b0f8a17e20a4c14b02922e1233dcc230aa119e610182010bfd19de38b871303f10fae1f58b788ceb1c2c38381f88cdb00c422a4417944e2dec20b8a1d16f119960ae817502ad05de0bb81810a71198e0fe830b10ca240a330ca431482215436181fc835f29040d78a3a8ad31b0c2b4465f940e28240fc465d909a158a32dc5e10f7619661d58c1f0acd195e5328a6703f9193e04a8b688c832db40ef803b037111565b4829108a918fe16382c08c6f00c40628199005918be5bd84e9040611d2315cb7709d2021c1c34629903a1fd42a8461b853a1542308c41508260762304c1bf0c0f076c0ef81fa885f10bc5bc4605852a1072301cb6d052205740db46018c3a14da1f4c3e916ed17fe18e831f03b117f65fe8b69007e2704074808f16ed17ee5098a1503f117e61ac87c1061517de50988690ac517d63828b7481e32da40788ba701d517ce5b48141011603b22f8cfbf06c117be7ca8fb08bb33e547d542cd9f0e3d6c16645a59e623d122cacf071e41164e7838f1a8b1f3b8477b458b84da3b2a2c2ceb71d9513fe75b8ed089f713fc27d45839c3238ba2c0ce191c69136e26d8e028aff37b4701457b9bda382225dc4bb1bb50a261448db68af336746db4529851236c2289cd9d1b61143e2808fc10b2a3ea2280c3f90b2a3eb21fcc3f90a02164c7c443f987f23e5a280c4fd059a163c7ae44fd89b2162c7a344d989b2161479944d989b2160c78e44d989b2160478444d9857e15ec77c42bf855e143c77142af84da13f4766426d89b209b415782bf1d01136626c8eb884db13dc13685791c8d13de27685011c6113b627584f71c3513ae26d84ed1c09136e26d84eb1bdd136e25d84db1bb912ee15b84bb1b8d0ade14482b71b65092e102801305c6092a144c2a70512367a1fec9f507f9142639f81f10a2513d656786ce893f2b3c2bf4453969e1bb2156cb4d0e9d028e15680a285b3127c16c44418a521422174c52905d108f611e85a484a708f4695825308a6350a153c23d054e110469643cf879e13d22d0c3cf0b4116762ce85a08baf3ee47e645d59f6e3f322e9cfb91f9517467db8fca8b9f3e3c7d145cb9f1e3e822e4cf5105a1171e7948f3e8b8b3c9c79f45c19e523cf22ddcf271e7916e677f8f148b6f3b5c77645b59db23bb22d9ced91ddd16c615d8ec284af38ec12b45af9c7a095a2d6ce0f1c4916ae7088e268b53378c6fc400b8016374a2d3c00b1ba1169669582a6847b169411e8d008b4b33f468b4277a04209da15ed01f04ed0ad68109024854b407c81240c1818236ea135c0c11b71002e060800b1b79091e1358da08183169415282bd056a03041238d6a8b4b09ac6d245a384d6368a13bd02304ed088680a822089eb401427a45a1a00613d2295d0010a55167e7ff852a879f3f6c1e7459d9fb20f3a1c2cfd70709166e7ea838486c33f4c1b045979fa20d822cacf9307f3164c7c242d19ec60b42167cf61059d0ec67af83b107f23db21d8c3b11ef5164e2c785931eb20fe47b4459387623dda2c7cf430b173cbc2c2cf190b073c142c0cef50af73b7c287cec909fb136475a42bb9d0e0aea15cce8505710ac674182b089f739fc15744d9857e13ec27e8e7d09b23a3227ec4fd1d3513ee27d8ea884af393412b429f9c960a7a138ce4904e113fe722826c857f15e415f84ff1c86143c72944ff89fe39822bcce2d0a03385c27bce0109db37ac275cdd909b7370c25dcdaf056f0a246cd42a79a82094a144c45309760adc1538d631a7e0a2225dc4eb1b19114e694844199fa344a121cc9104850b4e647824284ef0b4c13b84ed205d09de13b903685a70b4c22084ed2059110613b9034879f0f3c7f784f71fc90f3e1e78ff8870b0e147f684f71fc50e161e78ff686c30d847f584f71fc10d861e78ff485a30b441fc8f7085a30ec47bf42cf859e0fe47b742cf87623df2166c2cd07f23daa166c3b11ef10aee15d82cd09b23a52166c4fd1d450aee27d8eb085730ae415d84d91d250aee27e8ea0857313ec75742b185620ae426c8e90857313f474f42b189f63ab2157c2af0562136474742b189fa3a72157c4fb1d55095e12b82af0a1e396a157c4ff1cd10a7e168829f0a1e396214fc4ff1ccd09c616782710a1e395a138c4ff1cc909b6166826d0a1e3952136c4ff1cc509ae13582bb0182359c158426b89d63642129c25305720abc14f8d6484a713ac6c7424384e212ec121826d04a609ac28041638d92058c5b84225844a2cdc5aa407b840a020c03d41bb94c2298c22984408247279c4fa89f308b60f1a004c00906c100ce1c28b6a804f2dac0198027024506e65b681b9177e06ea26bcb7b09b62fac26b457789b62dea269c4d316f5137626e8b7a886b10d45bc45718f662dca2b6c7af16e515a63c78b708acf1ec45b945658f5a2dca1c3c38716ed158e00088468ac3087c56a455f94aa2de22aeca5d16f1))) (q (ReplayFast.packedGroup 6 0x2da41eb8b69018a19b243acb730f061c240d6486f927224f40fc485f927a0fb62f5853686e30e941f6430386e20b1c181876a827b04ac096813d05e521767118dfd1c0d216632b855690af1d1c38581fc8f9b11345c241f59c261f3470a41f383e607d45c24853817602f40ec48519e723f1c7a68fb3059e213e3eb8f9c9097125412848478ffe2abc2a44845811e2dda421c08f071521065bc848d086920fe5bc848d0879113e2278a6916f120f6313862503f120ee19f897e907327041c5483782c628e241ac76716422bda419cb77071e2e9c1c4473f96ee0f941c5808f0e7d193e41185048127024c32741b796da11f40db482d8922000c0fd41b7807a06da414c86d0ac5207e57f8af683ab2dbc0e98ba103a9206e5b8815d052208ba405c8930cb9118e4f38462901327041c34805940a2c7457b47f7940a1fda0ebc5330aa209540eb4801811a0e2a02fc11d00be046a173c52305cd1fde58e835b15ed187e2868ee483ef187c35341f19b7e37040f881f703f5119e34384668fe72dac1398c0b088502261178089046518be095812d170915de5bd8577083618bc22c457796f613a42bb84dd04020b8a317c2e30c5d1fbe08382a70f1e34923f3c2ef0dc91b362748386887f2dbc0b781db03a501d65bc8435087e01d436647e38bf619723f0c9c913a62e1a367c2d31f6a175c3d786ce848f0db46d68b6f16da366438e82471b6a37223efc2d30d9d140637b86d104861bec1b685008b931bdc2e442cd8da21bdc16645f185a617c22cbc2d30b2d0fe61b686d10dee090c37d83f91f610ec637b83b08b470db42d144fb8df613ea136c36d0df6090c1368ed085631bec15844ed86da090c2768e3485731bec15c45b18df616c2135c36d04d51f761b682468513090c1b6828881830db406042af86da1bec12182ae8b17090c1b686fb0b15136e1b6824309b513ae1b6824309d50afe121836d0df60afc77b452984860db429444f786da090c27b47db84860db42768e2e89770db412184ba856f0db412182b6854f0db412182a6820f0db412181068b53002c2d4459d85a616721e7c2d3079d168616985a0870b0b4c1c2459b85a6166a2e7c6d10b9d172e36885ca859f1bdc16742d18dee3d4c16847d98da23e2a3ebc6d11f191f56309861703f11f4e4e985488fa3184c30b82448f9f1c645ba47cd8fb61f5c0fe47cb96e21d443e2c7bb01e91f065bc81fd0cae21941d140ef81de2e6407647bf891a05d412847bd815e07ea3dbc1cf1796075a3dace13050e3852184c309061e07623d9cb7b0ece2c842a147b19a7a1a3c69d47af9f8e3f2421c8fa71f5d1eb67dd84911f790d2e121836d056e100c25d852d1b590d261a4834b17091eae4f389b28f532da401e83e508a91e9e1a78ecf1d663aea3d2c2210b3e0ea43ca47a38aca30b4282423d90461d9411e47a19112223c0fc479f8a4a2dec5a38b748f3b29a42288b788f372a9454e479390061fec5b48773811e2dc22d3c9f513ce0ed2005c36d0b4e1dcc6d5873b0f26002a3b9c26b00151cee38e8d968da33e0420b8f8286db357c0b18d6085a70db45bc8fe90da21dca121c2430e762da42ba82d28def3d5c7aa86f70f3327545b44795a04e09da3c9c24701811e462458434892329dc53a81fc866b2dac5b985e1092214142c683348937126c2468a9c8f1f34f40978d3a8f1b0f5c1e5446188c22dca3c5cb45141a2bda3c3cb21166213723c2c03100591e0e29c81550891025604a838c8d5f2da4344856f0d5e30142a946bb96e6178435d477d8d161a345c346af8d5e2da23bdc49d180a15a23bccb6b03fa161c0b9422b84562dba3bbcb6b0d0e178429c4775891a11da3b9cac516dd15a65b887b90ad112765b887b90d8612723b7c87114bd089655482248edb2b142c888f88ed70b841604761806a00b23afc0b5074207ea1afcb6b0bda0d7a349c86b03f11a463498691170d1b8e18586e303f91d76185875583fa21544674009963600223a7c5ed12fd05c60bc817105451d267d78fc283df36fc0f78dc08e8f384c3e38e148e8b14b46d6851288033c2c78f8f3484a72dcc18584a1080108f62f38504820f08f408382528e8701241c3473f95fe2dc239ec03f0ae603a239dc2d3007e090a394cebb1d9d1c9e6df87451b811c967dd8a771f7900a6076802901d11c766df81e31b811c5e2f481f88e2b3e647d747119bd237c2387c561170d1c2e70987cb1c291c262b3818b0a09002656180088e0b126c5b7470386320c4c0ec47019462150237fc8fd187623fa37ec58711f91be637c81f88df739e442d8e7a8df300040ec46f79eaa0fa47ab46f18f6e1bc2340cb730f721a0237acd3d1a761bce0a0814703f506460c8849c8de31ef45c346ef9e463ce203ec07d0a9d1bb62f581f88dd30fcc5b5405180a218da0b2c16502a60a8a373c30b03fa218c48146e587ae0f02371c85511951b867d98fc68db70fcc28146d990e22af448146d5847607ea368cfe709363fa2367c59d0b3608842cf82a507520af2366c13d03f51b2e434884d141e158a364c7bb03f91b1e1e28be107811b066f88e068d7b162456288fc86af17945b941ad96d617b44c281ad06ae14e235dc7bb0acd1ae618581fd10aa03e235bc86303f911863dd85e50acd05ae5b589f316d617b42c8844882cf2da42b788c902ce) (q (ReplayFast.packedGroup 6 0xd2e4af8951069514064b587de86c3257c4a889690fae1402169c96912be25443eb82d306da1b4437b86fb0486143c1b043f992d2257c4a887d707f1163e4b4858e84db257c4a887d704d913b64a8895f09d916e64b485b8876725a41d9428992a20a222c5c95112be162a26dc95112be136a275c95112be13aa294c9510a5113de4a8895f09ed1f6e4a8895f0fb512ee4a8895f09750ade4a882b6820f2544083440392be100a2d4c95f0b51002e4af800b1bc637ea110c96b04410ea64b583a8933f25a477d499992be37824cbc95f1bbd26564b48efc93271dc411c499190ca198c60188fe931f2dac4118467035706ac29c498d93e6161c373498786161bfa247cb791656280c194c8710ab9010e247832906b100b6021802c92fb0f045db83c88d931ee43644977818e154201ac03512590efe29883be857f2dac30689f30bc61de2157c95f12d22544157858f12da0afa3d2c96b0b421e924bac921043212424b9c71916dd25c670f8de90afd1dce57f877316ed16062c082708083019402080b292df28343cd496d910a3b1a4b5d00f053a40424b4cef116ee0dbc779485d9c1a21724b3c2550aa125965bd8b47142e151a4b1c2ff17fa0be2374c0c70c1a1ba41da4191832606424b0c287050607ea38fc71f033a2dba4afcdd51bae1da65ba876916e50e3e7d78f35071d25761ed89529147213c7d9489d913a228c0fc495b8b0613ea4acc5930b49255e1e38be3078925561f980bf0785254e1f980bf078d158e0fc886f0ac51fbe4df89d507910a9e4a882a70fdd254667c80c719f5253e3828ed2929b0f5c05f83c49137225444d81f88eaf1d5c3ac81f892970b5413e8348854f0a9c08387b11a4d155e1d18c3f0aad25260b18a3a8d4b2dcc41786a4928f2da40948926876309c470e8e32871f22947cc4063870e018c1c742bb8fae0ec41b686fb048613647a542718fae09c214fc7d70575095e3eb85ab1c1a095c71085b11c6e16dc14f83b30e0a16ec76985c91dd2174477e88ab0fbd13ee3eb84fa927f1f5c14f45af8fae16ba49bc7d704ad0abe3eb82ae8b171f5c2c542bf8fae0afa49acaf90ef924ce30789bf136524c61f28b76925f285c55e8a9c925b032c026802c9257138427288ba92531394297492796d200dc0784925917e06bc0c981fc92472dec5a4893b0a851c46710885d0a3a1c42490c44f0f3a07ea3a5cdbf0e96370248ccedb12323b7248fcf911f3120b63ce882c82d705ac4178b6a89cf139c297455f96f21564624855e923b00140fe482d889e20b248dc5e908911e463c88b78922f05f44204913802e004417d491184722dd247ec625047123ee5bd89450a851f5e72082951c7d03063eb80c111ea36d2060c0c11b9923d66df8dc11b5a2f3c6d5429985322af45bc48e98a46238e1b586e491b711ac1c548d98d2a1a6c0fe48d78bda21d21c6c5ed0f0502a605380a9071902c605a80b1071920e64e0883911a702bc1c342eb96d2076434c82ea85bb0b7416048d18ea22dca466cb6907ca00f41fa48c590a6092a45fca3d186e290245ec61d0c4207e245dc1e103ba2e1245ac9f513ce0f22455cf0f1f8e3c8c7d98f39111e213a408cd990af22db46e48dcb0e3a36ac28946a9860a1aa2407cb270a892036411860d0a710cc64a0833086cf26641b347e3811e08ba354c3d307910d7e42686a8846f2dac4f9835e846b08d45d582368b9f384c1418e148b972ddc1c68bab071d16ae2d58e0b1bf905e62a981790aa90b4616885ce85630b442e5427184e20ac2135c26b1b991f5e0608dce8b9f1f5c2e747d98fae3e7a27ec3b11e623d2a15dc2cd0df6090c1b684fc85730ae437d82bb1d891f3615c8ec08e0b0ae475f43b187621f62167cf4f059d0a765988b7285332b34382429585320a545b8880f053a2da214ccb6d101a2dc414c881116d11efe06f87e284bb09745bc473f88d61cfa3bdc1a30f7d1b2e3bd8b7085930b1c1648aa5119d1a2e44a86ca84e7183440e868b04e518a63148b748bef25042fb4665832e1992125c00d049502f602680bc8607104c18141f7927a07da3dbcfbb1f7a111c3e647538f6e2dba2eec7530b7e177429b423d847a2dca004c9f1001119ee33d8b748bb71d642ed85bf0c0115e62d185788f471e8c5b948a9915622a40fc453f963a14fa207cb210a791036206840f03b122be5bd845909a922b62b788cc911f3d34167476d890214ba115cb6f0eda21a4115422787e60f2a063c0c7044e2da22e4c5c90b9502f605e81990f091e5615b84bb08061c746d54061911e2dda02ec05d00c208ca12fc85b04bd17be7c885ef1f92168411087950752167c1c28fc31f8a10e47d385d8914f3cd4452c7d91e920ec244fca6f1f792266031806704651d8e3b2876303f1223e79583a11e5904ce010801f1a7a34ec37a813316d21ec45b547af9f223e647da85d70b3a08843ca83a90b3e1ebc2cd488790462daa442cedb17ca3b722d2c5a5059910b644c842c91072dd440c87f90aa10c064388300837b2db40df8b9f037922062b38c1d0ad91ad63a985eb0d69097655e825c8c2b18542e1875310bd03be0778b68816702cc0fd487f9e561d7c796487d96e637f428e8e071c391fbe5b48d110fdd21ee7e3859a897f12fc5b7487996d200f414880e6886b0dac27484de815710d4055843c90ef) (ReplayFast.packedGroup 6 0x2892092c62f170a0a8409246598cb22dca56bc5ed0acd1de65b588230ef12b5644c81fa8da30d643684ad38ade154a568cee90b71155e2ab8b6a945322345144acf92b61474462427986ba061c13c4acd918a136c28e895a8b1f3b1c286858e8a131c2c3da850895970f6c4be4ac78faa2892560c0bf0dc90f461e883ef078921f66f8887c94f70bbc53d437586260dd242bc85700061f7a4c2c5e107550ad615a82769307261461d89828d672dcc41087510d65155e4f98556943f179c2244139827234f22c0c581143e09c20b5c0c7017e05aa55fc30b0cc6161c18d4ab58e8e12da113c0bf044d24a63e68ed28da70a6c49446b396e61b4c3dc86b28cef19dc5b7458986161b9c2c486fe955b0e9c5c38aad147d2aae60783aa8cbf197c40581f8955314c4113423184622dc22b4c49d0ad20a5404983f48f2f1d44364879686532de458e8328854b0a9415e486596f21b7c2af412196f2219409046b38756303c3594aa190fa26a246ccd3d11b234ea54fc6ad17de0dea548cbef09a92a3618282269517041c2894a879da62a0e774893e94ff3c5c2c94a7d86d629ee1e9897c86f70dac1bd4a79807a0f6c0744a7789d2023c1194a6f9a7a052469d482f96d6164441782368b2f3e6c7d78fc90b360f3c15a82770752165c7e28a6b9f221762534ceb31295157e5bc8b2b10e2157a4cccb290a89252e27f850d13fd23166f48dfd09f519fe594867e89c713cc27184d68693252c13d83488a1314246df438f871e3f0a416cfbb105a3ef23b5cb210f15143e3ec850e86eb0dd43b545278a4e2daa2d7c013002a231215cc5af057124de49b82b88b6316bc2d84995926e16c215ac22105690a9611082a48b7326542dc4997932a3c4249fc9951e1d09ae1358998818303044cc469f9c7224fa34ecdcb132d071e34f86950d361a740e38660932326445ba43d987b22dd2512ca2516e91ba630c86e8901b20345b547bf81b61efa409c2951025291e5238b74816712040594a27944e2dd24b1c96316d1259e06389668ef71dec5b7427384e62daa130c87304c1099e0b1826694bb00dc09481df008e01aa52cca5916e1296e1b5894c94b3080c041822e8f8334f469d87c10de9295e1b583d70d8d193e05f8887144d0b6e5b985ed0c9d0b0616d82c0823b0bcc08e4035861e00d236ecb790dba1e52301cb6d032e180a52acb6b10460afa529c0c900ff025c03f47db8332065c0ec44fb8fb613ea4aec30507b625745f58954806b066401a4a51900e1fe41d349a78b923ce44d34a4f9c5226a251ece1d0b0122ae1b58a3c904f3c5c78f422b96de2dac413822a90cf17447748501132a22aa428cf1710a113b60b1822e84b70dac12d427189da09c23bbc9e70db1155e5b585ed16f22cac3bb85390f06195c2ab855d0dae219c23347d7829e07e20b9cb6b08ce1f5c0b946e18ba21b82524c4030af51aa61b586a8883f2d1444b89eb083d091e1238996902320444cb499f9dce267a505caa50e421c8c44d8a0a948f183441183d8948b189445442af96de36b438e82ae947b0f4c1e34a2d83c629bc2b0476186121d82200c88f1dca0b4420084d8826f34f409b8d3a945328343cd481d903a289a4c8c619144904e669d81391321289e6158550944b30ac1ec4a218cb61a040fe4a1f8a3a37fa2c1c58309f51f0600288d882430484087811f0f8110064cf84011149012602480e892331f647d9426580ae09922c1c52b0b051b3e76d8edd12321b3a3f9c5870fe528767d982cf109d286e5b78dad0e3a13aa4fecd9916da2dbc6d6871d13f9187e30f899e94333b3c4ff4a15882e1e6a509cb4705322834446879a941711c44f64a09914e1362490ce37127d139e7dd89211f790f663a887fd0aa102ce28c83d909cd011602280b2940337244cb45098a1237024ffcee5133d27f6289840293f7080410181d893f305840df49f7807e00f446349ed98562a724f2cc2b12e92586446896093c7181c0de49dd9dd216ec4ca85c91e1e21462e88f2310a108c61188bbf046527462018df2939f181c0dc452b880615fa293c5e10a4d0ea629583a8939b3b944cf8f0a9397195c1d149c78fbe001442b49719be625c2428c8510a01271638c8b749377001425b49a5909e3ff44d249719bfa21f4703897093733c7c45349a99c6609c203fc07f0a9d269e44785d1109e26967d98fc70b361e924c8c13b170925d6501879a89cf0a4c27344f789ee13ea4b5c5d1109e1b86370850092d315bc464496194062af4615879a89133eec4ba8fbc80871224021491b8b1e164a115cb6b16de08ac2c889f31235163e2c2858e92bf2dac4f985ed0a7125463868b7490cb307c432491f9c52256a3cac79516f12456100815c8a8b27dc2a24865821e047c1f547798eee1de2293c11f022a119c2938c030eed1f7e70989611c291f5e606852687d72de432b855d07d621943d7c6d703f908ae22f822a82bb05740ab479596560972356cb7b06d61ab237dc21903f908ae4f9822a805f26440fe402d805e00b22c5c58b0b1d1bde36483aa8da323fc60189028d9f24540fe45ef940609722cfc59f075113664b587d9123e1b3a1b6c95f12a21e52166c96b0bdd0aee4b4895f12a20aea14fc96912a2257c14f424392d225444af87d7059a1bec121836d09b23d1212bc96912d6095a287c96b0f5d)))) (q (q (ReplayFast.packedGroup 6 0x2e965d28b74974f0c5c5994ba581b6036411c4a9196f62a4423a478b88d61e2a5c7c17d0a092d5e33a8b6c96a309f40984b3386d62c6a597c0570b2210fa4ebcb6905e62d440fd48018b86258a3bac801119d14ce5bd835b08e50db60cd877486970d2c1b68b6c88db14cc2a88b6f04aa0154128846d033a2db246cc11f022a1e3c46c8b6a8e9b1c2c5b9426b84d636fc06087dd1b32365c5e68dc083c72dbc5b681e30e99141e5b48b7707ae275a1bfcb7916e62cbc283426396d200fc131437d86fe0df2596cb8f16d1160650782388ad3160413840f78d9615a2013c0f7004d12ee25d8b2c961f12ec5ab4b0184722dd2563cac716e9047606f811c8ed724ec3b5464f818e193a22dc9e708b51f0e06c82388397072c3e1484190822de20f7c20303dd281e5038b0e94ef281c414422593a608923a2c2c716651b4e53b8b70832706340c9424d849a2daa183c3070e890f9e1f386d286f70dec5bd4a9f953e2dea555c71916e9151e38c8b7489c7138c5bd43af96f60ebc269453b96f6151c623853a910322045b9407d817601f24cccb73155615c2338c2550ce10c665808b6a80a30c640284831906226621bac41306e91b5636a8f2a8a7f14fc5bd4ab78e4613a45b882390eae170c178490f8a460c3453e45f9803a00640f445df956e17e22dec03f01d1128e48784a2895316f42ef42fd85fa12a25c8cb9116ed2e8e3868b748e9f2cac3a74935843614d2276cafb12690df642d837d09da28ea5d0cb7b13f61ab25cfc5ff11d12e764a1894104722dd25cdca0d16bd1f5e0c387d697330f541e688ba88b727d44f9845b12ad1b5679680610da92e5e0da8980972b1d6c57f854697270a440794b91858e0e1a290c52116e12c46025832e80bf2dac1f9805500bd14be5b7819b03b22c4402681b307f5146e28d852e804f049c07f8105020203f401348d391a60e2a5c7cb7707ae02145c580ef071601943de4987958a261a5c6c0b1015210ea5c5cb7707ae02141c34b89861622344b486b88d5f1abc0fe4add858a0b72400cbfd11950e765bb84ef073a2002290c5cd0a41269e5bb84e906d60e1a159cadd16e904c61508131056502d605a8f911e56269a399c3f30e652e0e14281cf9792073a17fc7fd0aa60bfc2b785cd0cad2e060638619078d254e1eb8952881f103c5bd4449818e18643d4412f889204bc3424315862a20425bfcb7b169224ec207c40f189a1eca5becaf116e92d9e5b986f10ea219625b2cf250b8e17242e8859d056a167c2cd8b639f8e3ecc427888f16c3209c79d4b5f88d613a42a34b5d954a121238dc71b16e907365b480ed01520bca013c1cd065e009c0fd4b5b933626845c344039f4e1f647d9840296b30bf459084d2905321344144ab5959a2ad44ad424384863c0a161c2c305b917c62ec85f096af2cb44d4435593ce0d523c9cf371149150604987930a81207e3ad881e8b97216c2e54b5596de07ec303807703a91f8e5b882910fc515365b7860703f605bc0ea407980f215325a9cb6903b6181c1798b51811603ba2a0c08f0a8107ce0f9806a80fb025c03e4b4f810a03ba5a6c0ab03f52d0612a861a967f2bfc49d88048feb2dd43fa88190aa11e8e0e9817d07c32dcc41187a28323181c0ea417b82f606440fe413f96d2022c1f0813f01cd0c562d18b6f1b5a36d418a4b379be22dcc706871090cb2de45648864966b279c450887111f12cce42d8aa506d12cc64fa89eb0789026e02b859101352cb615385a31b6a28044b84b279f8e2c8e2cd87a496370f5c113477d96d61df440648ad921a22b22c0c4eb0b012c5e6ff84fa96270fdc1f788ba962307642ff892c943b2dac693878f0a511f0e3e1814a8b1f3acc2c747a58b421e942cf8af10549285679a8a1c8bbf177c29b4799881628521efc3df0f312c3e435865c9083102c42041f18e1a06745b641ef801a0b8c043854e83d336fc6e081f116da14b45b781ef03d119c619f8671023501e6039807903a92c364468abd1619107e4df893b083d248e5bd8b1d124508964038afb04492c3643889f311f123ee1b588fa96130c5c37448cd96d2023c14888cc88073e6c1664271854e168c6da8a010a26100c4b88de904e237f22f1c9f507e6178a535cfa71f363ebc7e485a1054a167c1c28a6b1f8929e64ea897c8db7148c36d407f83b227ec429807e87bb22341ee409b81360942142c255050906b64f581ac86932da41488a78868f0d1c1a6834884930aa412446b185be0d1c1a241ad8f0606b20c9c19315561ac2582c69907810d2614083488a2f015428b4b0396e61d8c16d409b8136074a580c443182a0a8a207cb7b0ece103a0f4c1e903f51cce29883c681230244116428582fa1ccc1284281850a0a040fd46658402199218ac3150e7628022b2c5650ada30c45b9489f913e3eea03dc20300f51b6e18b86da95fb2d2c45489b2922f21cc48b4145828a01aa57ac05700aa11223a2c47d04e90c562bc8a010e8a1a72126c8230499047618a8828815b2dac0e6811c814f029c0568344877f0fcc1df4af380aa0fcc487834483d7283441a41e583ca07ac0fd4af18a4a2d1c5bd4aef9c3a1a7a576c26d13fd2bae486848895d3041c1538d27148e34421d1c55d183e0e8a543c705150d065613d819495cf2a9444689ec95c32de4501812095bf1a3c0794add8c1a) (q (ReplayFast.packedGroup 6 0xdde02a8376926b066c011801f003612342a6415d88360572259c57509651f1e06d80d916ad09463e38b7283e700ec0f941cf839e0942492c41b083214c2425c89116b920464278b268ebb0f94551412982521d1e01b80f28e632c8456b470b96de36ac2968c0a8de32cdc4904407954a213420346a5912a29da1d1c3a316f119965b88b0b0939194e0cd884a8c571bc4600867e831f24940c78ab31485173e3fc8807170d16d649a86d48b672f64795437396ee0dcc3154513882a1992161c3d71609082e2d985b512da3b4a104c7031665007600e8d25020e20444b889fd0e322dd201cce211c1637f200ec01d1a4e041c4088971138a27f200ec01d1a220a9c408897113fa1c645ba401d80722de45b6820b16de2dd400e819b12c100765b98b75104618343b482c30416091c4b889fd054e343c5b98b75104618345b78e291bfa26a41598de91be2381c70e8747041200740028c0d08ce161c34242c396e21ff4513420996da0a443ef80370411082e01c87690d4a2de20e5c2a70a2501361b589268073072c6078b711bd230446078b711c5226a40e581071a4e2dcc5ba8823054e34443068dfd1bd2343c02687691092195432586530e622dcc5ba8b6d0522080c1008e130e8e1c2c2e787b5041600e405e8972807302fc0ec82fb0eba0f6c16180388e6338747038df1048e16444f98730982338a44d481071a4e0a9c6888b750c1a37f45b98d0f040608043b48309109219543298c11048e37c47038e1d0e8e1c2c3ae4c11854e343c68881071a4e2dcc3b48b750c1a212432588230b221a162f689f30d091d764468aa50eb9303e5b981cb054e34440838d270ed2303c5ba860d1091303e0e582a71a221ff45ba4bf385ea09021c8c7690a4a15420e5c81116ea25c438c89fc8297242c48481cb0722052a5e7c2fd093901c63dc84a100e12efe3a3870b0995293e30c83d88ebb0c2c46447318bda1a12395cd990fba1caa37bc29d17e5132e185807192d21d72026cb6d082e01c426184cb0e6200345278b6f048e06644b88b7513fa041c1538d271a4a3444687804d017a22445e78bbf0bfe27cc57386f716e617b4306876910461a143258a268def0a6455287690b0e19cc33788dd0eea21545bb894d023212f41288c0d02fa1bdc5b94bbf8e62293c1238b7512e227f40838d27054e34440ff8721169621bc5df4bcf96da2dbc05e800d0611299642a8a65105514565e78514949f1c645ba48ad915a24342b78bce90fb213441547318e622dd40838d270ed2293c205841916f221f43528246949f293c209896116f11cc6408897116ea1c644fe472b8e621cac6d58dc1181530365b88de91be238a45b98dfd1c0e26a44e38e1c949f21f45ba8719048d18262ff850284132db470987b50412182243eca4f13f621f2605cdb51401287e5b588bd143e07e2604caa5158a27b2603c3db16093016714892092e325c471489a8924728144914c01904a1bc2493c70312a504be5b4812f01d921861478143124d21265ba8823144d158e43088490ac52ffe7058e2094db29b45388b8697f704dc4e34bf996322ca40d24bd79d8e143450c46fb8e961bea59cc5bb1e4602d23e9c80716721f4a138cdad16de2db46cc8270947f119c5eb44ab963e12aa214c46b0ee60e1a213c42708510e8e32b83a286f72a9452086c516ee0dec5b84837912e25d20b1c163106e313451f455b8ab62de25fbc29d02fa08f25fac29d12fd0c6e2c3831a8a7f14fc5bd4bd78ffa2f5a5f9c17d05b52fc60fc8bed909a1dd25f4c94b1e152f9e4db8b8697cb2d1c5bd4be382be240a0d6cb6b104617b40d641eb968e07aa5f0c7fd0f952f7e5b988230bda1c222adc6d716f2299c501855a97bb2dbc02a8bb796de05d424c82508edb051c07342c589e21db2160c2c5058110b60fc842d176d2f6e79583971e592ace42a81fc954f2acc553864095472ddc04784e9172115265a48aa3100e270c57d8548964b015c14c873904a120ae5218c1b147d1516592882b1576151229dc53b16f52f665ad8f2c84e31c741384bd78b9a258a2aac5c30aa92c464a186a68283050404580e6901b2dbc0ef8b1088972dcc3b382da888b2dac4fa85ed10190a0644788a504fb0b44287413d827a1114225862e84f70a0413e828104f6120a13ec48304fa07ea5eacb751286250411c4bd18e1a2dd25e7cc3711912f366f38b711c0e15ec6ff8bcb95d227f2593cfb30ba62c9a0e2c8f9038a240234ac6950d361b8a5e4c9f513de255a39ecb6b13e60932129c3d70e79034606880cd070d00be32d868104a600ba5e3c70d16e92f165b585ed13d6208c31185388df71c9c37d81e887470e8c5bc487d96e2379c43e4bc383f221a42b1453b941a14ea5e0c53500061b525dfc9ef111624ca5dacbb516f52ef61ad8834977711841854bb9853a2c841d74701945e1c025dbc86f14ed010e5b880f500862c2c55787d2976b17ec29dcaff0a752ece23086e6812f0f5c4eb40818102025c2a74bb195722b0c3784493863e02f217bc47d05ee0db2241c48309262e125d7c3ef079a255a3e5cb710b9a1f2a18dc90d06352eb620d82fa8dfb243437e4b638d8a2a9c0d745019e163c942e385c90ba22d8c2804bab81b6036411c44298852094229fcb1d0a7e30bc2a14a5f8616195c36b8a5e9753229453fca7f1e6d) (ReplayFast.packedGroup 6 0x2dc2611cb7b13f62a7a610c1f910de21b44054c1f812619441f44b3f96922cfa60ec86b12821d3a51fca3f16d11d3e4f9874e880b05e420247a1937e1a8a070c0df01c21e8444044ff9d7a13fa60dc8ff0877054c4654437959a163a1c6cb79086e2fbc21d409990460e32048c0990121146e235851a8d63126402a83f30d610b760ec82ef05b9220642685f68e37069c38d8b6e8adb159c44083c30ad92b2e1868aca88fb38a4490447788fa11da60ccb7b06b6103a3d9cb7b12821eca40ecad111ea16e23fcc60d0ff2207260bcb7711762e6460ac39507151c2e153870b1b31304e27f894b127e3c2c6094ad79b562b5a609cfa716c93046541893f11eb25b4767456585222db43868b74850b159c142856491cb2da41eb8454919f239446f88ce854f0a9c500869d11ea072a607c71916e90516303814503f5143e7c88f230b8e17247d38f1f16c22d944478fbb1f7a1c94287879d1785073e0e78b6e97c7379c5f18b70981b29245f1c3b1135214746ff852a97b32dac07480f30c1a1a3c0d5447588d62bfc23a4253811e094a5e5c95b03d214aa5e4ca4913522d3a5e1c8a517823cd25d5cb6b1a4a1ec42944b9594021cec08349df93be26d44d94b838a561cec2bf43f581160fd228bc51715e92d7623688870aa12d5e0e5852a969f37f4295450596e62084282465d8f42197259fcb750c461072598ce0715dd012602d8048820f041c500869d11ea2a2a56bc9751b6a1a743858d9915151eae61587aa8a5b15e44e88d990a5a2b5c6cb4b2792ea168c58bcd270f163442378c5a90de12b3e2bd889d0b5622cc5674b0587b62ddc047825b064a269a038c7bb00e10a264ba8288927f3bac49f49979dd6265a2dcceeb0b711f36774899684171f341054ae98f9a3b52382c705041529de3828ed48d3f387c34f49a99c3e26a2135c26b1be925c61358df6801709ac00540c1818237d244ec0c11bed15ee060800a86970d2c2bd457f869615fa2bcc34b1be50a9e15385788b470a9c2d14107820e15e217fc2ff16d1158e2b181f88e8300543a0484b93ea25c22b4c89d178512ee25d8568881b116420645af939216ba0abc1a302ad194e18b884a86ef194c5b7422786ee2dba0cfc305044d05760cf815c949f293c5ba492392462dea503cb9516f511161f98444908f2c2c42341ab83562daa49ac93516dd1cae39582468a8b2d0c2a247c381b61f0a4aac889140d064e0c98b72926f27ac43789b28f571c34555881a8e23224c49c8a768d47222c3d543159c5236b41358b731bfa1a8c5748937062a1c4240dcdad04d6091c40d8e29126e24845b98bcb12a91ad64a186b48de316ac3784acf924224da378c6f1126d1c46388892094ff0c3c4964975820e168a4aacdf71be62172464c40b06d922ce5b98dfd0a3a2ffa455c127011603ca40dc00b1bee16aa404c35b0f651c466fb8e0b0e2112ae5b58d270f1e0a22206cb7b082e10342558b788fcf0bcc07947bf96ea1e2e41182b28e2709ac6f4800b1bea16aa351cdfd16e6002c2d685ab0a3a37a46fa466b8e262dba275cabd12e90536275814c8cd313dc2c7465f9d8e3b3c30f45af92121a8c10e43e996d20fa407644b5862e2552042c08516d2185c390835b0c2607e43d088710f7d07be00981ee87872dbc12a817d17050cc618288aa810b2d1c0424301954607620a8cb71011e13a40b44085940a21c44b08085163a031c3868b6d0fe20544390835b16ee207c57b846b0ee605a45cf86250cbd05a65b88201103505365678b16823b0f1c26383c2810b2ddc006801305c602141028b1d018e2234335814d010a04744fa89e714b505365b5862314ae0f5c5e48abd10e219a41988238823b2dcc006801305c6031c404833f0b5e01ec25a8169111a003400982e3010a081406387e714ae2e2c180885b029a04743c54809840a2c7419882388f171c840fc466b801a004c1718085040a2c740638809040a19ac31388b3001a004c1718b1d0cd62dcc3b3893b0f16216c5c548b3823a08e2404cb6b0c46295c1eb8b31157a08e44358669066119ae5a38085040a031c52b8a5b13ea08e44978bab0db222cc08e4085963a031c2648af1098e12b4335860d0c2e2dac03e870d16da2ddc5c5808507ae0e2c0578747142e1c841ad881e8e8f2dc43f1829102c207ec17987468cd719ac3868b6c8cd712b426384c9163a031c3358a1715e2081440f8941047119ae5b8808305220224148808316ee2cb41eb80288cd319ac33488f887f304cc09b8511096d0f7e1ef89ad07890d861fc83611f8917c646588c910b620220b4cb4916e21d9c59f415b8be20ea20abc15b02d2106c0ab411d81c20d6c08e4a759e06165453f474196d21a645a746fb97c623e20bccb690ae605e232dcb730ea2208c32d444f9f763ef453a844f1b7e37042fc86fb09122db43a08ad78e3a2dba11ac23516e1216642c8b7895672dbc45d819b03a925164a28b7a94870dac5bb499f89d2148c20584de8b0b27fc4cf896d0b09089e1ed82268ebb1d745bb49fd96ee1d744fd493192622e424b9cb7b1286103a41dc70d16e913667d38f230b8e3cec2e4888f09b2213c45286e11e6a1c9429a454f819220ec2a749718bda26023afc41100061d7a28dcaff15210e6642681f887270e641c988ba89e313c414983d50a3511de186852308ed))) (q (ReplayFast.packedGroup 6 0x15762c28f0a884336d45ca415582aa184c3ac804d0ffa289a0aacb7902aa2dec3ad8aff163a25921dfca33146e1dd21c1cb7316561a0212ec36b05fa1a020aac1550ea22dca0aacb7912c20cec38e888d14062a945bb836b0a1a15747a08f031f2229943a98ec70f2e3ff43f480c70c1a0b9c6938e291d66055420c841b08de0b0c1c18d0f0842200425b853505122e543d283bf1b310556063888d16f2280c552836b12c2013412e87ed063a0c7c5d08b730e422f843ea830b17d903965bc8abd14062a9443880e5022a0634361825d02aa272a3d2cfa516f210e478b89750af622742d589950b6e0ecc2dd85c90ba215e442e8921129e2a0c7918f39111e213c7d98fc70f4a0e147e18faf1f32229479a8f1f1e1627fc7678ebb16e62c3c4328dac9003280c552872114ce21f43ea47ed911a2a941b5838309962dcc59584608fd301343fe8a268f2f038411c425d96f2063417e825c8ea72de44b0804d0ffa2c24513453b968e14ea39bc11f147d1a8602b817d0e6a1d4a2aecb791406109c11c453385321254481447592722552213c893127220a2210c15f12d10efe1af867484bb039408a86a0831b2de44388abd0aba063412e439d8af21cec4e84313987a256a12bc85b0d9904d66f8813513a1091646e88f71431055614e8a4d08ea290209acde703961b34687404d8fd2013409a8af10a75013609a8523026a2bc428687371b5a311c4ba8db5172a25c412a87fd00ae3f3c4468beb0a32147c714824510da1c745b9851d10462dac4b0870d154a2ddc7818d9910362a2c4e8885d12421fac0a7819d0e42310c61d83fb1ffa3d046fe8aa104160ecc12b8ec711ee23845db8bdd15ce282c3ba82050b8621545188a2f009a05543cb42579f223c5c0ed81df0daa16ec2e48fa71e062ddc38e892915063c8c79c888f1892213c7678fb31d763af42eb8eb312b62c8c1e9852b1f8e379c27384e9011a0e7460b424592c22de209ac135048a2dca0ddc7210a6504d612b833b029e1cdc02b813504aa2dcc411882510321fac3f68b7716d606745b983fb111a1dec3fe8721152a2a0461d890f1886202418e831f0bfe308c10287cb047221343ba882b12120c2c3328a6c826b2ddc1b58b7304ae0cec39b882316d62de45958825103221c40a787eb0fda015c3908a95151e1e5461d855d0786298c53081bb08d21f84560813484af20041898e290e6e36b462389751b6a2e544b8833b0e3a1c346cc8a8b13a2217449087eb029e1fb43908c3b1e82206c4468fcf033a143478b800b04aa015c5bb8f0310ce3ff44c483fb0f32109c0ed81df1f2223dc5928fa70daa3b1c21085b716e63eec28e8823077e095c5b580351d6526264b08b7890cf310c5b948018fda14ea189cb7706d638a439b8dad188e25d46da8b9512e20cec38e870d1b322a2c4e8885d12421fac0a787ed0e4230ec7a0881b111a3f3c0ce850d1e2e09543fe80571e0626247fe89a107f6076c0ef86d516e614744118b6b12c22a947d38f9110ce3d047148dad12ea36d45ca89710e3a366454589d110ba24844118b6b104a20640f08ffd1e060dac4ea897d074a0c4c35683af09aa379c5e68be31bfa13cc27c84e50a56082c400813912b60ecc3278ebd1a1e30441368c3e90cf277423584e109d213945e68be30f961274589820b099625341d98a7d060a2b4c2dd8ec70f5a1724494886693bb2dac7fe836b04aa2a4426e84f309f22e644be83131f76109421181ce86273d0400e831304163b1c1d9892913b90e967dd8fbd113e29cc3f0431386260e924d0c96116f126263f58c4316e520262468b7b049207840ee840b06d623244be847b079a30a449584dc84eb0c5c13a43bf96f6104c7fe850d1846379c6f88aa112522b442dd85c90dc2213c4478f391e462a0c78143a596d6095424c81cf074a01641df480196f60dac1d784d509e613945cc880880b32dac1f987030192016200ac017002a0c2453d411b93fe265a02cc0590235154e30c8b4917850e6634c8a5685ff26844c4413594062a943fe855310020bfc09a882b0e420e62629c9bf18a3225c49b424596f62d1c122480996260f12122c7eb029e1c8435a824510112f765b583050d620c0c5ee8c4f8c0e14c402f4c4b87e60cc2624cf170a1e3c2c28689fe94333b7450c44019e2e2ae446e85b31dba3ce4200476b95fe1daa124c4f907ee0922436c70d16d90e9e5bc8b2b074e21b455e855c8f4f0f4c1828aa88a9724a43d3439f9e560e7c79642f99d7630420aac15505f105665f083a282a705640a9854a988f349c3398d24988b2bfc3fb41bb94c2298c0dd87e1108d28667638a189237246c2d24c4395fe1ad40f58941160130465748c109883216c4d34c3f93fe140261ecde70a5514067818500987721bc3d04c399c522482569c15515a530de30a8c20986b1b0c45f42f982a60be2503cb7b140a281a338cb6b0ce22892619c9bf154a2e22618c889110130be32f8f0a978724ec3d049cb8816272a546c36b07a62a3249fcbc31f311e9e54187a7127d30b66f48bc8985313e42798b849023165453a8f3b059e0ac440844fd8b2a164c792827d9e763cd427e82cf04f91b3604786cc984f38a45b78b6d0e3a091c4e88bcd17c52cd655e8b3490031ff440041478d1e051c5b4406b83be012c0354c25916637a459b4be197c2) (q (ReplayFast.packedGroup 6 0x26043508367134605fc49587ff108603d213ecb7706d603945b4821b16d62dcc00383d712fa0c7c4a683f7017e0f445bc8b2b059a09f414f80d90f2d0a7e1b58b6b129a0fdc05f83d116f22dcc595829f04f904fe5bb836b01ca2da410d8b6b16e6001c1eb897d08b61d445bc8b6d0e0e1f1c157846f16ee0dac5bc84d508d6280c09f42af81c20aba166cb69017e0f5c20d84590e8203f412542af8dda0e0214fc751168e1c84622427d83360dac5bc84d512561cd42f7421b800e2de42c3865b0cae1a020e3c86f0b0903960038b690e42053c5bb821b06d621845b5858716f22a945018a6510de308407281c684371c845bc8abd1406222c1b589e710e211d44378c210df623f43ab80e50cc60d5c2df8536838f176c0fe41b189d2210a0d7cffd10a105ee2c7858b119a379a0afc5eb10be1e042b6415382be10ea09fcb7707ae2db43fd8ab10d8a054c45f8a3b035e1504620817a8137015c41185ed0dee161c2c88bdf01362cbc35d87a303fa30a40ef81b30362001409f81fa800f001c5b9418f887a03de2488660800f0a7c68885a316d21e945bb8a9f1bce030428e8007082e37f45ff857b0b5a03dc1b5851b0f4a001c20b83af177228445078751154a208c2f688bd17be300c2c386bb05ea07f442a8863130206d451c877f109103de6938b6b08fa0ae43c780bf09561434446836b152213941d784f90a360f5c7818a031f4e3c5c7fe8f910ea21c740c78fcf140238a46f88aa104160ecc0e38f41129a0f4452b89f51d8e24a45418f230b8e172413e85010dc227fc4278ecf111e3af479c895b1e563cb407b852b1346267410d8529061607f435e8dac853f1c345b6427d80ae3eec3db87e908461094150815f0d7a073a0e3cd110b46030428e8bff0af616b415c820b076638a45b48b6b0f1e02fc6938b4b155636b450e852b12b63af46088f230b8e2e8c6cc826d13fe3c2c0e382af0b163acc5468ec6838f3c7c7d38593102209f47dd8fbd0e4a1e745e0418f952a001e5b487a51ffa3e4428e8aa51a22168c5bb8f0306d62a7c5488de709ca138406087530e3a071c5a58b4316763d0400387a516ee1d4454f836b0a361d4c0e3829f1f9e208c5a58f410e3a34442d1857b1bce03042d58f031e2e3ff47c8851d154a14342c8896115ce300c2c38dad11ee23ac6da8ec7031e28045f78b371be20dec6cc81cb14922bbc15c85b707660b342958dfc859b23dc7638a3d12522a0c26c8f1f1e1609141678ebc800f2dac25580bf111a0f4452d8a0114ae38a458983f7166e37c43788ec7124214342db83b3000e2d2c5bb80570e320b32003cfcf13da30244b08dad143a29245f189291506001c6fe852a800f3c5c79185c71f4e3b1c781895b1d7a197c76785010802001c3db42cf9c52256a14fc5ed10462d2c1b58a910ea212342058a971512066c2698bb909f22f7c1f086bb131a1cd418b82ab1255071e14f8fcf0ea22da43d28b77153e0dac28d87530e3a34442d1857b1bce03042d583d71e063c5c7fe851d154a015c446850d0e321c34573849b1b5a06746cc824711ee072c21f8b371be23b1c5248aef057216dc1d984fb053e2b9c47888eb0ea22da43d28b7706d6146c3a98aa5033a053c446872109361c6454880571046161c0c78413082a1a0c3f681c710de09241e88a5b125604641fd41c7954a1d445b487a516ee0dac28d829f15ce23ac47888230b0e063c781850d11ee3b1c68885a3153e379c060888d0e321c341238b370af616ac28e87530e3a37c46cc8dad0396292457782b90b6e0ecc5618961029e1c8434b8fcf1e2e3ff469282cf0bda208c1b5851b0ea22a943118bc510de186c351897f0d1626f45dc81c704721a0c60f86a6859f3d046fe88f71d8e34440e5871d0a3a015c2958a3d12522a0c2878f0b048a3aec75e8eb309ee0b3c17644fb96d6349c3c780f7097637f471485bb125213ec2c58a831d7a197c78684fc859f199c69e418f8bda134c5dc82f50d76260436481b5031d0a7e3a98f030a1a34442d18b690f4a2ddc54f8de701820dac459857b0b5637f4552851b091a102c5dc882916d6349c23e82b910c23b1c2db83b309562e546f883d71e2e3ff47c884771d6638a44a78aa115063aec7918ecf0b8e27fc7858b61056238a4759871d0a1a3b1c5b4878f1bce3c0c7c887510a3a34443868d990afe256c2c78a75059e213c397829e859b2da405f83d706d6255c0cd848d07f6074c080817505771d045cf429f96d21e3c6f38f911a2236b449a82bb01ee3e6414f8fb50bae0b32430c317163503de5e086d5006e03da414c3d706d61d4441185ed17be1aec22d85870cc207f44318b9686f71fec3628b6302f60dea3f6c68b047222f410286a70c361fb23d2cb471642283440f8943128208e223bc19b08ed0bb65b4803d10461d44341841503e2186c17687a490032d044a347ed83b200c419b47e996d2122443087b68f4b1d84308473980ae0a6439c81ce8ea71c345b64409860a1ba2173c7530c26185c30c80c7009a2dcc3a88b2b08c20e0c5bb836b02aa10244468721154a07e4532884d03fa20ac0af8a4b0eea0b9c4f24753809a2dcc3a887fd144d1cd602b817d0e6a074a340cb7316f22af424745858bba07e2239cb3b108d05565bc858502aa2bc45bd875b08e6250c4a082388b0b05545bc852312c1) (ReplayFast.packedGroup 6 0x1474286888d154a2ddc1b58c030b0e06746158f4116f21da405a8fcf08162a54547809b1d8e054c76782fd13fe04ac7858f911e723c7c2e4888f1bfa3ff47d3871d0ed2054c14e82fd04823e446f3884f0a563ecc2eb812b1e6a229453585a50b26163c714895a816b37f479185c70a1a161c7a08fa716f21c746888b690a1e3c2c53489ff048a3b3c3cc8ec70932295c59780bf1c52349456688d90dea1f043d682df016a05245ef409b96f21234205882306d6161c003876916d20c5c13a850308f611e419e80f7053a026a07bc4dd0f2210bc235817d00da03da095cf2b1e5a14d44d1812a82a72f7c5d94149853a10ba095c1930cc103365b980490e4203ec5bc82cf1bce001c386801d1a22168c3978247113a1c746cc8dad0396274442e857b0b56301415c820b1e060ecc0ce8c2b029e14740548ffd02563af4608888d1e2e143400e8ebd0a3a2da45bb836b1c522de41678de7059a3f3c1eb8f031a2236647a0871d1bfa143c78589ff0cbe09144ae84990606295c3cc8d25165e0e64136806f1a761bd40668b8c825738a46888dad0396256c2958dfc81f7001c386801d1a22168c3978247113a1c746cc8dad0396274442e857b0b56301415c820b18561c840a7804916d22dac69380bf1e2e14345bb8f0314ae0ecc763892915063c8c2e380fb16d202fc5bb8a571d8e3c0c3c78dad1e822de438e8d11059a2c147e78e291bce2dcc6fe814d0a3a3af432f858b1e1629d45b0828101523ff207dceb31d763b3c4ff8f0b16e63c8c5b085c70a3a02a47fe8dfd1e82223c1688eb316d202fc5bb8a571d8e238c3c78dad1f4e1c7468884db01f629d42c78e2912b503ee45282810fb23f3c7d986790bae29ac7148de7048502a657f835b03d501260248b7280db1eec4c24049815216442c68587009214347818d110b4615ec0038b4b0c461c346cc82a7113a16ac759851d007216c460287050766007417c876916d2208c75d8897154a2ddc7d38b790e4201b469280fb053212642438497091a126c509879914163b1c7e78a0f1ffa179c76789ff1e163c942e381c706d61eb44c687b905ea13741208f9109ca13846f3881114de163c50d891e81f702a43118057000e1c842c6858710462a945bc8769109203ec2058a9510de1a2c11c81c703ee057c3c08789053a26640be818e824b223c7fe896a81f7001c3b480a90c4621245a581f100ae1c840368c030b1a208c44b8aa5126e21bc5e2828f0d1619f455c890b0472105c0fb815f0f020a744cc817d0e6a28b421e406d815216442c6858700922da45bb83d7000e2d2c0f8889716f2015c33780fb091a2de414c87990ed22da431188230c36282c03687690216040c077809303ed01b61fd80bf00d903ee5b483d70ed22d2c31188230c36225c55280f1039e12f40be83ab0f761ee436486e3000a00fc1fa854c81e32da41eb810b020603bc049886f03ee1a2c11c40a981522dca056cb6b16d202b440089d680db2da45bb83d706d6217c049806d066d02a60248897154a053c397870d0e4202a431288fd08e221340a982650b3209bc13188c7119626ac46a865c81530674390872f029e2dac5bb8b4b16f2001c3b48b6900ae1dac43783d706d602fc351868b03f2081442f85eb012603bc09680f116d203bc096812b16ee2de43b4829b0c3609541fd81e116a630a441c80b1015212bc21740f1866e00c4308806d07f60954154810101f6289c3c082f51332137439a84e509c2121c092406d96d203bc096812b16ee2de40f081db03662d4c0e683e706f501265b48b7707ca00f45a58b79000e1da40cf86230e1a0674078840b16e6208c30d804900da06da078cb73000e2de45bb88a1033e1634390819d01e20dac5a5862316d20f9401e876900ae208c176861b034a283423885e70356050449b81f701260cdc073829f0f020bd426e84e509c2051c4118c0316f21da41478999043e05f40a4849705ed069600387691696067c311882316ee22842c6872101e2300c34b85ed126e2f1443788750ed22ca458c81a510910bde5978b4c828305045b4428f838617b4411876910921ffc3158bf90acd03c61b5862316d20f9401e8b4b0ed219bc33980bf0c3621bc07882e500921804082810308e20f2c184806f0e722a944f6419f96e62da45b580bf16ee0dac0cf8b4b0e5e0bdc5088a0f107a105c45083e5007a2de4003876900ae053c0ce8a850472279c437885f1366024c19b88b901de0a6c147861b120604b412a887307f607845a9837b985202c421742f796e60bdc4d7862516f20b3439088fd15ce23ac32e42f7969622845bc82cd0d2e001c3b48057029e1c844f3886f13661fd45528ae70d1626f44da849b158608e43158b870bd62c642b6406d80da0bda1b3cb43101d048609086c910461d4432d86590746179c3494313919a0c4a1abc9d10af214a46cc85f51b59026604c8b6a833f0dac0cf434997160c22167cb7706d62da41f28513011e2a8c5b4869906910b3624682af881611da072c8e711ee2a72003c00716f203944b0429f8ea2193a13ec1cb13a1086e5bc8abd091d04fe5b987510bca1eec14240e596e61d440728b6916ee0f5c1b5800716f221c422d8b2b04362dac05f86db129a25f41e883f7112204fc13e82990a66157c37d89071216128436b81fd08c2179412a88251032))))) (q (q (q (ReplayFast.packedGroup 6 0x14746fe836b14b6102c22d836f154a38a40388d1100f6168c6f3857b018216b44598995124216dc1bd83b31e46171c0b682950ff6251c6cc82a71be22a8475d8bd71e162d8444782d1022e1acc4c38ac50f7617941a8899905ea245a08bcb770552296c5b98a9907ae02fc157830d16f236b449a86d506be045c08c81050ef60aea0b6c751151e0f9c37f816d094203d2038c7510ffa01c21b7c70d16d90c4e5b98a9916ee0f5c05f82a9055e1fac0d3407196ee18d4319863900e2231c12b80f4855f25f4471836f081d069e15480bf16f22ddc1eb8b730ea222440d3818f06d6116c1f38a8f040a17ac1a886ff173e21cc250817508d1069e186850d1d660c7418f889116e61d4454c81a716ee0aa478b8f4116f2123476383d71e0614746fe8255104220944118dad1a4e002c4ba85ad1b6a2e5444e88b30b6216dc1d98313097a24d436a85bb031e0dac61c845b06f638a47918f39111e0b441af87fd07ce2a3c35a85c3055e1bfa1afcb770552063c52d8d2712ea36d45ca8eb31e2e3d043c78fa716f23c0c54c8b730a3a37f4688801900f628741ce84e71bce2a842e8835f1d76256c5eb858f1e1629d42c988a50b4a100c7fe8aff173a07aa189c70d16d90abe611804285532a645b98751055e222c15481a50c3218544df87a1009a2a9403889390fae2662154cb7316fe279c54c842708c210f43f58b7315322064445813f13ce2a54390872307ce2a3c43785dd0dfe26cc154831314e20c2a21ec43d0c4a0f9a21ecb790816124c5bb836b017e0f5c5b987510c36279c5bc848d16ee1d445278aab0032251c1f3893503f6081442f8add087a0762234c2f5108111863868b6c884f2de45b98b7f08162ddc1b589e71532109c23484610c4a0f9a230ca4f017e2de45bb83d70ea2186c5558947126a1182234c70d16d9109e3f58b7716e62dfc410842716f2066c12a848d097a12fc205836b017e0f5c230c9e716f212345bb87510e460f9c1fa820510be275c2ff843d812605d45c644278e1a2db2157cb79091a2dcc5bf82af0e1a2db21c1cb7316560e0c5dd424f831e0f5c411831706d6238c1e480c70f16069412740fd9e063c2c2138f1f01c6136203dc3d706d602fc2898b9f0e8203f403d443b8ffa3c0c7148de71b321f7406088b312420dec2868ec71d662dcc28e8dfd0b5216b44ca85b707662de43a887cb084e2f5c75d8aa1003a37c428d82470e5612742c444279e46171c2e48f031f4e3c2c2808b611e3e20b44478061141102d66cc8b77017e3e9c5bc8d1100320a9c6f884131d762f5c05a850085cf2dcc5e78bde800f0b9c00341af8b8217247d381ae884b1c8c20044238c46208c33d417b9a223b1c566817a882b26fc26544139c522a82200c86f0d1607e21f2cf0b1e2e143a180cb7707ca0b8c180424d96d6188c12643f596961e84390886e87cf2a3c54d88f910d208e2004c82500110b762c386890d0908a65b98dfd0a3a2cc2111cb6d0a260f4c1b989a7044608a4308830905ba278a1f0cb651d7a30ba1e8cb6b07a60dac3fe830506060fcc24c86b117020f84236817516e61ccc30a83d087c32bc45a586a887a3151c24c8b6b00aa1ff4512846d04aa067411c817507f6000462743ab8cae30d4185402f904600ba1d1c2451e1501e65b681fb0c0e01e21cccacd12950dee7598ec70a1a2a1a1afcb6b0f1e349c50e8b82867b3aec5eb4313916222dc41542fd8542115a09fcb3d027d0bde3a888230c350bae6fe8582855320941ac429b8fc211cc1ac412b93aa0f4c444835e822b1c9c3a5812a812f2da430681150e6d00863e688f5132d0066010801f00322da405f8096851f34f43558d3a84fb1f74153889d10ba2aac6d6827c84df22f44244015802a308a0dbcec7125206da132c823143d097668882a7039627445508b730a3a37f45b581490cbd094642d89f6848b3af4767861e843f2da41ed82c705d507a614c8ae683c31b242b641db9c2a094470941cf800e063a0e6c0c711c906de2868a8283672dcc0038b7e834b001c0c7419f96f61d6c4b98bb4831f2dec3ad853a82bf2dec58f8a0682933aec75e83131d6504ae48e81e881f727447148aa081ef03dc5b9404996ee080417189fc800f001c3868b6c800f03ec0248a03000e1da45b48b73154a04ac411814902be0c5c5328b2b14422ddc52b836b10c2031c28189f50131057e4b0804882932dcc095882300922a9407d8a03000e1da45b4862302922ddc18b8a65166627ac5958099144105265a5813f02562dcc02486231406225c4118721106e053c2ef8abb0bda24dc4da8b66827f26f4423412b82562dac07d8b69174e2dda095c96100910486311884881f7012455e8a03000e1da45b4805716e61c845bb80fb12c222340cd812b16d6161c2c68c031046196c0908abf0cae102c361825d117d04ae446896107ae0dac5b98abd1406296c4be89f508d221c459586d90df604fc52f40fb96e601240a788a10e422af450189e710e22cac3bb84270df6297c41e81c68073227401c8c0481ef12243d681df0e6a01b2066cfbb1f7a227c3d68a730d2102d641680e30fd1026e24083e680932dcc003870d0e5e091c68885a3113a1c746cc8dad0396274442e8c05003a1c8407d8f03019a3acc17c857b0b560ae410583b300923aec78b8f230b8e053c0548ffd1046) (q (ReplayFast.packedGroup 6 0x57c01e8043117a208c2f689f30e46291c314826f05ee11c454287ff05ca180441886fd02a62c644bc86d08087063c4468751185601b45088a0f16f2057c5b5803501161ff45638a850472209402682050b861bfc03c80428117001c7e7815f0e3a3d040368a0d1ffa30ac28687191b5a38a45b5878f1a4e2c9c6da8a01113a22cc4908f031d8e1eac2db83b31bfa14745bb8d11143a0d5c55081491d9e3c5c04540798a260c02036cb73026a34944ba857b00f203f4003870d1b32041c44e85ab16d627cc7a08b7707ae3c0c0af871d1f9e1d4441185ed00da01e4003818f16ee03f4386813516d62aac6d68d990f1634440e58b7902be0b3c6138f031c521c7413e89210a3a379c6fe852b12b63af460887ab04160ecc39188230ea227cc4428d2509323d047e78aa50e42039450f80a9033a1cf44268ffd018e0cc478b8343087e20ac28781931e161f04576406d9d6638a4391878b15562a94446879b132a34446d680e50e42237c13e81cb0e7a069c50f80a91242031c3f2884d1ffa1c1446788cb0766070c01f816504c611542be849f184e114c4ec8ebb0a0e2ba433282691bce208c3a8851d1e0637f4036852b0f5a256c7c88c12828f063c1b583d7049e1b1a09ac07901fa2de424c815f1e82001c0c78b7706d63c0c38e80bf00aa254c6258b7311221c343298eb31b3202d46d6881b0f3638a4593889d02e237f439088b313a206743918921154210fc054870505f23aec7fe83b314ee001c0c7815f16e605c47148aa50a3a3acc44880bf16ee0dac1eb8f0316f21c747e7833311be297409a878b0032139c7c88c1312b614ac6f3851309d22cb438141358f1e3c0c5bb8d2707ca29a44ad8acd0a5634446f382570ee903f60c78b7706d60f5c3cf86c7049e2dca045cf03036e143c785850d13fd01e6003818f00f238a4292870d1b321f745b980b5113a22cc4908acf1d8e3d04781815f0e3a3f3c552850d111a12142db8721033a1c8c6d683b3015205c47fe89d1154206dc07e8007031e38a46cc87dd16e602d444e88b312423c0c0af871d1b5a05c44e88aa1036e2b3c763850d0b6e0ecc28e8dfd0a4a3d045bc8fcf026a057c01e8007031e38a46cc87dd16e602d444e88b312423c0c38e8dad02e2274455081b7159e3b1c28685b7076614746fe85251e822ddc1eb8fa716f23f3c05f80351f223c5c2878f0b17ae09140a4895b028e14ac093808b1726379a0a3cf0316ee2db438e814704460cb4165832b139d051e5b9851d1bfa1ff46f387cb0a5620b44ad83e0826b2dac692878b1a220b3c6f3852b12b63af432f8f0b1e4a2d842e3828114ea162c69e8d3b0d36051c2da8f351e2e3c7a07eceb31d762f5c7858f170a1d02d66cc8247020e0a9c410816d1a4d01e603c870d1b321f742bd800715ce2b14123889d0b5636b42868ec71e82063c5bb8f0316f2057c38e8fcf16e637f4459851d01363ff47c880b51a4a2a2c4e882291c0e0ae42db83b3026a3c0c2868ec70e1a36643ee800715ce2b14123889d116615ec2d5815f0e3a36b403c8b730136093c7c880b51a4a2a2c4e88229057216dc1d98dfd1c0e063c7fe851d1e822c146f3852b147a06dc28e80071f9e38a44ad8ebd0cbe3c5c07e41359d660dec09a8ebb17ae3c5c07e4135803a28f454f8c3c816b2ddc1eb8007031e0dac5b9824f078a27d47fe8d990fba2274459857b0b5614347638f411e063f3c1fb83ef1e2e02d45bb83d7000e063c1b58b73049e3c5c372851d1b321f7444e88b31bfa14347638f411e06057c38e8fcf0f562c1419285b71bce04d471483b3082608a40db80fd048a256c0b8852a816b3acc2d885b7076602d400e8c051d7606dc5eb80fc816b3acc7fe8007111a063c5bb836b1e062de40af8fcf153e2a447148de708761394490837b016905c65458b17039505b61598d10813707ac390872306b501e65b9824f0e1a001c573829915722b0c562818f16ee0dac5bc851b003a3c0c1238d990fba22744598c05036e15ec2d582b904160ecc7c88b730ed22bfc7fe8b0b160e11ac4468aa51e820f5c0af8fcf078a1b944fa817116ee0dac1eb8b7907ee3c5c07e8bd71d763acc01e809b06420c9c192819f14ba018c419819702da0e4c03c417196d6208c2f6877d034a1cf40d386210d2209640b8424f817e031c14f873d0ffa073a0d3cb6b0bda0c620cfc325069105c61888721032621f450f416d832e05d40ea415f8e1a2db2013c0270f19053e759833c82331bf43734117921a0eaa003c0070a46063a03dc99905ea05f4055407196e6064c4128a6c800f2dcc5bb800700e22dac411824f13d6188c1268a25034901c618b83d7096a2ccc5bf400796ee0f5c54c8b7300e2057c1b5800710e2116c55e835080e32a645b9807116d604640388b6b16f22ddc08b888d029e188c063860d0c4206943f28b6b13e62dcc41185ed054623a418e831f08160f5c3a8807b143e081c0c38b9f133201b43a087b90d360c420a7cb6b16e62a6439e8a47034904660cf858d0c421cf208bc70d16d901ee1b58b6b13e62dcc411875110d222044808c2309420b9c07a8171061501c65bb83d715322dcc05f82a9055e2244186807b034a01340a7819f06d62a9403883d880f7063c1898b7315322ddc1eb80bf05520abc0d3830d0a1a3acc4488f171e822de47638f030ea2) (ReplayFast.packedGroup 6 0x223c4d241c18c3230ea092c5bb0dde172409241a7834e0a920ddc9f30e2e0e020d9c87b02ad069e2cd8156834b3b1c28685b6833f17647e241978fb23ed20c9c84f0ba505ee7928f3a82e33c8c2e2416d8af616b20b5c57b0b5505967fd859e82bf3ff42ce415d9ffa16820abcffd0b3d054e049853680170b4c13587dd1b6a072c34e8df110ba24844a78a831e463ce4447884f1f66381c1d88ebb1d9e27fc7858f1f1e6a22947cc8faf1f920e141d4800b0b5616c438283b30b7617242ea83cf02a60884813415384ee1e7c15e4149941e0e9a0a3c60f18a505065ae8b74826b30ac0dd400d801a1d82090c72116e9037e06f865c81fb147c12440f7904a0d9a078c6cd16ed03ae18286b0819b2cfc5ba40b58e422dd2058c7f916e902b6100815681531c645ba40a780e20d2a045c47b09e101ee100815c80f3152c0db4071854e15e2036c8230c1a0b72021c30f002900be4f9831b16e61d44595802e800f0a245004005800e2584002403f87661702002cb77008600fc5bc800516e61ff40af87510c9e1e2c30a87510c3212640c78b6b07e6015433883d10f8611c44df88970c2a1d4430c872110de07e42b18afd080e202c2b7897b03c100160368a0f000a1d6411c400596e601b45088a0f082e010c5a580790c462de401f849916ee0f5c0af818f05ee07c4002815f09322d2c38c862303e2208c2f6851705ee01440c7836b017e00644a3854d0e4608e40788205176e076438182c0800b1cf40e783bd000901b602180710eb201b2038c043000e2d2c03c862313d6057c01f8b7707ae2dcc17b8aa500da03940fb809300e101e602180791422283c41e815f007e2dac05f818f082e2dcc3a8805507e62de424c8b4b16ee0dac1eb871900f610fc05682df0e4608e443782050bd614dc3518093171a02c441c8175085e1294104407b8e3e057a03cc007031e057c01f805116d62dcc3a88b7700aa0fcc05f8b790932010c5a5836b07ae279c38c80790e3e057a03cc43f15ce01b447682050c4a24f42f585370c2202b404982df01622fd421740718bda208c311824d017e04ba01fcb7300f21e2c0218b4b00f22dcc31181f102be0bdc2f688230ea222844f38b7707ae2de40c781210e461fd43ff8721126e01ec1268bc500ae06cc0e183bb077a1e1401f8b7707ae010c5b98b7900f201ec0038b4b02be188c17b81f113ce09340d983bd031e015c3a8803d05da0b9400281f70b0207a201fcaa50802081442f8611066e1e0460f8005007e159c4cc82990d2a2ca458c818900e20d64387407b96e61d4439088a10c462d2c391893710de04843ff87f503e2057c17b85ed1046279c5bb83d7017e01ec05f8b730ea21c845a587230c46057c17b8b77007a0b940fb840080f72a9420089df10be176c04983370f02307c097803f0ace266408185870dc62ca458c817d031201c41ac8b87164a158203ccb73008601e430a86190ffa1d4400388a113ce2d2c0c78b7706d60f5c39089910e4608e4026886f08e215a443489b30d2e216c48081c10ca2270c3668c0101e901e602180790c4a01b203ccd2712ea057c38e8043000e1c646d68db5140222744598d11143a27441148f031c522a840db800b1bfa2dcc28e85ad0572082c1d98b7712a2366412e8f0b1e4a171c5b580190f1e3e9c7c88b730ea21dac7fe851d1bfa1c646d68fcf0a1a01b4390817b01b2037c40881c7105901b639084248087010c714815f0e3a02fc6928975000e2dac063808b01fa303c6d68db514022dcc3868d9902e227445508f03113a22cc490818f16f237f428e878b00f6304418a820b076601b468881f105ee17b44118751093228347fe8f4116ee0dac1eb8fa71f9e22144f981470e7a257c597809915ea0eb41dc80f71f222d9478589ff00f2344424c8b7707ae1c7401e82cf0282379c16a826d068a0b7c37a407994d2256c03c852b0dea379c05386cc8117010c05f8b6b13e638a4063800700da28347fe8f411e063e9c5bc815f0e3a063c7e78b731bfa14743a888230f162124127816b0132257c68887fb0ffe14946d68315150a366405a883102e209f406689d112422a840db820b07663e445b28f0b17ae01ee38e8ebb1d7a3acc4ad82cf1879010e003818f16ee010c7148b79093230ac0368a0d1ffa2844507841707ae3c0c0af871d1f9e2dcc6fe851d164e01ec45e8723148e2f1c3e782f703e211c46cc881b016a36b41028171113a274445982291542082c1d9800516ee38a45bc84991e820dac7818fa70e3a015400c89470a9a249c0a4843f09ce0b7c0ba8c110daa3c5c59c838c80f72dcc3a8818f16ee010c5bc8499185601b45088a0f06d62dac03d87fd0faa11b411c8175040a249a03dcf0316e614746fe8007031e2ddc0218b270af616b47148b6b18963acc4ca815f0e3a34442558a01113a22cc3c78d2718560d5c114870507662a8475d82f900da28347fe8f411f9e1c646d683e514d22b343868d98800b2dcc2f688230ea22de44f9873d12be1e0c59780eb0be607ec00286c900f501e65b98dfd1c522aac6d68acd0e1a3662021cb73000e30ac38c8dad0a1a3b1c0368a0d1ffa3d04781815f0e3a3f3c0218eb31c522c9c18a8db50b6e28041d9889d116624841bd8bc71b3205c44e88aa11d762f5c7858f170a1d010e4468751185601b45088a0f16ee))) (q (ReplayFast.packedGroup 6 0x2e642e5404b96de015424c804b03a615345cc8add0e6508d60bf8a0316f22dc42748417141a135c5b985ed00162dd44118b690a4a283c50887d509e60a7428f8beb154a0cdc38f87190e462a4c542823916de1d8c0a38831040a2fdc289849910922f7c2b38703100e27cc0a58af50eea074c42d885517320dd439982be82ff002c2918b7502fe25845bc421d8b2a2ea20bfc21d02fe2dba112c287046105fe5b883370a262da400585250a462dd45f5817f02162daa10ec71916e9042e552888d15ce1c843e188df0e3e07043ba885b109a0dd411c82050e060764399892d13aa042a0c1c43303a905fe5b9800b16ea208c5b4860d0a462a94292888d13da1c8c07288df0cfa2b0c34287750d1a213442a876308ce289c5ef8b190b9d05ee413817a81ef3c5c0b8400b96ee2dcc5b880f7153e28345ba8b47001622345738ac30e4219f45b4836b09d203e20b9cb6b104618345de84ed12bd03e63918767168e08945068aa518622ef41ad87d504722be444185eb0fc20f741ac8b870a6e03e44f0863b0632266c10e410984ca2daa005cb7316ea2dc407b8a9f0ece0dac5528b69133e0a744468173066e03dc17a8b710a262a7c618800b0bfe0814488400b96e20cdc5ba8b6901ee042417a8e29153e1c6449a8dfd1bd2343c2d18dad03c237c470385531e82066c246871d111a14347638b730ece0dac4cf8f031e2e13cc27c808b154a3acc464897d08f23e444ea83cd027222b45df82e515660ec415084330dee053c25e8fa71a4e3c2c36a8f1f0502002c3868d9882e72dac0da860d0bda27cc036882317be1b8c29c8645171104265b8840b06d6267c27984f9153e13a4245831701522dbc0cd81090aa625f41388b9904e904265b7819b16120a745b98767168e2dc45b582db083e1bdc4118bdf03b61814138804b03ba09fc39a8235046205cc0b0808d0a2103de5bb8b6916ea04245b98b79157a2b844388b2b0ab6295419b8b7112c2280c3ca817d00f60d0c10d82f50d5a11bc232841916e62cac438896103362af44468aa516d214c41a985a717121b6407b83510bca242402b898114a206140bf8183050a1fc44b140e190e22af44468aa5168e0214070899304721c84391894309521fdc32b830b146a306a1a1c88d12c22a945a3808501c21d9c5e1823916ee08144a185eb09520dac2ff898f067b29e4265410996e62dd40848b6b16d2208c30682ba85a71c8c49b42bb96f2280c55e8556849f0fcc18b818c821715d428a410996f22dd44b08b7107e604245ba8b69062e093c30c810a849f2ddc0c6c6ad124a0ed2085cb4b16f2280c36e8723187504265bc8b7512c20cdc5b4810b02120632085c31716ea2de45bb836b0ece2c7c0428b6914062dac1f987ef17aa1a9411c8abd111a22b425483ea8213107c18b8b7916ee2c7c1f980a9076a042c0848871049e05f41bb42ab82fa08640c842758542089a025c04b16dd077e06481d0822b349c5b58de916e2343c5b482d3179204541d8404b83be012c0e94271862e0aac22b827480e336640388de916e20aec138433786762dd2199cb791f4a10e43a4433186ba0d6c254432d8c1a2122194c7711286150a177c3d305de0f1a0edc73116e506ee40c8708836b18340ed418d93e606ec0c685e10c1616343438442831b2de458f8a17111a2af44f98871065206342f686dd061624142c6858706b607f40da898a854f1a243f941db9046149a0ddcb79142e307436e81ba82332f7c08c411583b614a2053c5a31bd203046cb82a7166e37c45b682bd15de045409980a6851707741458b5083b7076c4dd432b8e1a2db2193cde91b2e0a9c6f88b6d014e0adc5b883b10f6a37a45e483b10e9a045209ac08d182d01ae3918134807700ec03542bd9bd2292415e432186e6076218dc0c102d50c4e7598ebb00423acc75d8ecf06250c6642d809307110c561f9853107690c4e28689fe8623105c2ac43019a1e2eac5b4410f9bd2343c0e5852b021e2da217bc8a7048e3e641448faf033e143448d42bd969e1a7a087cab5021e0af217acb6f0e322dd2021cb7b008629f2121cd0f16d22dac69382e704850bb66f4844f0f5a14ac3a6895a85cf04dc14785b4848f3f1c21c824685cb30a44cf41938326175421c8fa685bb0d6c2f5898284b70c3412d42d397920ec429481370fbd0b3e2ea8596857b37a45b8895b17f6053215dcdfd1c0e2dcc1d8850917910ace2d1870a823327cc08c425992520962157cb7b12762d1450b853e8553095457a42a386c2002a0f0c1e1054d0a7e7e7859a8367057c0d94289870a0572140c4890b6a0e3a13ecf910e29071e3c3887482bb05740e342579d8e053c12b42779f22069a12bcf1700f21bbc44782d11e16095a137c95b0746070a131c58f0b29097628687cc84b3143456842579f22069a127ca95151e1562126ceb31e2e3b1c2bf824312b617e42c785b512b1069e78b8fa71e3e05ec44788a30baa091c0d3424997d2070a051c0a30a1506ce15a89190365091e7d38b791f8e3f247dd8fbd0e4a3ebc228893e84473c0c5bb88a70f263cac79680610b260e6c5e5858e8443209433f41f7893210fa0f8c6190e460fd20f4c8710e9d078639d8c0a839f055c15a41a782be069a0e3c1570549070e0b88f1f0b9205ec0e14107948a217c4544007820e1cec00341c38ba2) (q (ReplayFast.packedGroup 6 0x1da45bb888d081612542918b7306d62c243c38225044f0fcc18a87ef06ea0b8457982c8844b22345528b7316d606d441185ed13e621245ef8363099506165ba8b7316f62d1c0c2417f96f605fc2a141f78aa62dea0facb7b03ea2dec5908b4706521ecc11c41f58fa2288c35a823880172dd45b9800b16f61c845a387231831078e579877483a72bec55787d2831b2dec5a389730f6608e20c2cb7b173a103a0bfcc4d0a79059e19881f882b32dcc4a0827906b504e61538b6a826b025c357412582660b9c4168124822f2af41c1887111fd002e0058c2b16e9026e12182f6805f184c35a8b72801700bc0058b7516e62bfc61881eb12862c02022caff013500be5ba8719001601145ba802f16d22dcc5238d2716d6148c71485190a3e032a08ac0b50381032e5b4850d1d8e3acc68785a316de36b40f0889d02d626542db88b31242253c5688b731e060dec07b8dfd06761c744b08fa716f23e447e7870d0e461c846cc81c103963d044e885c91542053c785817b111e228c0c9815f056a055c2cd8fc7048e3eec7de84470b2a113409c8436805f271468785a316de36b40f0889d02d62da40058b771f22032c5ba80450a1a3b1c759888d154a0cec38e8f03026a21c455e843914061c34391872114ca36640e081cb1e82274442e85b10b6e0ecc08a887116de2ddc1b587fd08161234468851b153e2a441d78b73005e148427084e509f210cc5b58117156623fc5d7804d12ed04567d28155161a1bfc1a88b6b1a4e24344fa81f5022a379c5248aef06f603dc2e485d102b237fc2958f17147a053c785817b1e3e223c4518fc705120ccc1408f99026e19a410e4135801601145ba8f0316de2da419d871d154a223468785a31b5a078444e816b16ee0dac7c880cb0ffa14347638eb316f23e9c468851b153e2a4478b8b731bfa22cc2908de70a3a1b2c2d88c331be2132c18585b71e8208a47038bfd0eea0ecc1bd86e310aa213407b828f00da29542e48d27126a14a45e0852b0dde28f4447814f11463c2c0c98f1f114e091c7cc82891f5e3f0c7de83bf156d0456356846f0319032e0228fcf16ea1434763800b1d66343c2d18f9116ee1c644b0833b06d62dbc6d68b790e3a078454f851b113a379c0b58df1166e16c42db8f03076638a4490837b01ee2dcc7148de7154a22346878b690ea22f843658a4718660c2c6938f410eea17240d388551e1612dc0a785291819032644684ea808b002c022811516e90116064854716e601145b5800b16e6291c5b440c986762dd2022c04516ee2a9418b836b0a46002c5b48b7507e62c243f780c9112e059c06587ef0ea21ff454f851b17c21274185875481972de450187210f8630da064c045062e2ddc1b5852316d20fcc3f7800b16de2dd43a88b090ffa015424a819b154a093c1da8551152a2f844b380cb01922a6c54783c3044e10340b3880916b22162022c04516e904663778f1f111e0b4408740458016011408ac7230e420d6c5068aff106a2dca022c115008a0cea08ac71916dd01160058b7316d204544b08044822b291c5b5404596e61c845528b6916f2011430987d51416226c42688df0ee901165b4800b008a0454391875117c22a943fe8a9308e2170c38080f50eea1ee418541158ea21ff4085c49916ee0dac0a08175021501160058b730ea22ddc2748b6906d60cec55289c516de04545b58055111a25845bc8a9f0a261264085851f0a32105c5078a1109ae138c56387d50e3e1c8c11c8255187608142f5832f0e0604d40224115948e2da2087c8a7123217540af82b502ae166c7c882468017002c5bb404b919e2b9a005cb7109d2002c2928d0f0b4637a406083371d662fac2918b751c523f3c0258ec705ea223438c89610e3a36b47d381e11be22cdc490894f021e012c2868ec71a1e168c6f4831b1d66002c71489950b6e03045ba82f50a4a148c38c8dad03c22cdc490894f15a237c44b08fa7066e1c744468fcf17d62dc42748b69022a27cc5ba87230c1a22345528417141a283c508847109ae17a414e8b7316061c34411806d0ec608842b38709144e02c45428269100e0464375814b030a1f2415687750b5e078c515870e822b1c34573867d0e4236640e58bc91d76053c0108b750e46051c7a08ac31c522dc42748b731bfa03e403680f71e063c2c0bd888f05a23e4445185d502be0ad40ab859b1f8e091c1768262821f2dac693817f1a4e2dac2868ec71a1e168c6f4831b1d6638a44ca85b701822dd417a87191b5a078459b8921129e2b446f889611f4e3f3c5b88f1716e637f43868e071b320454189810f029e03dc2c78f0d02f61c8c508850d1d662da40e08f411e06223c10e859305a2246416785a51e563cb4121899d0476215a0bfc70d15ce19f43908d991586072c5e483130a1a3b1c68785a31bd20c6c7598e29132a16dc0608b7505ea078459b8921129e2b4407b8df103962f240a78b690e4607047a08b731bfa03e40878f030b1e3c2c2ca821d02f6223c16889190baa057c15a81570b363e44123404b846a2dac5b4800b0a4a05fc5078b751422280c5bc8b7109d2105c50684d716e613cc14e851f17d62a9419b871f0e321c8c549823916de1d8c10285eb0a26126402a82850e060704022808d044901165b7805503ee12641f9829d00962e3c2188255068a2bcc1fd80450eea) (ReplayFast.packedGroup 6 0x85410082030cf20904045836d09e611e42978add0a9a305c0988c29079a3052058cb6916ea30c405887210fa902c65b4802d16e630c435a8b0080eb00b40c78b7480df1b5c5958a67157a280c3b7405b8b9a1f1202ccb6f1b5a046202ac88b0829012e5ba871916ea0cec5b7819d00962dd402d8960809701645b7871d1e06343c2d18dad03c222740b58eb30096002c5ba8e29132a3094490870507662da402d802d16e61efc5b5805503ea146428f84b909861324693806f1e8237f45788fcf16f23e9c24c84bf07f6203436a8f1700ea14a407d8ebb0e1a03846cc839880eb07745bc84991a7a34ec099813b0c0e0b7c03a405980162da45ba805b005a2dcc0fa87fd009609540908ac7112a0e443098aa51416213446f877480972dd438c8b750676012c5bc805b12c22dd2025cb751856002c016805b16ea2dbc09f8b73154a2da43df814907e62ddc1b580b10ffa1c843918059018e184c3ea83df08e2213402540598e3e2a9402a8b770ed2289c085825506e22a4c02c80f9062905260168b6916d61efc5b9413f96ea063c01640b196ea2dcc037cb6900b600b45b7800b0ed20cac30a82390c322d2c4418897137e02d4391886f1366276c4f4818316d61ff40fb813f08e2042c0a4405b96ea0cec5b4802d16ea1ff40b38b7700161da42918b09144e09540c4805b16ea2d2c391811480b706145b7805b00aa01bc1bb405b96de2da45ba800b0ed2148c1f98317076a016c0bc8b750a4602c20c4cb69005a2dac3df8b72830b1c645ba418396ea02d45a5814682cf00b40c78b74825724642ea812b02bb057c2cd815d15e2073a0adcc2d0e3a0c9a095c27d1f91046638e8b56805b2da45ba802d169618643d08939127a08e204dcb4b0e420b4a016cb750e322dd404d802d12c22de2070c2f901ee3c2c08c402d81363f3c68785a31bd20c6c7598e29132a2dbc6d681e1001606140608b37180a1c145b88dfd16e62f4c7a08b750ed22da44b08fa701562ddc1b5812b01c214943868b6d1b32007438e81cb1d7614ac574881d02b63acc75d8b7316ee0dac4b08fa7111a2a947e7820304023d0438180f913f61f6c2988733005a27547818bbf115a0be44ad84891f223c5c124415b829e097407b8f031e1605ec44782d11e2e3c7c0878f2b1e5a01844d1899d047620b442b85d1044606ca095cb6900161da45ba8b71030a026c4b0850d1f9e343c2d18de906363acc714899516de36b40f080c1166e30143828b73040608045e9836b01623b1c4a78ad101c204ac3868b74825700740a7825d01ee053c7a08f031e1605ec44782d104ed03e624c837505c2216c0f140e1911a2d1c50680090e421a5c07c40ab96d6183405540b186d6223438184990dd2089c055caa516e62dac11288230bda27cc058884916522c644af88070c860d8c1ee409b96ee06141b5822901362de4438800b16e22dcc59584391f4a3acc5b78d0f0b4636b40f08de901822cdc6028ec7129e0c6c71489950e0a143456885230cf237f46f88e071e822dd43b48b69154a223410d8a03046a156c07086dd12fa27545df88ad076214d40a7825d01ee0cec38e80ab1b32072c295895b0b1e3c340bd888f05a217447818b7908723e942918f41043a24647e3828906663e6c2d28f170b2502ae5b489d50ae6200c09587d50809026e5bb800b16e206145b98bd30a46102c1b587870cf22dd43b48b69046a1c345b6809b16de066c1b5852312fa27542058787091a280c0558abd154a30c400480850472037406c80f902ce242c530856103122e22055c8090306090204dcfa71e062dbc5b8800b030a08042918b7504522da43b48b7317a6102c1b58787046a19e44be870d16da3e447a0888d154a27545df8e291bd21c746fe8dad1a1e36640e5852b12b6163c2d181e11be2381c1d8814f1e1a165410e8eb301822cdc6028ec7129e09740bd888f1f32065c123831b132a1c142868ad101ee17240c980ab1f5e026c5ba8b691862056c39087d482b708a45ba800b16e206145b98009168e30c45b481d316de0804291876917a6102c1b58787046a19e44be870d16da3e447a08e291bfa37a468785a31b5a07846f88e07111a2a944ea8bbf0762053c38e8d99039614ac4ad858f1e1a08747cc8faf0b2a3acc0608b37180a3b1c4a7825d02f6223c0cb824706362654382850d15a203dc2e481930156349c4568883033e1c943908fc3070a2e741e781eb054a2be40ad83dd0ad607e42f585370c7634f4126419f96ea08a45b78b7100160614100852316d21da45b98bd308160dac3c382350cf225f43868b6d1f223d047598d0f0b4636b40f08de91d8e38a42868dfd1be2381c4468aa513aa2efc1d8814f0e3a36640e5852b12b6163c786821d1f3202ac6938935115a14d41fc8f170545026e1448f170136067a0c4c1890edd02ae5b7819b111a0dac291897d13aa22b41ea83cd091a03f42058b73104617b45ef8b8f0d7207545598219023e20242798607068602aa11acb6b0c1a0892114c18516e2002c33c820116ea08a40bccb7716f221c45b98b2b16de12542918b6906d62c2411a83f3062a1fbc20c82c1049e2da41f987ef10062ac40bc8242849f2db40cd8aa51406090c15587948487156c5c4423596e62de4595800b0ed208945b44229830a2dc40058b6f16ea2da433c820117a6)))) (q (q (ReplayFast.packedGroup 6 0x2db44e28b6f04020f4c01a80b080bf017c38c8b7480bf017c3868b7480bf2dcc0058b7716d2025c292806316ea2dbc1e987bf06d62db45bc871f01560c0c24c83f3060a03ac5c083d904aa0dc425e805f0e6502ae6878dad1b32072c04b852500c62da429180c1184e14746f38fcf0f7e349c0558b7503e22da2055cf411e2e14347148d0f0b462dbc6d681e1113a2db438e8d990396274442e89211e0602ac7d380459d8e38a468785a316de36b40f0889d16da1c746cc81cb13a22174490881b04160ecc07b8b7516d237f402c895b1d7a197c785817b1e3e223c168812b021e0874173804481832de45b68b6f012e144c5bb800b09d22dd41b583d3006a030418183050e6602c2060ce291a1e168c5b78dad03c222745b6871d1b32072c4e8885d1242025c292806310362de45bb800b006a2a841058dfd1e2e0f4c7e7851309d22da43df8d2706d62dd47d38ec700963c0c05880791e8203dc0658f0b048a2b34099813705ce1bbc44782d10181032e07b817b1e3e223c168810f1e563cb403089a3105a3e440e140c189ce17440af82b502ae166c7e38f911145018e031871916e9018e0318b6d0e1a2dd2031cb7916e22ddc5b7800b006a2dcc04b8b7507a60dac28984e900c60c0c18287330161018e6f48b6f1a1e168c6d681e11be22de45b88b77001600d46fe8e07012e38a4292852316e6038c6cc80591352030459b89210de23c5c5ba8fcf07a60dac28984e91f4e3b1c0d28063098618447c8820514a6012c7818373036e0b2c39087230e3e02c40658aa71e820382031cb6f012e2de45b88b77001600d41e9836b0a2613a406f820313f60c241638add1722018c303820f04261c7c0de40df9bd22dbc68785a31b5a07846f88b7916e22ddc00580351bfa381c04b8e291b3201644d480c1166e24847d385250a463c5c37881a500963b1c78181b716e62dd47e783d306d6144c27483390e421c8c38f80b11e82037c1028a5306e6032c7c882cb154e0382071c70d16e903863ef84e704dd037e5b7803507a60c240ec82c70c7e2b74031842b08620642065cb6f006a0f4c1b58b710a2613a4238845f03f2126c000853103b2021c0f7808106e608c41658b550c8212f4191811105dd02c6391872100162da430c80b108e207e42b4800110b60c82058c2050bd624f43b281d902a62e4202fcb6f0932293c0ce83bd04aa017c2a640ab96de1c7460882eb1d7900b65a1802c812f2dcc5bd8a0d031a2dd203ac00b08122da202dcde916de343c2d18dad03c237c4692830102b501565b78499087e0aa425f4007800e0aca025cec704b101165b98dfd0a3a162a016c9f10441002e5bb802d00aa2da45b98075001601143df8d2716d638a45ba85190a3e27142648af10096032a022cb750e322dd419d8b6f00961434759802d16e6147468785a31bfa05b46d681e1113a30942d8800b00ea00e43828ec7129e2b4402a8fcf16d22dd47c889611f4e0114781837b01ee016c392872101623d042e485d102ba3f1c451888f02f63c2c0a7870d0039016e5ba805516de1c7402d841715ce01d400584af005a2dcc5b4836b0ffa037c5b4802d00962dd45b9805501563d045b7871d12c21434759851d1a1e168c6fe816d1b5a078444e8c250b6200e43828ec7129e2b44781837b01ee01147e780e3023e025c29a84b71a4e14a407d825681bf2a9444687690616132c3ba89d513a6272442d8bb1070e024c10a80f48157185411c80db0155016e025850d1d6600b45b9851d1a1e168c6fe816d16de36b40f0889d184a16c4005807500721c14763894f15a22da45ba80551e060dec07b804512c23e9c7c88fcf00b61c9439080b11e8217242e8815d1f8e228c447817b1e16053c386801c80b7012c2868eb3005a2dcc28e8d0f0b4637f40b68b6f1b5a078444e8c250b6200e43828ec7129e2b445b48b7500aa2234781837b01ee01144b08aa51f223f3c02d8823103220940268d270f8602ac7a080df0616132c37f89d3074a2ae42d981ae80b72dd40168055154a2dcc025888d008a25845bc8f910a1a3acc28e8d0f0b4637f40b68b6f1b5a078444e8c250b62002c03a80390e0a3b1c4a78ad116d23f3c1b5876900b60c2c61984cb0eea3d045fe8f0310aa1b8c1bd84b700da03dc69385c90a5203ec0a78f0b034d037e0168b7516e6012c02289611a1e168c28e8b6f1b5a078401c8b691f9e038c08f8535096e14a407d82568163185411c80db080102ae5a5811480ab01d45ba85230e32015202dcbe10f7617945f9405580b602c4025802d001601d45b48b7510e22dbc5b98769111a2af406f833b16e6015405540df82aa086c08b88ff14c2298c40c88250535016e5ba833b00ea2de45b4802d16ea02c45b9800b00aa01d40258b7916d200b45ba80b10156002a02ac61906d6031c3068b6b175e185c30987fd0e362234552876908e201545b7848d01fa102c33c824101c20db427982fc80ab016c02a87b90e4203d43ea862d0c6221a40d480de80ab18345b5836b0ffa1da418584cb00aa1dd44ea863110b621343ea82070d7e17fc178874281572dbc3fe871b111a2a941b58b730ed2289405582551032209402687c301c2016c07c830b151e1bfa07cc7fd0f721274332872101ea2c1c2e1835917e1015602a833c81c32dbc24684bd01fa102c10b8211041a) (q (ReplayFast.packedGroup 6 0x2ac3918b690182051a055c0ab16d5032e0048b6c81832a6402740ab86d61e9a054cb7516f61d6c0358006814f2dd4002871916dd01e603c896d1505026e1528b7d0569025e38c8b74812b02dc5c240758822212a030c1e703f5017e55e800680b31f6c0de405596d618343bc400d82f60032027c00712c22dd2022c88f0089012e5b48b6b0c1a19ac115404585a201d200ec4ff0ab900564a7872902363c0c4e6803b02f60112003c00716e5003678189cc80131c345ba40078016001c04b8b79001a2db416680a916dd001e003801516d200245ba400d8e1a2dd2003c00716de2da400a882e800f002c00e800716f2025c205800d060e03045b6403b9e2e017a003c0c1002a2da4417800b003a2ddc5b48b79012e0054006830300c21aa41f88b6b0f7e2dc45b6809516ea18344fa80990bda308c02784450d1e00ec7148d0f0b461ec46928007113a37a43788b371242366415b804b0416208c2f187ad1bfa3c5c7a0834f1f4e2dbc6d680cb0e3a037c036809b1f22016408d805480c32dac5ba8bc516ea2d2c3df8b710c1a2a7c611876903fe2124324863d0e42041c49b40458b92011202ac5c9015501162e880a6801b0034291809680772f6c1cf85b5069a07ca006cb750e3238a468785a316d200545b587b11a4a001c44e80970a4a291c6f48b3712421bc45ba860d008a366415b804b04163c0c78b800b003a0d3c5b680cb00da2a0c02d8b6f0e3a2dc45bc85131b5a147c28c8b7706d60f4c2f684e910463e9c4f9813912be2bd4347871f00aa037c01d871f00160ef4006403b9e8200ec377888f05a201d44538f1f139a026c6fe403b80c216d416a803a81bf384c4e383470075032e5b78dad019501d648c85d500c60ad40ab827d00e9032e38e88c481831c345ba401d802a2da44178b6f00162de400e8097059a2db43868b74803b2da400a882f003902ae2e886ef014f018c44782a5114601c40ab409b8976053475e826c812b0f8c14982c481272b5c4ba842080eb3f2414f40719f8e0a7a036cebd15d1018e7e7815e80bf16e40b8405b876605c202ccad10b7501362de8b68809701c45b640458e1a2dd2019c42316e9008624b80fc803b00745ba8b69002a00265b5860d0e7a16340048823168e1d9c2f689f3141a1074390803302e62c4422f8696803b00545b48b6b0f7e2da400a8b6b0f620074714805a803b00540108d0f0b4634945b48b6b0f62001c44e8dad0a5214b442e801d180a012a00ec01d1e82343c2d180151a4a2da45b587b1000e22746d685290a5a21745b78fcf1d8e038c5ba8e2916da366403689210e3a24a4462824504ba03dc7818b69002a2dac0da87ad1f4e3c2c0bd888f05a217440ae8fc71f22228a010cde91a1e168c6928b6916d61ec4003889d1b5a14a4296885d16de05ac01780451c5601b40da802116e1011615c81a4805f1bc40d24021857a17e438e89c7014d0076450801516d627bc5b4860f012e2de45ba87bf1486208c5b88b7709d2007400a8b6916d61efc0058b750c1e1c345b78b6d16ee025c5b884e907a62de42898a430e7a015c1de871f001900765488769065a17b41b1809a801b0034058401596e6007400a8b75168e2c84506881f1286250411c401d802a00bc005809700422ddc5bc82f516ea29f45b8889107a61c345b68513003a08141b9885b0bee2442017c015141a0bd44508b45012e2de40058b6916ea20ec30c85490ece2db4441893b005e00244f382cd13661a5c5f3402f95f22c5457b40218042025c2928b69002a2dcc5ba802f1642283440f894104710086054809705ea2dc45bb8b7900160f4c0718b6d0a260084184832506e5008604b8b69002a2dcc5ba800b16ee1d9c1e984c7095a00840008b9101261c8439182390faa0d6c1f6402185ea025c010801501c62db45bb800b16f213245b88513006a0f4c263853103b2047452981df06e6043408882cb0c0e1c7c1fd402181c6005404b8b7305ea2dc426384ad16ee2de40058b6d0a260f4c01a8b75016100761848a7c802b005438c8b74802b2dcc5ba833b00c62da43df8d2716ee2de4005805f16ea00545a5804317c2147404b8a7d060a38a468785a316de36b40f0889d1bce1bc459b8921034a37c4763890f1f9e3d0438e8dfd1542012c78181b71f2203dc78b8fa71a1e2da42e481a71e1609144ad852b024a14a200ac09716d22ddc1b58b6f16ea018c3fe805f16f2002c1e98b730ea20054181807509320c140a081751551005604a806316d21474763800b16ee0f4c04b836b1a1e168c5b78dad03c22274714805f16f21c7416680351f9e038c6cc881b0396274442e8921034a011400e8929009601347a080151bce37f402c895b1d7a091401080ab01ee05ec44782d11f22069a04ac0e316d901365ba802d0ea22dbc3fe80b50c3222844f38a4f0c2a1fd43918239009a21bc2388569000221a41aa81c51366216c61189c3136e2ec45c380f516320bfc04a40ab9e163c0a022c06316d2025c5b78b7900160b340718e291a1e168c6d681e1113a1c746cc81cb13a221744908fcf0f7e349c5ba87510a3a3b1c5bb836b00be3e9c54f851b1bce2f843658c270d9e24a46fe80591e2e256c75e8245004202ac7a080451e0502ae5b481f116e9018e5bb809706d62dd45bb8b790016017c5b88043012e13a45488b7317a2) (ReplayFast.packedGroup 6 0x2a9438f80c9010a0a645bc8037096600642a64077926200f403b4085809e02fc079407f81122b5203dc00307ae013a01acb75006901de42987e680d32dc45bb808f01bd013601889fa809715c42b3817d0bce245437c404796d6235c5b9400380062dda015cb6b16e6208c0fc8a1f047a161c3d74003801602ac0028b71011e13a45b98b750ece000c5b58b210a4600ac0238b75000600d2023ca5707ae0dac18b80c70716140c5ef89f30e7a02644778074806b2dcc3b38b21127601ea015c02b00062dac5b98b7510461d9c59085ed13e61cf443a858d02b100ce5b58b730bc205dc2b3402b815600145b8808f09d2000c5b58b750a46031c042862304b623a45bc831d0cf2102c1eb836b00be137c1c58029078a13e405b83fd07fe0b6412f402981c20e2a001c0c5009a148c00580bf16ee30c4055800516e223a418e836b001e0f5c2748b7516e62c84001807700fe081c3e382dd03f1000e0268b7706d6002c1eb80ab000a2dc404784e9070e0e2c05780c516da02fc61888e90cf22dcc5ba87670196081c05681a305e607ec0238029015601345bb836b00160f5c0028b71011e13a41c3838b015e032c05681fb008e000c05f88e90cf2148c20d84350172068c10380c516da30c422d8baf14b62dcc5ba876716420a5c14680350906012c01580d9128617ac1c08983050a2de4208818b02ea00cc0ea402b8cea2dd2014c22f005203cc03488030faa00ac0eb8ab115b22b8c1be40cb809a2ddc00580c516da02fc6188b75173e081433a40c5809a02ac0028b71001602fc5bb88e90cf20c74291836b001e0f5c04784e905220544094808900fe07ec469407b96d6188c03d40ab96de1c645ba40a7818607ba007c00f00220c7c161408b811200a2004c0a70011020e0c081aa8103244c551407b96e62dac5ef81ac800f2dd4003870d16d901ce274836b0f0e2dca026cb75000e1c345b6400796ea001c38c8b6e80671d9c5908504804f03cc34780e880470f5c06280310522023c56f8876800f2d2c0038939127a08e2010c3d7000a2dc414880bf011e04a44fb83691156094c30389f903f5001e0118b7b0a46001c0028b71009a009c289840b154a00cc24982fb048213cc351800516e2144c003849305f6008405f82cd1142123414889c1137e17f45bb808f011613a403d8839027a18bc2f88b5308f2128a013cb7316f2009c0f48b6a80672dec5b98b6b13d6208c2f68b77153e0dac2748769038d009e0118b7b004e0dac5bb4027804601345b98007092602fc5bc8b2b16f6148c0028b710522066c5bb805f011e0f5c045815109d215dc1c58129017202bc23189e70f4221944eb8397006601ec0b0809100e602ac2418026809b0134003862316d6124c30c80c7004600145b8829116ee2dec0028b710a260bec205848d0a46066c54f8c230032251c33c8add0e321532026c6250c4e2de4003862316d6124c30c89b1135a031c0118b7b000a2dc4148842d040e0bec5528b7700be023c1eb844910b6013446340338cf217fc04188710a9d008e5b9800516e2001c49d8b4916421d9c0198b6b017e008c4d689b10c4a189c30c85fb16ee20d447d83d711ca10a4552825080472ddc003800516e624ec5a4803316d6124c5bf8b71108a020405f876716420a441eb808b06d613a409485530d4601ec41c812d05e6058406080cb012208b441f827b0045020605f8417099e12c45d68459106a2ddc04083d701c61d1a019cb4913d6188c5b98b7f01ea001c0028b71108a2ddc1b583d7070e216c3b3882303b603340d08b210896061c396803317be24ec45089df136624cc4de8813102a205c22984f504d2099c4028a0515f2151455640f5800a2dc42748b76800f2dd400387110016001c4918b7b174a0d92005c523001502363ba808c81d72ddc171875c81c7236c057842881a72ddc277823301a60e2a070c0af01e1037e01480f0811b0134465407796ee02341d0838a80530e2c01488990f7901ce03b80730459032e039800516e205bc03b8b79019608b2002c0050011008e5b88023003e006c1488161033608b414184d116a9032e5028b5e8183129c2608088816b2dc45cd8090816326fc1f440ab8046007c0f281948153221c5ec409796de2de42a68aa50935025601b876c80f702fc1eb80ec80d72db45c288bb08fe06e2030c0010211017e5bb83d701e1012e0f68060800b00145ba40358172035c04a400b80161c645ba400b809e00d40058b7516de0b343868b6c806b0bd40258b7516ee0dac00583d3009e243c5b9883b16da00d402f404b96ea2ddc0258b6916d62dcc41182ba80bf2db40048b7116ee13a4027800714061e540be807b0161012e027800b16d2031c30c825a80132dd40048b7b0eb601ac003400996ee013c00480970016243c025804f0016017c166870d16d9017e04b804f00160c341b5852307a622d4003887116d2055402f88f91536013a004c0090e322dd2004c007055e00245b78b75012e013c003800b16d22cd41668154801300245b6409796ea025c5bb80070152002c02780ab121e2dac2a285230d5227d45b48b0916de1ff4501833b059a05541398aa514ca03040038b6914ce298405a40c19056230c42688c10aaa08e205aca630fc204d2055cb770e3202a40278523009e02a45b780cb00160c1c20d8419016a))) (q (q (ReplayFast.packedGroup 6 0x13a4148808f16ea0f5c063860d0c4621dc00b88e3013e27ea011c06100ba2ddc5ba87210e460dac01d8b6f000a2dc4274804f07ae023c1c5805f02a225844f98b7900d21da45b98023017e1a640388099006601cc4378046804701745bb8b7500762dbc0028b7109d20dac4b08b7900d22dcc016871f00c21da45138203111a1c843918c2b00be216c02783d7011e0e2c014829102a22a94031858700462dbc0028b71011e05445ba83d700ae161c02881c116a603bc08183fa804701444af81c1007a3144011808d039218440a5807300962dca031c5ed13e61a14325812e80a313a41b5806916e617b43b483d700660142030cb7510462dca028c291011e0dac5ba83d700d61a6401883c501e604145ec403396e627cc1b58b75013e02941e4897d00e600cc5ef86b700e900ee38c8b74803b3c0c00e84ff02f600ec447805080bb01745f28b7480bb2dcc5ba87210e46306202ac9c1137e026a028c2b100c500a65bb808f09d20dac1eb802880070ac478f8a15000500f601e8b770f5221dc43c821f076e0342022c6f30c9a039a015c95b0dde00744dc8044804b2dc4101807d0176021c27480290e8d00660028b710016001c0568b6d0032124c5bb836b014d00660568b6d000e00145b88b6b00320c7418f8679010a2ddc005800516e20a4429183d709d2004c035806101121b4c02c805d0d32033c1e280d700490066005801907ae2dda00cc8710056148c005800716d60144042850313ea00145b88b750782030c06380d508b2015414e8b73003202643b48bd317be014e03a838a805702b45b6800b000a2dc40cd806f0c0608fc5b580850152001c5ba8aa51406014c5b985230016140c4fa808b000210643b1823900aa037414e802a81170b0c5bb402b815600aa037c00516e202b45b6800b0a46001c5b58051010a140c5ba845d00aa0a745b98b6b0016022c438806f16ee161c03a83d70361022e5b58823011608dc0e68b7680a302b45b58b6d0016014431b8057161902b63868b7480c3148c005836b09d2003c03040ab96d62dcc41180330c3a0cd2054cb7501b6036411c40a78016148c56580bf16ee017c1eb808f09d20164372894d013e00a41c583f700d6097c05c837f08820b5a042c08503d22dca045c52300161cf45bb80bf129a004c4748113173e19e4125401380260dac27485230402018200bc08b070d0046008801701d5028e14a865501d90286104800a813719b45b44095812a2da204bc32d16e90226053800a80bf017c00540718d06002e005804e80c7228c001c5d100c601c4001809a810b0de44a240839b5a2dbc0028712810336b45b780051bd209aa001c1650006055a00cc003003101ee5908b7a808b000c02240638006018a00ac0030029010e001804280d7000c611406980062a42033c0031741018600188ae80b3000c2bb405580060902020c94116f500d64a18b7a804b0dfc05180a080332dec29181e916ee0de4356800f08b100265b98b6b0bc2020c2b34003941a00d45bc8019000622340048b75168e013c38c870d16de2db40028b710522009426784cd098a12c43cc868315862a945b98b7700be0f5c04787e30da6216c1e2838b0052022404680671292058c4fa80691212241c46e874715f609cc5368054804b00945b98b21000622345ba8b470e1a2db4027871916de00145b882910ece2ddc04780b506d60f5c078885b09d20e2c5148ac30e461c8433e8bbd06b617dc57d82390bd6260c5ad81bb0ebd00965ba8b731642000c5bb836b0e322dbc0028b7109d2013c1eb808f071600a401a8a130e1a2db4148804116ea000c5bb836b00321c645b7800516e213a402783d7011e00a40788025013a097c16b82e904c10106217838d098203040be889903f6112c01b8b6b05e6021201ac00316ea2d1c064402596e62dd400c8003111a2d1c0278a0d0e321c345528a290e421c8c5b78b6d01ca237c4798b77000a0f5c1b5815116e203c42b2808f10b6023405f80610d3100665ba801916e2001438c8b6e80332dd400c876716e500665ba8019000a1c645b7401996ea01ec001804f006a2ddc1b5873f07b61dcc5ba870d16da00f400c808108d605a434c80f300ca269c1658607004a058452c8058804b000c02783db006a1dcc4d38b7705960dac39f8b750e1a2db401e8019010211ac0b4869901e601943038041004a0c8c38f81b8804b0024001804f07b62dd43868b6d007a006404081690d3203cc4d38b77059607ec0a1802506d6301c26480d300d501ee38c8b6e80d72dd43868b6d016605a438f8145180e147c0354035806a2dd45a38a0d15ee2c845b940358032000c02783db16ea0de45bb808100be13a404782cb071600d45b6803d02a21a64079806500f60c3c1848b73009207443a3833f015101ee001804f16ee023c004837907b613a41c5801915b62b9402f803516da02040a8869907821324552837c806b1c345ba40198006013c5ba80190e1a2dd200ccb6d05222dc4002871916dd00265bb800916e2000c027808f09d228345a2836b006a01ec0148b750e321c344508b6d0032006c00f8aa5125e1c7c04b40198006013c0048b7109d2023c5ba870d16da05a4148836b006a01ec01480770006013c01a800916e213a41b5808f00f600a41798b4516ea1c345b6829111421c64078885b12de) (ReplayFast.packedGroup 5 0x19dc000886b00ce01ac188400996f201a45b98769040619e4411812317be18245cf80c7013200240fe886300a500365b88005800a2dbc38c8b748007000c5b6870d16e9000e4468b7512c20174714803b01022dbc0028de91b5a00346928093166e24843788b6b16ee2dd40018aa50e420dac5b8805f10b613a402783d7011e0e2c01482910e3a00540008011014a027445e8eb316e637f43828823003a0ef47a0801712be013c01b801b012a01143238744803b2dbc0028b71009e0a4400e8b7316d6013c5b7800516e20a4401b802712bd007603f84b9072210bc04881fb00ca03cc05189f6802b2dcc0068b6b00ba2ddc5ba804f07ae00ec5b7800516e2023c14881510d320054306836b00be216c5528823003a017401d8b6f000a00345b58b77009e0f5c5b8808f0522054434c801516ea208c306864d12bd00764fb802712bd005e0028de901261b047d38b7d16ee2dc4274804f011e3c0c3ef807f076212e438682f9085e3664048887f151600fc2958f17005500565bb8b7109d20dac43b89fb002d003638f805d16ee0dac01d8b6f000a2dc402f885b09d2013c1eb808f071600a41488aa516ea02fc0948b7300fe1da44b0800d1a4e005402e8b7716ea00ec5b7804f000a0dac5b8805f07ae25840068d2716f2000c0478029052213a41c580bf025201fc25c84c30ed22dcc38f8aa50e42147c28c885b0002004404e88bd004210bc424813d014500564fd803110ee29fc04b8655004100365ba870d00ba38a4027803b16de00145b8802916ee0f5c14880bf011e04a43ef8de906d637f46d680930d820ec400184e9071601fc25c84c30e3e017c38e8d99151614ac4ad800d00ba38a45bb836b00762dbc0028dfd0102013c5b8802907ae0a4405f808f02521f7c5ff89211e0601b403c8fa716f2020c15c820b0006147c28c805f10b613a41c581511f222a9400f88ab024e0a2c1ca807713ee1edc75980b11e820072006c60703f602440b0842f037e0274026400380ba2ddc1b5803b16de00145b8805f10b613a402783d7011e0e2c014829102a237a40408dad1f222a947148b751e06008c5b58d27111a02fc012812912ea024c6fe80a10fbe01fc01c86c11d8e00bc1d8850d12c206dc5bc8fa71e2e016c00a802d03320124759808d0e5224344e6800d091216d4001402d96ee2dbc00283d706d600945b8808f00520a44274838b017e04a403f805f10b600b405f885b000a05445b8809f061227ec02a8020805b02f41e5804900420d4c0588b5301fe04041fd40158a1a013c0478aa51e82010c759808d15d60052011c05d00762dbc002804f00462ddc1b58b7100be)) (q (ReplayFast.packedGroup 2 0x2dcc001800b001200140038238800300045f2400b800201ea004c00102fd001e0008040800b000401a4003868200060018b77000e148c1b5800b001e00040028b71014d00060068b6b06d6148c005800f07ae2dd4274808f0026016414e80090a460dac005800f00b20a7400c8b6f15922dd45b986df047a) (ReplayFast.packedGroup 0 0x600045ba400396ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8200090a000000008000000000000000010084000000440000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8200090a000000008000000000000000010084000000440000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8200090a000000008000000000000000010084000000440000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [54, 58, 86, 91, 100, 171, 205, 207, 212, 215, 229, 235] 0x8200090a000000008000000000000000010084000000440000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
