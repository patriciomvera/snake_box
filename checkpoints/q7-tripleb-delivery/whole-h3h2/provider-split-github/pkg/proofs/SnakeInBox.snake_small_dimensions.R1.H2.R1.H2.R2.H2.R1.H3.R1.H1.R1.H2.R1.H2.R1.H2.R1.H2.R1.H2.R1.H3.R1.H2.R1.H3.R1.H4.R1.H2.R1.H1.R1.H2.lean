import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16a2744c895) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe618c29833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f478881)) (.fork (leaf 0x1111a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a473869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x12622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1d436865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x13e2744d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x106a0b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e27c4788b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822e45b899) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe619c31823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ce394718a3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x73066)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a23346288d)) (.fork (leaf 0xde1b43584b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10e1ed)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15626c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x17e2dc53837) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc33827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3983b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a228448889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1c61ac32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x87)) (.fork (leaf 0x1d22a452889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622b454831) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10e1a1) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x12223c46889) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ba354668c5)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1ca1b434865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b22644b889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3346284d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2744888d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744a81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c69857)) (.fork (leaf 0x1021f42e83d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459893) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625c49883) (leaf 0x138840))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb355f2bc)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744a815) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x2023c460881)) (.fork (leaf 0x1722a453889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18624c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d432825) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e2744d81b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021e43a859) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1ac2682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10f1f5)) (.fork (leaf 0x1c22844e891) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x11018f) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17a2ec568ab)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1b432863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x114197) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x1131ab) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1da3446688d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12689c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43d85d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x15a29416825)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de33c6388f)) (.fork (leaf 0x108a0f) (leaf 0x129822))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16625449883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb155b2b4)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c2344668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5702e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b633c6584b)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da394668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13623445883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc53837) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17627c4d893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3646a855)) (.fork (leaf 0xf61cc3585b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622b448831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15629c51883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224446889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219422825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea39462865)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x10f1d3)) (.fork (leaf 0xfe1dc33857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x18620c21803)) (.fork (leaf 0x15a2944682d) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2b44680d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043f861) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb5563234)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023e470881)) (.fork (leaf 0x15229c52889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1b432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021e43b869) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422744c821) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f636c6585b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe61ac31823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1111e3)) (.fork (leaf 0x110197) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x79072)) (.fork (leaf 0x10f1ab) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61bc35863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23646a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce324638c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x14227c1081f)) (.fork (leaf 0x1101b1) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be33c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746a89d)) (.fork (leaf 0x12e25449883) (leaf 0x1378be))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1d239c728e3)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d439865) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1d22c454889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21e434865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e25c4781f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646b859)) (.fork (leaf 0x1922a444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1762744d81b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c456831) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3384f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15629451883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16224447889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1be35c678c7)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xea1a432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1722644a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc2b837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12620c09803)) (.fork (leaf 0x15a2ac4682d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce33c63847)) (.fork (leaf 0xd219c32849) (leaf 0x123896))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be3646b857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762dc59893) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb4561234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be35c6789f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x85)) (.fork (leaf 0x1622a452889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1d239454869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x15224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xca58d240))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea35469855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4568a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be344678c7)) (.fork (leaf 0xda1942682d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x11318f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec5a8b3)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca19431825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea39471865)) (.fork (leaf 0x1422644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b45582d) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x114a27)) (.fork (leaf 0x14227c4e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422744d895) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f43a85d) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xde19c17827)) (.fork (leaf 0x16e2d459833) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021c436831) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ba3546685d)) (.fork (leaf 0x13625c49883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb255d2b8)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d45683d)) (.fork (leaf 0xd619c31823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233464851)) (.fork (leaf 0x1ea1d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5d03a)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a32c6288d)) (.fork (leaf 0x107169) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4781f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x13623c45883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2dc59897) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a32462845)) (.fork (leaf 0x1ce1bc33847) (leaf 0xce595242))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee39c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea35462855)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x112a23)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a224446889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1be36c678cb)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023045f8a1)) (.fork (leaf 0xea1b432845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22e44c889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f45682d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b435865) (leaf 0x12781e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043c871) (leaf 0x132834))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1942a845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc78881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb6565234)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e478881)) (.fork (leaf 0x1171a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433829) (leaf 0x124818))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c64869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c4b857)) (.fork (leaf 0x14622c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda19422825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235469855)) (.fork (leaf 0x1021e43b875) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1da1b435865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4780f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17a2d4568a5)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac31843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x10d197) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233448851)) (.fork (leaf 0x1ea1d432855) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x7506a)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da374688cd)) (.fork (leaf 0xf61b43584b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x1962ac45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce19c23827) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61ac2d83b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1422741081d)) (.fork (leaf 0x10e1b1) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13783e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c6b8d3)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x4e01c)) (.fork (leaf 0x1722c454889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23646b899)) (.fork (leaf 0x19226444809) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1b23542c855)) (.fork (leaf 0x17e2e45b897) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1101a1) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x14224447889) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1da394668c5)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xea1a432845) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1422644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11620c05803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3346284d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19a2b44888d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf21a433865) (leaf 0x123816))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744681d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762dc598a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1d439833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1141fb)) (.fork (leaf 0x16a2b452825) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16626c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11a804)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac32863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x109151) (leaf 0x5)) (.fork (leaf 0x1d22a453889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x19e334658c3)) (.fork (leaf 0xe21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239464869)) (.fork (leaf 0x17e2844f897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb215c2a853)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1762744d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea35469895)) (.fork (leaf 0x1021e434859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1b43282d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227448821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x11218f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1722dc5a8b3)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca19431845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea394718c5)) (.fork (leaf 0x13225c4a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b45588d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10d1ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2744688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43a86d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2d459893) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c437869) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a625449883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb1d5c2b6)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5a034)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba334658c5)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646b899)) (.fork (leaf 0x15623445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b837) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e22c456831) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1662ac51883) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16224446889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba36c668cb)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x118a2f)) (.fork (leaf 0x1ca1a432825) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1111d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12222408809)) (.fork (leaf 0x1da2b45282d) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43582d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f891) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee35c698c7)) (.fork (leaf 0x2022043e861) (leaf 0x107607262))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xba15426845)) (.fork (leaf 0x1111b3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822f45d89d)) (.fork (leaf 0xce19431843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e460881)) (.fork (leaf 0x1622a453889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4d897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d432845) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3a473867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43a869) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1822844e891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x10d18f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee39c5b8a7)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c61cc35863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da394718a5)) (.fork (leaf 0x111197) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1121ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61bc3584b) (leaf 0x12681c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xda19416825)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746689d)) (.fork (leaf 0x13625449883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c61cc32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023846f8d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d439855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5602c)) (.fork (leaf 0x1d22e454889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a432849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be2fc4f897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x11e23445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2e45b837) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d81b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235462895)) (.fork (leaf 0xfe1ec3583b) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c456891) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a224447889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39452865)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1ee1dc39857) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b45582d) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b435865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f899) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19a2744680d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c72869)) (.fork (leaf 0x13a2544681d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c63897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc59833) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16a2644a893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xb4d62234)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xd619431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10e195) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7)) (.fork (leaf 0x1722a452889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21c434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4781f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c6a859)) (.fork (leaf 0x19224444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de39c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x11718f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec5b8b3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xea1b434865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635469853)) (.fork (leaf 0xfe1dc39857) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1181ef)) (.fork (leaf 0x14227c4e891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744888d) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2744d88d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021f43685d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1762d4598a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16625c49883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb2d5e2ba)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b817) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234466891)) (.fork (leaf 0xf21d432855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x3543a85d0ae1582ac4502a) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba344668c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x109147) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023c440871)) (.fork (leaf 0x16e2cc53897) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xced96242))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16228448889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10615d) (leaf 0x1b235c6a8d3)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 85 [86, 87, 93, 69, 117, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023045c8a1)) (.fork (leaf 0xea1b432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0x12789e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e27c4888f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c69857)) (.fork (leaf 0x2022043c861) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe15c27847)) (.fork (leaf 0x1722d452895) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139842))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xb6d66234)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9e0da8b1887c31f2c1e643cf91f22f5c47e43cd9212240c13443cb8b66242446143c78cfe2c4a1e1c68316250f0615c8260877f04b40978264877b0cac1948260877714743c243b986420c7c1304327924a0c9a17cc2f705f209921dacfb11f810c361868e0a87670c3470443af861a381a1d6c30d1c090eae1868e02854b0a946904377854a347a1bac2a51a390dce1528d1a86e30a9468c42a98552344a1b7c2a91a210dae1548d0e86cf0aa468643658552342a155c2ab19e90d861558cf286bf0aac678435d855633ba1adc2ab19d90d660058ce486870b64646434185b2322a19fc2d919110cf616c8c8686730ac463542c98592316a19ac2c918b10b2e1658c4c85e70b2c62542ad987a0bcc1568c2e86670bcc615433196221bfa197cb110b8902265858088865b272c5ee89ce864f27fc4e443238d761af4598431d90b629cc444431b84da17fc49685f4862f049458a43139c3a21d470f430d9bfe0004700430799ee1bcc67c43038f6a1edc3dc87bb04d2247c4908b3085e306cc58c4177961e05d40bb42d3962a048401481268587020c03f42bb98c63194157c60916350aae674826f19d50aa66838d0902eb2c640ba86fd16410a9e67b8b6919f10a9668a82891a2d037e32a80df1639045666a8cd3194e2d8c6544111997a044465f400b8016333c65e8cbf02fa002c16a82d9199e045463e8c8d193e002c16c82b1199e04546688cb5196e329c6548c9b19160c0c63d417d99222d846494115997e32f46398b5518e9002e183811505b2323c16a8c8105a631c41648c6102fa0a9c15482ab055e0a940058fbf1f7a2fc2005c00b17fd0a961528c0c855f0aec60b42ab855e3092154c2ab18690a9e1538c4482fb0b0c629411585b20b5415882c90596328c6528c911926323463e8c7f18e631d46368c5b189a045415682a9185a30bc6148c1d02fa306a08acc3d186e30e408a82f0860f0b6416a82b1197232ec6538ca905f6327c6468c7f060731ac6318b4f18c90bee6548ca719222d7464942f385e630641358c1a85e70aa460e42f18d262c5216ccc8304ea321216ac2b105a631ba158c2d505b20ac415682a9187e310461c8c2d185e30a460e817918350b661658c4e85ab0b2462e42d385a60b2c1618c5085a70b2462f42cb988e000c62442c998aa09b462b42c3854e0ac462142a785560a9c61942ab855e0aac61142af85760abc60a42bb85760b0c7de8fbb17dd0b0e0058bfc85770a9460542b1854e0ab461842a785560a9c61042ab855e0aac60942af855e0ac47dd8fb917d90ac60058bfa855f0a9460442ad854e0aa460f42a785560a9c60842ab85560ab47dc8fb717d50ab60058bf885570a9460342a9854e303c15482ab1f6a3ecc5f342ab80162fd2154c2a518050a9e15382a91f6e3ed45f442a980162fda153cc05054b2c3c600400b96162fca004c009174a002a151c0091746002a150c0091742002a14fc009173e002a14ec009172a002a003c00916f2002a002c0051682001a144c005167e001a13ac005167a001a001c0051676001a000c0011672000a137c001166e000a136c001166a000a135c0011666000a134cb11161a2cb2132cb0f16162caa131cb0d16222ca2130cb0b161e2c9a12fc00b15fe002212ec00b15fa002212bcaf90015093e570800a849b2ad4005424b9566002a123cab1001508fe50c800a8477212c00142379092000a11ac845000508ce420800a845f20f4005422d8e2a001a115c713000d08a63888006844f1c3c00342258e0e001a111c705000d088636f8002843b1b7400142178db6000a10ac6d90005084e36b800284231b5400142018c7a001a0fac63b000d07be31c800683db18d400341eb8c66001a0ebc62f000d07463168006836317c400141af8bde000a0d6c5ed000506ae2f580028353179400141a78bbe001a0d1c5db000d065e2ec8006832b175c00341938baa001a0c4c5d3000d061e2e88006830b168c00141838b3e000a0c0c59d000505fe2cd800282fb166400141798b2e000a0b3c0070b2a00120afc0070b1a00120abc0070b1600120aac0030b0e00020a9c0030b0a00020a8c0030b0600020a7c0030b02000209bc0090afe002a08fc0090afa002a08dc0090af6002a08cc0090af2002a073c5750011038e2b8800881c315bc00440dd8ada002206dc569001103662a3800881af13b400440d589d60022069c3ff001103461588004819f0abc00240cd855a0012065c2ab00090326154800481770a9c00240b9854a001205bc2a3000902d61508004816709bc00040b184d60002057c269000102b60c480048157061c00240a9830a0012053c183000902960c08004813f05fc002409382fa001203ec151000101ee0a7800080f302ec00240778172001203ac0b7000901c605a800480df02cc002406d81620012035c0ad000901a6055800480cf01f4000406580f60002031c0790001017603b8000808301d4000403b80e2001201cc06f000900c60368004805f01a4002402d80ce0012015c065000900a60318004804f00bc000402580560002011c029000100860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ffc58e44818d4a2c5223dc7f916390d7e3fa8b1c859711ec2408b2e8097012c2dc8b1682fb0d7c0be8cdd19be335466981150afe05f466e811519a6335466f86b5162a32fc6618cad0596324406f8c928aff2c4c09a8b15197a330c65682cb067f32443328c9282fb15fc19f8cbf197a05f419f8cbd0b2a15fc2c982cb195e325419e854305760cd417985630666309c5a28c288b2b0cfc65e857f162632a46568593059505f66538cad02fa0b2a2c9cc91018e324a2c8cec109da3b0a0ccc199162d163e4ed86530659163615f82c504c1162e590853d164205cc1584589963205b4178458793922f6c4e744d9964612bc5758b8709b1161658c8169037e06ea21acb1504a60164090440f940e223447e403b881e0982016c03b005a10d2093c1271629160e5918b87095d158e2b18c3a867f0cfc663451b8a363e122c0c51b1f0515fe19f8cc885770aec63345438a8631da2bec1c7163115ee58d86050af32c6c3dc87888aef369c3de8da88aeb2c6c3db86ed0f1915ce760898f1d8515c60f483f70d3e048a2b7ca03162915b66f281e91bc515ae6da8da716ee36a22b4ce6f121639c22b2cb13020a2d6408145098cc21fd226cc89913910e9e55384d916410d6614c846c868305cc235406180c2170c58a41b983722c6219cc1e9105a2c6458a84e300be0bc212dc16f163109461418519089d07a60f4825104b62c62128c835162907a658e825110722c520f3c1e903ce098217dc61d0d410b661d3898f163d0b5620584bf089d0ac62718508855709ac2d242a996361e345e28788854f1bac3c242a58df21edc3d5412b925a24ac1314111962a0c5c5a9812a821f0e2c1c38b2e81cb27345f089c880170a9c2b282a505520b2468282ab06820ce400582b105aa0b646728cd319ce324417d810f1926324466a8cd318c63194072866d1625043e6358c7f0222324c6488cd519a631cc63a810f0d0e2c52088cc8d18f6322c6508cb50222332a19cc33919360d6408a8cb086830d6408a8341196a33340058ce68acb348c69642a79a8234fc2b28d2f054e34c22b2c2c91a020dbc1bb83619a4634aa164c3610aca0cfc66682c9068232da2b2cce3067e331c65e8cbf19c233545b28cd2867f0b246598cb105f60b2e1568c9685930ab419c8c9c855b0cfc2b2856905920b2c2b182ac8ad30aec63445658a8631e22b1c563162a30dc2e18c388ac730dc0308c388abf37c40038df28abb38ac0028e2c8aaf38e444c8e3a8aa7154c58a8ef707ee3bd22a9cef514263bda2a8cf5708ce3d6228dcb251f02146c7bf454d9f420a8c7d143439f5200247d54341867232841a1854305aa31f219cc3410a9a0aec19c454d8a8631ea15dcc631636319415d808716250c4e70f831316420a6c70e43fd88060ff22a5c6f10f09152658c84d70a8a0fbc2a3c16b037e06e22a2cb19038601441f3454398e6028c63a453b99a6335436586c504d114e67348e7d1cfe39bc7388e631712396a0dacb1f061e09dc1a741b3963206cc04f81b48a6f09d4132452b85260afc13845298f721edc1e645218f162c6a247cf3b091e3cf228fc50d0f9a10fa28ec95f163d143e3c18b1a8a1b1f3c3e983cc8a170de405b837e8a130a64232406180c22c62283c4c1081a113a282c47508ee0992211c42508460982263c4bb098e2cba0e8cb150d4a0744350450392c22c7a280c6c70d922cc227eca7514e229bc53982690d821b0c59844fb9e7629dc79e44c3935226bc13444b993a22f044e9446789862c8a222c161086d0b1e16384ae845b2c841488475006f11b45b68466806b0c44116402593ee28145984023806a008c59284fd1645008e58a8b25006e2c5c01a8b13005e008c012826b1632111425c812902562c74418881116462c742ae855913be194c1fb87fb09f6273227ecb130aba15644ef8647140e22344e644fb8eea1dcc27bc89104c5138626a84e089e720443fb44ed933e266413444eb96d606da273cd5d1ae5138614c82f4825304a458a44df846a08dc45f44cf892a2cba265cb1903762db41f344c594ca2f5c53444b9962a0924095422b962e088c11587ae896b1ba437044b39ed60a7c7b644b19d820e3c76144ad9e763cf45418a8504d112ae58a8253025512a60958b148147028c30f8b1489433a4c754448b9e020a7478144559f16122a222c4451645049658a8249024911165928b19088a00dc58b8035162600bc01180250aba15642ad8b1d13be194c446881108862c54092825b0ff61d9c58d444588aa00d45898b23088a2c92112c2251f29122e1128f92889b113458f44458ab21574222446194e229bc598445f94ce2c82109c23b042508a61148b16845708ac113873e8447088c58b422d8a32141a114c22d04521cfa22acb53162911361a58b7d0699112e58c84dd07cd112679d84791e7908967c782a11f21088e11182250e7d111e4ef8442888b277c4468442837706ec58c44438c8e110650389cc887f24144838b30887b21d459042138426098a21bc45316fa115221ac17309ae06f2219c8f717b223d2217cb131022105a215c469170211aa214c2a10a99109e2838b24882f2c4c4ef86530cf50ffe13483cd10ce23f2043c0870c162c7a1fec44f08ae02a423a826487eb2c640b984d705e10f0615e83c087e305cc23243ef871a0e2413243e9954e) (ReplayFast.packedGroup 6 0x214c29541cf943e1aca0e4c1c9039e0fba35eca7314ea09a235dcb1904820fd235cc2af16251ade0f482450bad13ae58c84eb07cd1ace42b852a8077103401d42418482095459746b1963e1a8c349808508991abe13b85d08d5b05840cf46ab83ca078c13046a984f61742353c1e9048a0d7a352c8291006175a351c1bf03860fba118c231047a175a350c16d0b891a76210841f04c11a4e0df81c304c900de01b8b208d1f2c5c02381c3033900fe01f80328d170f6c4f68b1e8d133b3c76884b11d6a3a5c7504687963e276428146838e7a1cdc2ce4107962604345a681068d0312fc15b84ae875b3c4477683ac8cff3b1c76c467d9d3a3ada33dce9d1d6119e673a8e8a86270c4c72f46779c96397a2afce4b1cc9155e2af85568c5336b46e146279b5a3722311c2e71b2d18866c18d968c3f360c6ce407380e635ca1adc35b1a9d186669a8d4e8c2f0d6c6a4460f9a6a35222b6c55d0c523b222aec3ab0c4e3aca1d5c3ab0c463a7a1d5c3670c423a321b3c3350ada39da19ac3130aba3982189c313066a0d9c1d58e1486270c4c72643358c1a0cd430f8dda8c1b182c30c8dc48c17158c30b8dae8ac70b9c3078d9885cf0b9c3068d8485cf01cc3058d7480e70dc42b18d5e80a7006400d8003162a0efc029812905ce01ca1b8c35b06e2352a161c26d00220ee4161435b86ca0d6c69b462590360a8c4f48a9b15822bd22e7c83b0b9d172656e893a8aa32b74380454d95e21b4a2a0caf10c49146e57885c889d32bbc3b1449d95de1b421fdcaef15410c2e1fd830a811f0fec047436f89d21272045c54101150ab6156836e85e70ab466182f30aa2336a1b2c2ad06ca153466244b38966146a2a9c5530a3519d679c8f488ce73cdc7a446719e723d1a337cf371e8d19b678b8f268caf3c5c79246559dca0eca325cebf1da9192675e8ed48c873afc76946419d7a3b4a31fce931d5518f67358e808c7739b474046399cda3a0a31bc3751cad0c366e7830c8c6b374418646339b4a36e2318cda31b7118be6d28dba8c5b35ec6c7400b801635aa1bbc00b1ad10dbe6618364855b0dbc1568c9886df325465743439f320d0a1b0cf991f3905f60be8d52866705f46a8400b82fa002c6aa42c9866634e20bec62d06c20ddc1b7817d0592340a316c3331a7918ae1998d3a86873e6c1a142259f1a089228dcf7b0a3516067bb858089673d5425945539ea612ca2a1cf4f0a850ece77983b2875f3bc41d7448b9dde122c2a98efa8917122c78346299d5e189e74d86239d121886739856d9cba15761898e4886eb386c1ba43739c320dca1b5ce1706d5155e709836686270eac2ab855d1c220c4c710455d8aba38ba2abc5571c790c366f0830c86bb377c1ae433d9bba0cf22afcdd906690eae30f83ab0abe375c2b68de68abf157c6fa461f9b8218666d586179b2a183e6c0860d9ae2182e6ad85639a8e0dc61ad8d3286cb3364179435b8aa2158c1b8836519f6335c1ad45639a4634922a8ccc10a9b325465542bb98520aea1dacc2705750d0e1da83430a9a3e9a1a1c3431f5d0ed61da85510a9a3e922a8c3431f5912ce2598f690aa23d7a259c4b31ee5150e2a18f670aa23d722a1c4b31ee10ece1d985531dfd0ece2458f0a875f0ebc2a98efc875f122c78443ad875a154c77c43ad89163c121bac375075a0c4c71443ad8aba38da1bac5571c890dce1b983750626389a1bac55d1c690dce2ab8e4286d70dac1b983131c490dce2ae8e3286d7155c720436786ce0dac1898e2286d7157471843678aae38fa186c30d06ce15b46f743678abe37f21aec3b306ba15b46f6435d8abe37ea19ec3af067a15b46f5433d8abe37e219ac3ad066a15b46f443358abe37da199c33306ea05f467f836a8667348c69442f385e60dcc1b3835d19f90bce6918d2685770cf42a182bb066a0bcc19985628c133d841d38f6287ef284c1fb8b1482b309bc0b681588a57000444a886f1099140659087950f2229821accb210a620d62204c0010a55026e137840902ba056203fc26d017e026c03f4035806a2c9225ac26f0969111623b844489fb29bc538850109f909c60008279080e09c218ec005063918161bf8b810701180e3338771063517e61c18b5306f917d64e58bbf13a517ce58d878d17661e2a05ec275017911962328b208be31e2458d45ef8f0e2c6a2f6c78d163517ae3a48b16868f0d1c58f45e98002213214fc29f1571179e5318b208bcb29ac59045e394ca2c822f0c2a115c9177e00288888bbb2984590410982122c4a2edc67b1625176633e8b128baf1fec58e45d58fee2c722e9c963163d0cc60ba83308ba3000413845cd81462c4431045c584de05621a2c345163d0d261a48b1e86970d2c58f434f869e2c7a200c29d08010d361a68b1e8b870a2438c45bb84da01fa081c103162504360868b12820b04145894107820e2c4a085c10b162500ce1358032836f06dc58c42b3800a0aca236c46d164111ae2358b2088d311a459044ef853e13ba0d0c1a1162d066e0cd8b168b73000c039419d833a2c5a0cfc19f162d12be2578b228b5f09bc3704267800e099a2d4c745162d169639f8b168b471d1c58b45a18e822c5a2cfc2a315e900260048afa8b3b1ff458e459b8f0a2c6a091c123162904860908b148b331a9c58a459784da17d22cac6a11629164e3548b148aff))) (q (ReplayFast.packedGroup 6 0xefa25bc4bd096d15ae6db856b1b26366a149c293061e1aa240ccb1310321bce58989df0b6a1762267c9db139510f679d8f3d091e133a0efcda7087a36a20eec1dd03be2cba0b1c1630de62c5a3f9c0bf0182098223cc479092e2c841328a830fe521367708f33075e212e3c58f2090930a642fc484789ba0bc2422c80d152a167a421cb7b0695210626e8680907f2c8426b8464907b2c8426b846a890f121c53b8b20907719a4333826290732c7c140881a906f04845ac8122906b27844ec834a90632c7433488049057010c3ee482586fe2dfc1be481b963e0d3c5a68348902f0a0413244f3963a162c279480582a6053c4028b1c902b20b43d3481381420dfa407c0a116291ae640586070bb5021e04386b88ffb2c5c26487fc900b20242c585d48fd71fac58c47ff80060e6413247fd809206623fdc16f08c91fe65478b308fe7000c134471590e217a2335c6530cd61c543f947f7963206dc5a381b88feb194c4ef89ca8d83224436047f3962601141eb810a8fe327844ec83468fdb2a1c2ef47eb80a21fa612982f08fcf198458a442f962616d421747e38bae07a40dd47158ca6198438a8b128fbf2c5c0b1819c8fbb2024407819a8fb3028409147d7862e01ac09047d5929e021c1a547d18fa20b4c2858264818f031c3328b148fa715a473c47d1962a04b404b81268f9f0664053819a8b272c542408bb50b251f3644689df13991f2e0988133165d1f2618782970d5d1f1e068826487b70f241ed888d09711f1608a83650e9632f23e1c65d0e3a170415547c1963e0d145c583468f7f281c33089c88f6b2c640b581bf036d1e7e14482688e1716745e0857e8cab279c4f88b3085930c1c6a28b19162e34c439482c91a9a3582304c70b0ca90eb6304870b0759122e385848a8c570c1c315455788e6155a1b5c47306d50dce23983728c6f11cc31b4333860e0cca316c30705910d6e15d830706b505f6183817c87570aec239830707563ac219ac30708e60aec19a431385760c1c23983128c470c1c15d86228ac70c1c15d85628abb0aec23983070ab90d9e15d830708e60d9c745461785760c1c30b460d860e0aec306460b85760c1c3058dc280e70c1c15d807286e30c1c15d837086cb0c1c15d8364822b0c1c15d811485cf0c1c15d82e71b39154e005862c876b0ed42a944b3876a12ca2a1c3b50a8519b6304866c8caf182432b43af8e160eba1d9c70b1dce0eca3c6c6091e251e2e3048f14850b218c1428b1e8f1305c42e24787852e0de221ec7d50fa209a214dc29b087904260858b4302111e1626b816f05e11e0e1c9839b165d021e0438b1a8f03335435a8cd285e72c7c74c84b105e51dfe15d83071a8a01ca3bec9ff13a91dee44989d913951de659184c9095d1dde0b981b88e7f0ed479a873f0cea12cc2a18775844a160422a87648edb1ea45e587a68ec72c84262887308c22a942ee472f8eda2c6a244ca7709122c821bbc8091635002e18383770e5e350c387876300151cbe199800a8e1f1ca4697460996463c342088f0e860f33dc67c8609060e2c6a304c163162d0ed63048b2285770aec3978b130b6e0ed2239c4730e1e2c7a385ceeb1dd21c2c4f98b128ecb3e7c1a14763859205f23b0cb210532135423242b185622c823afca8d151609a202bc1d500ae132a356c1bf0d591d6e396814d04c91d5e051861d06f91d561fb8a0307051d4e14883890bf11d2e66a813519a5197e02c8a071629196e32d865f04c5016e02d803d807a00ca3a4c6e70b411d1e2cc81890b290abe15786070899013e011804f00651d1613d8742844f166c11385f08e870a542e84707879a1c1c134474188ca11ac14880ad04c91b5636a88c6896f12dc597473f9e863d142248f291e5d1cf66ab81d51ab110ae590816b08ee10aa39dc1750f5d1ce66a2860e85e73a8475a8eca855b2c6c2f78bc30be10456156811505e510ee21d846a8e630214349472f876a012c15d41059aae1d446ac402f821200bc082472d963e02141c6844c8e53355c0e38d588e4f3b041cf8ec28e472c5c13286930e3f010c0d047199afe361a38bc1290a160efa38ac12f1629130e76084c31d851c4e04a80bc8e2323e45ea88fa8e1f38341428e0e8e1b0004130470b9dd21a2c77544739c1a218c707447188e611c2371c6e30b5d16ee3da85ba8dab2eac46241498f6e1b520a2ccd519a605140a482648e132c5412481208b771eec5984081810216ea06ac0d5165d1c1e42d88c2834716840d185a28e0b3c847998f4285b30b64132447188e22cba381c7b904d1134e2698b208e031d642d246ff8bfe165a269c47109a611aa37ec7b90c2a1eb2374c5fb0b2d1b8658f88611586140a36fc5b5153222fa36ecb1313d616d458986071032176a291cac50a462c7a272c3cf09c907ee0fd81ff05e11b6e404858b10011b661d384dd11e91b5e12081b88dab1be43d741a1962e066c5b381a0829b2c7c1408389069d052e0a6814b165d1b4e1af8bc90bad13162628b208b171c7438d8262855716b4155453d82de1712272cb2102e614f42c588fd11f20a6c27284648d0f2c7c2ff8ac30d0d1b460eb81ef0b3112d638d84b48d0f2c7c43086868d9309a41e6886911fd1b1e4eb89dd08c11b1629483cd0dde17ba361ca1f1442098a360c8550bd11afe30987b90d671ec45e387ac8a57) (q (ReplayFast.packedGroup 6 0x182a039c0c712c201ca08ac0c70229139e4b084e685cf258406382e68aa725842a9400b92c2002c6bd8d90844b258c112445592c611524b9c8d11d1d25ae4b08d7892d325846bb496791a23a42474c9eb0b6e176a3bac9eb0dc11d7e506851f8b8223d21f0c2a90ebd013628f83e1087d00ce02680328e071edc38145c582ba17123afc5f10be6148c47440d982c6166a06ac45301aa113c06c845286cf258446880c7066a19e443f83668967258c2598774890f121c13a875e92cb2584063861709ce1c3c03946278c4200c6313833c805300a401884ca90ff21fc72d496392c62c847c38ad91f11258e7c3853f1f1108666d0856a839707a410c85d6839307240e5810e87870f1c5d483c28d43057435049619ada1cbc6b749279d96249a382cecf0e09257e4258f32912f225444b826292bb2c942058b250a6a00d24a9c3d712a5256614182d48c5318a42ab49578506146422b49558ca2277c44989cc92a70114170495187022d5c1c1435187de0c441a8494b940626042ca474382c206721b8c0c7162a32fc3a583708bd32c8c2ac436584c60ce42f4433f818e0d943a140c79922324c19f80c7162925264ec812b0be9251e3a08e668e0b1bac38247818ede1dc413145d3963e14745f085d286cb0d9408a8781197d25162d5889313be23124a1c7cb029612023fdcb210d3a0a643fd439f812e0e7a3cfc39913521e7a40bcb13025e041a159c81707de0acc132493f871a24f604b860485671414159493b82c617b249ac33d1b62371a1cfc39f0c0902ae055826492530c442bc492789163c72491c37917160dea2bcc3ef0ea60dfc04b8264844f15e4113492182ba113a038c34700e20d3a0b8c17101350cf646c833c8aaf23642ab435d91b20d7231ac8d90c690c3646c830c866b236419a431391b20c4a1b3c8d906cd09f658f826507de09f41a646478c8e277c4ea479f8f3e0992398c34f069609f439845178a26145c420491f96420a641ac80a508c9041e5898043020d24765918419095d245e5918403040f13042574203840e080c178491582e611ba489c6fb02ea20fc58c4911870601b41bc490f962a017c384490d940e19844ec89cc8ecb3a8475d864b113619bc1da82250eca11542c085431e863ccc42586eb1d9e1a242b98eac8e3336d42b585770e31241658d85290be5122658a805f0221121e243848904c910462088b2291f3355c3ac8d5891ef39bc48b8e708bcf2c842ee8be50bcd23ae4ec888d097117ae79d8f3d150a233a2d1c5eb1756168a474c44f02c7058c58d48e3800a09a2470c2d5097e02a6054845691bf08f42cd48dd964205cc41f48db9642138c1f847bb959a1eec3d548d99baa08f46e9417d82fa35146a648d19d0e3a1418a892f163d233e79d84791e79233630e8746816f02d405b834c91170344065834c90a327644f0883501920d1a145c28b0ba11976042810300ee0d321f8cb210a660fc2006c7f30019196632c865d04c521060e281c1165d208655e85f08827079c20985c4899f04ac267481d862221e42678b1e8f172b4c0044227844e09a236fcecb1d9a15cc756867a83a7215436f41cb8396074c1f74749905a0d7a319cabb0bc118be319862f1b4e36a46cf8b771b2507ae2ec81eb0bb51b5e23d856116491b1633185d4807b00f458b826b0066098c02587488cdb2c641c583870d461b5a32bc6c516351826304866c87670ecc336436b8766195a19ec33d06d50cce1998d6482fb05f46b3466d8f1619b21bac78b1e450dce1b9847306ea39623e4c3731ca91d061b98e52875f3b8c1d74665818e199458a423d8e822c6c410823d16251d0658b881d1635198e063866316291c2e3a08b20897b007c25e46ad962604bc3f9810a85271634130803b0525143e2878b1a8d53210459146a5864a2142340c70b163917de3568b1680b7030402d453d8d4a2c72295c92b0a55101e3408b22807f0af401f4341880e0a5c35442c3964214cc1a0400d801a0b0a20fc059111509de20f827688370ae420d87c888f3126423c440d881a0c3c13d8408883b107429e45978ed617dc30885968da71b4c58e45af8ede1b9c38d85ae839f24ac0e74089810e022230cc62b0c3122fe20d841d04c122f62d888c4915f108c2e848a188322c82375cee1075d1b9637585ae8bc72c84539886b0bc5167e560859e8a1f1b943db85ec8827104c20a826081bf2c6c287859a818f031c06f8b12913b2c540938b470251226e30486569117030401e488986e201cc27387291a85221e58a8127169212a22e7c5cf155d1e36765848b8f1a3b7424546b59022220a09cc1390d6a2c52092cb1500be0492442c01f003a3354669814502722c4c3c08b1490ef21e419689d910ed220e23d8bcf0ba9220622484ad164121fe7378b891ce119fe33f83ac90fb3c7c39f4879925e21e243dc0e510f30c4458f487786222c7a43ac7f509ef224c27b4865908e2c62431cb1d104e201c2eb45618ac22bac58e485d962a281c2ca45238a462c6a42bc64d0bf61dac15a410982122c4a287cbcb0a1d21461888b1f125e163a3e2cd930aee366c6d84743962632a43e247058a861e2c38245478a8e2c62389c9d31776272225ec3bf0e2511ae23280b908d50ce6498893304c50ad6499861b0b2d096e12d833884ef0c7c13b82b50e850b2e09881330596) (ReplayFast.packedGroup 6 0x19dc0ef86288e932c6c6be8577133d17f672389668ad717f443a45578622043c1bf40d59646156c6de8b1d1e96156476b854f094a127c07385611a6218b40be800b162e3dd44f28b211e521d2478c8b1b1afa1d9c6c58a0f0c5e2c4c65489d9067e186458c84dd0e52134472d89b5065a361c33286611b4215ac58a8cbf13721d2c06a80c706e6187c4e8833d0f92399c31c888d0ad223ac1db8e7d13fe227431f8ead014212646c98d451326155c3fd4a1793fe23aa50ac09d02511d264f28f2916423dd4591855b1b7a2c747a585591dae0e9c25385611a6218b40be800b162e13ec58d8ac30ece15dc5078b131952276419f8619163213743948e5b136a073c1968d8d0cca198441d862f162a32fc13786e50df61d2c20f80c71a8a1f6c6c482e71b4215ac4e889b9067a0dcc3e48e670c72284c75683bd111a15a41db8e7d0c7e35f42bd85630c52394473189b312d63ae432586890dd6182433783b5044a0d0c22a85431e863ccc1ba848b0afa19e41898d9304a614d43a44a1396422b5c43985e6941f163c58e499392d6264a4f2cb2309ae2c624dbcebb1d9d2636050889c92cf157c2b489b28ff739444dd47059d761c12398c3751e6611247a186751319197637785c28c9b2c7c1eb87308023004400787fa88272c4c32e8b1e802b00540088412801b0044009800c8c6b053c32643738c6a0dca186c30d06e518de31a863686c30c3431b4225844a0d8231fc9670c7d25ae4b38ea692d3259c7524333866625aa0bec17d12d50d766e6835c8cb3358c4b4453f8a7e2b6459045f18cb22c72156c2ad0be1252e4a58b1491d326dc58e45098a122c72328c6511625207e4748b12897b007425e459f903e167a286c9e51639105620a850c8dcb288437240f581ea2c7a447c3c31625072e33181ca8f87223c3e147858f0a2c623b9c77314421bec25a4341861e0d022bec57d05e5010603480410111282e02189fd825e070c02885b88d432c543e586a1165d035609881330f9603542888491119d27ee37d881493eb07a418b49f190162c6a468c8d11e79205630e8814850f0a1c2e8460b877e0c5a153c2a71635155e30585568927124c24882649317262c79d49ef94f63cf22cfc9ef0b3d27b66de833c90031d9c40049e99b6200c235cc6b916251da637d87690f55279e0c1826289cf139c30f4817902e0fba0cfc19f16860672164c2c912d125ce73d897293cb191441689b693c707a42ce49d59c9e26ea4e8c5771b61273e14885f885f30a6417c49c799aa04f466949b187e626b2326c1550c99233e22b8b6708a11d2658a80a1130e01843a445038a461464281474986f21f4414d8289079a23ea32cc7670cb10356098813301aa0efa32cc6590e91126658a8b1b162e3cec79e848f150a125424b84990f9626c444e823d1686025c46786930f721f7c2f949c586a20214132414199a604fe09f814093873cec79e84ad0932125c29b4837906e2c524e0c6970c05261e4c38b14906f02841298836931f3ccc39f86751e3a3c6427d898e937f1bac425873e8a1320b4284488983822222197c061065d0eb61d68ea10d123cec79e8eb50dd61264542884b0ffe249c39f46e58ed21b920cbc1970bb503560b080d488f32a1423c49bd9632351439485628ed734c458b8b191a8a1ca43b547d38fa625ca4ddce6313650e767608ec3072b0e541ce8b2e9373372c1ae49b78ece202c2eb47878a6209841de8786936b35844b449ad865626b24d9ce7912e526c658a8723077e03024d7c9d910760cb2191c3230d791dae30784e6876f0fdc1db84b88c9b1934267431b8ed60c6a0eecec11d8625dc1ce839503b926b604e83789317262c79e49ab8df229d437789a78f6e170a4d2c4e71b11268e273862093433b2c3cfcec11d861c9c4d7879e933f1884314453b800a14ea4c8c84b1eea264219ecdc7067926661c189110f8d264e75c864b0d12226c375866f10962646799898f9e8626362a184b2828305045974435814210d217cc91105f1183630685569317125c24c82648afb3a8c75a86df0afa3b2a444c23903351b9637d86e48183025c44e403f80b2030401f45f18be217bc11e88888d43090c18b450d83c61a82026c50d0099262656585e48adb15b41304987814220da4c2c6770cf115ce41b8b148a972c6c561854a88a7369c3de8da885770aec2ae8ead0ae619fa06cc45708a6148c06c481d930a2c6a192c3251039261656186f101bd25e654185de832f065c1e347758c0e0a9e56182a681eb181c3ba40f181ea03c24bbc72704ca0e6676083991d85258e507800881e303c40cc47ff9d823b0c39387ff098500ce13a82688047008c0194961862619e246ccec1072a3b0a468ca7b15022cc2444c163033d194632885ab0bb521f604b86928f0723ec5d688fe8ecb025c3c1837e8b0319fc15d857d89623a5a2b6c3bd081111562c084548a23144428a8b2e88e715f414f43ad92c61d92063c961018e2222183c96310f90aee46880c712c223641d6847305760c1c2b68ed88e7f258c39f477f92c2031c3bf467991a219e231fc8d10c7d128646884a086b7031c1ad43ab91a2031c4b088d907550cd6063896106690c4e06389610625188e06389610c45158e06389610ac515764688961018e23642ae4617818e185a306c0c712c21832305c0c712c2)))) (q (q (ReplayFast.packedGroup 6 0xfcc39c46ff80b6098234bc925146d152e2ff854a8adf017c2b7458984a616222d7c89913b212e2242c6ed143111fe37d85ae802b00545924323890207441914165964205cc41e415b839a0992090c48508fe2cba065c16b077d02ee4f18120802b0a1405d8899056e0b044ec86d5002a1c6c38e812b11ae12e200ac0bb05822c6c5138809002a126433080cb0ede1dc45758a490ab611ea065caeb0686289200acaeb1636202405d82c1056e289c3b382c509ba226434b8b1500be0fcc205828513b21b54312815b01860924244890f014602742c68015077e032c1ac852911ae1acc3f280e482b72c541f98767101217542ce866503d2209c41784fb0ae60bc406580a302ea0d643dd843e802b056c0b280148d2f1d9c330882d0afe156a05dc28509ba2bac2ac8b9d01761c7438d84af02561aa423389d9065a2764095866709ee231c46b84b88177137434b8b1500be0fcc05d855b16361d9c58a83f300be2bac40484dd053e16741898b1303d213ea34bc55b0ab22bac58d866114961c7438d812b1292161c27b87710dfe1a5c3694a4b8cc2156c2ac8aeb163620241a186d70ede1dc4524c4f701ca252434d82aa948b281c44b80e49487094c1fa4a3b912e0c9a51bca030cc2161a513cb130c0e10ba511c467095d285605280ad0fed27ee0ba82f093e32024340448d891a13ba4f7c515130f1c3c4da491f964214c448f4499962a017c129849892e7209c2ce440182661002486c16b107923be0b581cd03751ea659088ef11ce17923b0c7a9179e1eaa39cc2f5111a242c46346f78a5e2cba371cb210a621d82191ca6f14e20c8a362c06100be1652305c533122914e640487810ba9145630c87390cb10bee41682fa89f72c540d9860a80232c842988010817702d405d82f4893f1bdc3714499962a0fcc4c3449393de3cea1f0cd7d1b0e285458d43438baa2ef42ce4313843e1b1214fc80b027b194c2ea40e79b620d72063c88d1632031c26e8b2281b33354669813d01b1035608a833f197e143465440c7964a2c8c06a83a71476031c58c84d7093e2e741f040d9910a124c0a040c794762c9459185590ac2243458a874b197e2c5c58c87291a6203545f08a2b0c3226d44928ead1eea24b44958a251b7a3b5c2a7849f09a23d2c073829f01b2135c59084fb1cb6364c698862d02fa36346cf8719001618bc4dc83730ad218f47948b170e522c6c6be85150aee361c65487c5018e0cf41a187c91ca214e4731863f136619044b58eb91d9e1bac1d9866f076a089422a85431e863ccc1ba848b0afa19e46a2831281b3039c58c8b2309a22c942a7849f01aa1564492829f1cb62c5c3948d310ac22f845158619136a364c316817d1b1a367c38c800b0c5e28946de89b906e615a431e8ead1eea3b5c7a58f19163635f46c387c5067a1f247338e7d0c7e190444d89731e322c9459185591dae039c58c84d10a9e127c06a8925053e3ab472d8b170e5234c42b08be1145618644da8d930c5a05f46c68d9f0e32002c3178a251b7a26e41b985690c7a2c6c6be8d870f8a0cf43e48e671cfa18fc320889b0aee28ec4868b150e9632fc7ba8f4b13f603545918a251b7a2c5c58c87291a622c942b0855917c228ac30c89b51b2618b40be8d8d1b3e1c644dc849f16362e746be8d870f8a0cf43e48a3b0ece3c644868e5b001618bc1b985690c7a24947568f751dae135c7948b211e96194c4f884990c0e27344318ac1157a03643b58025068629ec79e8a2693f732a406383431ca2398c4d9896b1d723b3c375884b0e7e3c74245857d0cf2351418949739c8e393c73189b312d63ae476786eb10961cfc78e848b0afa26143b583428bcb17945e3845e81ab0354592485995ae27ea3fdc7410ff51c7e0af86ef13c9193e589864f12e51b2638f8b1a8caf2c4c4f58a228af722343b386c887c32c6c58986070ece202c1f0852913d62c84495892d082e194428a85b10256036438186fb10d22164541845f0bbe084c4a080de8a2b2c6c56188610ece1dd4405860704c615ec06f86570b5628dc4644499963615dc6c98d310c5a05f46be8d8b1b3e36d44dc8b1716321ca465f81150c3226d46c387c5067a1f2426e85691cb6002c31883730c7a03544928ead1dae3c6451d876709ae3ca459084db0ca627c43e6860701be0fdc3b5816306860b540788a270a2a1262520c5b10bb10e9e1d38b2286e32c4c654837094772c9458e855b164528d600c801700361c8a518ce7d0c7d1606314857716350eae1d58580944f394429c8e630c7e28c44c946239636188c5134a318ad226ca515c115067e32fc2218ca8944f15dc31448df83421f7c46f4a258ab62c92511c6510255261672d856913091d260028702872b361c3e243439b261d22112c22506850a7e1ca8b16834f069c14f417183c605c238fc60710160f822fbcb1712ee077438f407f83ca021c03f43959d823b0c3938399072a08e42fb87228283050466a46c9940e20b435f83cd0d9216fc1e74a1d8f92399a504c1e500fd15b6211856c8f172ba4504878a94372edc3d848138a6a204a50cc7670e0617ca50ac61f13a1283e58a80bf142927963b387030f1d267e3e2833c92e72c4c4f585ab0d711dd658d876f10161dd247bc1150c1d1fee73386779cfa25a22f7c7030bdd0a9e58d876f054d077e4d9897311ee) (q (ReplayFast.packedGroup 6 0x133c10b85d694d7194c5748a050f9929a658b858b0b41299e00a8b1694cb01843da444589821112084cb13077e042413247779632135c3bb48239046231a531cb250ab11bde29386f694232c5c0b081bf01f924de0f181e50b1920462da88110d091f961e683ce86670ccc6ab817d0c5a34c46978b6f1ab10c264858308862b2c7c18a893687bb2c4c4f983dc88cf119c54f46d1962a01341e68a110da10f0e1e18b1280e701cc3f2471f82ce1c7a50cca19163516262c48b229487290c58c45118a222c82107c20f16451c5650f8714949b135c48b4207840e2c8a09ec13d16390bee17d8b14853f0a7c58e478b90661e2a3c4c3a71551108621081e30f111af635e8b1c81130c84526405d80ba03ac0444081817e0202400c085100124be4978b229437286c3d7488391062c72189caeb0625016e162805a85b30b64760498d8036005c0ad4465804200740ad40b3816202cc2324435886a2c523f3c98d16291ade12987e70d6d009621f8025079d14e629c8b1c94c31d1c13440ab837200ac05549e7963a162c29c40a7814e099210ac21513cd228e14088ce83d722a41e688a303d5222e2ae867e85b33b0c39382d880ab01541f34437880611c421b4469850a1b5205bc88b016e11a252fc2730515208e5d488c288a309ec22845d9962616d441185d880f301e4036820a805706e401582f094bb198450380e48d7b11ec5e6835e878f202c2ec83c70b62180435e4a4f871a0d2a138c29704e122be4578260949b020c5044a4b905a2a943c546b38b761d9c3594a499d76192c44d866f076a089422a85431e863ccc42586eb133b12c4767454b8a962c6a1f5c3f707d627324cac995133a2cc238ac8550e29288e14d887306f9049e58a813307ca049a066c3bf0596033250bc08706951f963f2833c85ab0fdc4ff837e84f309e416a4a0d810e0214217490d96420994282890c93f7225c3df4377810e0ddc2cd48e185062382127cb21098a17741278aa3166127be58a87f304c2016408849e38ca6277c19649d19632135c3a9854513832c64349826502d61fda4b1c17304a6082a4a4cb13037e1a4c1df8109810a0422326c6a30c991bfe2c686fe925f137415b87788cdb2c6426e8369163219b41f740818122020248dc4c112411c5e38b8b149233027400644bd83d220b42a48b14841f1374103420d897a08341078b2e8cdb05a433648e788ce12ba468cb1d1006209c2eb48bd905a1db21b4cb1909ba0da22c4c4d70ef1033e0678b2486072c942b041439632137402f8588826304c448c830280ef2c4c04283d30286040a035c07700d60dfa05ec34b01a602f2421cb1f10860d2244ac62b163235146a689ee9113361c6d08718910f007400b809707de0dfa41fcb130c0e276c1e3430f861e0a5c2fc4801871a025c09680bc8fcb0cfc3158d4d136a362417389d116351d0e4448b168e7b3d0c259c54309651cc658c81b908d61a4a384cb2309ae10642c14687921222f2060cb15025a03020cfc8d11e7503f60cf8b1681f703ec07e81988c8f0a0434945af962a32fc3a586168ad7391c4c244b389662baa297cb1f125a1a1a288c419107d056e6ab8d5916321cf40ad44fb8126029c3fb44b587de206a22bc37f07ee23d21b4c1c300aa13aa1a1cb1707de1a8c3a1431790e6283447a42fd962a14142388051048604ec18b42f7865a274c089c895107502ee7958731164100565928015056e2c6c1608aeb1132276408989cb101216bc3b380bb10a6235c36a4113802a24b4495858b15d62c6c40487670176220c2ad40bb8cc20bdc3308b1500be199c331858b107602ec137811285ef0fcc58a42f58a620a644d8858c826316ec48d8302824b19844004113813a1632067c533084d005600a8b24819b0a3c236403d89ee191a00ac0150ece2c6a00acaeb019a2bac2ac8015125e00f43318948807b258c00a8b1b101215641a18b1500be102c57584dd144600f41a183f3162900f605d8125022600f427d40cd9626204432980cd0e3a1c6c09585590ad503362ad85d4807b028c30189d900be137443b836905ea0bdc3f28853107600f413783bc814b2c541df82650122221a00acb1b101215641a18b1515d6005433180c310621c2200acb1b101215641a18b1500be12d4575801509ba239c4b180bb024a029409881330226270427d828d05ea033417e83830a5e1442052cb1500be102c26e80bb024a04c40998113014a0efc056828d05ea0334067838308ae149c29784b689f72c5402f84dd09f527064928a1692c713742058a2313b21564575871d0e361aa409589490cce20ec27b885313a6235c46340a5814a114405380930379239e1a183f3162902a6054844e8e13175438d812b129117d6511803c815b249450b40a5815a02940de40bb8e1202ea1a1caeb0ab2156c58d880910620d0c38d812b0be9049658a805f024a278c18b44b588162bac26e84b50e3a1c6c2578559086204ac4a4866711ce1b0c1ac494993b20cb22fac9d90cc217d43698587138213da2b5cb130ad610ba473c66711cd12d626e8aeb163620242ad8343162a017c340890f0ab217543338831081612d436184af08620d6225ac667096a04ac473c8e7107504f6408813c91cf276427b86c111ce274a487c1e913f52006416880087db0fdc1f680e4907b2b444b147e580be) (ReplayFast.packedGroup 6 0x175c01e86990dd100f640585d50bae2bec38d869f0079259665f8115112906ae40587710356175c34889df10211c6658b880915610e966a28b19162a32fc3a5896481ab36f46a283331b260e9406a830d112a1c62554cd4506660b2457a8dbd061a26e45548af695c318bc5704afd93720c32570cae106191c6638c89b895f732f408a889495f304543154af79b1a362410c4aaf9b2615dc5574af58016363431747199b1a367c38c4af3962a32fc3a5835a874b364c00586310c5e15dc6bf8d8a873b0e9458b41dd8b16081c58b41d983ba07640ed839c95e314d405087d080d72c5404b806b0245026e0b7809a8b0314c453c45638ac61602577ce5b1cc61f4a533c9df0ca62af22d1c5a3162d24ee21f8b31154623fa48dc91b0dfd2486043893a902f299c58f4647962e0574490864701f90e261c48b1e8fe328441df4389871220e20c8c191102d12de1218259096d1dae46188c1050a1fc21f0c67d0dbd09160f482450da50cf66a2833300160b246c6862f19520cfc3b58d89043226e41b9863d0c7e39f473387c907c20cf225acb1f062212d2576cead05e523264ef85b5119116762ce8bc10afd264e26085828e273a6458f867d0e25159e2b48e5b1c8e1d047338e7d0c7e3ab47278e631366264c5758567163906560ca88f48d7f1d9c41686be95d31ca458c4ae5964a1562553cb15012e01ac44e48db963221043fb48a1964a153a43cc87916491c1e58c805f09c61fa22efcb21052a236a2d4ca990e0d0e9655385a8871f216c2ef89a9071e2c7a1d0c3a507422102300cb130c0210ba010c05f08950066010801d0032135c4e046b5963a194c35a46e391421b8a35ccb130ca61ae20a9cb1702a6053c54c85ad14d1219658c805f10c920f626b8b2290672a944198ae910791cf6425873c95c70e042fc80a30a7e1e9a570c8891371189e12982490c4d2b7e5ce842695bb2c8c5ce892e95b70fdc5038572917f135c45f829708dd2a365468b18808f011c58b436590e20d9255ccab91d8118ee25f8b228c7318e431d887f1ccd24a6298892895b30c441c4875695a735f444441e1859207843b58b1b15a5183e19f860e95a715845ba80d48e3f202c3038ac30e3d03fe07f811095a314c408785f8959f1cbc2b08b750bad079e15c82bd03cd2ace32988e88597194c4ff87cc806f0efc1658291006d1fa658c81730fd127b642c833881eb2c7c09580f48037008400d84b5163d1a1e34389090b622aca1cac4fd078d079e0f3839513d9032605a80c907050e563558394959335344da4a898bf6105a3e2c12b11d50d764dc835d151236f2313c7c513d9078658d8d7d07c20cf431381e11b792a1e58f810f1035174615c85d094ef20bc2dd41138cce19a40898a868ca3007c010801b0a321942090cb2f085229dc0908b20820f043c1f78239028e041a2fbcb17073a08e42fb40119642138c00841df8abe077a557cd9f1b6926ee72d85691375077e55781de87c70f8c1c38950806723e40194ac793b62b16303868486470c8c58a4a8d82d206fc54645c58b7e1712545c6c30bc5011e02381c30335298658a861d105a29820cac19511fd1ece13487030c2a1eca530ca8b140607bc53042879632017c58c816f09c60bc2139c273050d29267ba8a48958301841d382f0957b27345f189ca952b277c54a4ab9932a3b0a2a5cb1f07de210a159c097056514ee58c83ef0056014426d81c9037514561888ab689072214082853b02b5114e2fd85da80ab2c640e180548883223422040318efe35f4310833f0a2a0f8458d8453006111f658d88090a9502ee375848b076602ea165c2cb08fa120c3e54151829e054444b89ff11e92ade58f8ab58a321d6a527cb1f010a293a559cbd311811936326819a95631bc45344a2b867e28ac4ef8ca8955f21fc4d94aad9afa2c6c30f8aa981aa1daa39ecf330ce21cf2553cbc90b49091e47a824711f92a861d889e105ed2a7e58c805914852a762ad8561163a19843694a978cb62a5627b89cc9527007c0844a91818a198c4e449af9642135420c8358870b0c441f78384934f04ac4d741d78f5e075c3d341d1962a198450381d08ddb1bb44d3457b8af620b40a44a8d963206e45a581ba93e31d9c4f84a8b962a1874501882d0cc21662019c1050066056a2f2c5e516412a260f08395963635f41ca4a8784c621b41b24a7d8b22000c16c437d85220e241be40ab815605ac1324a7b8dfa0f32313cd930aee189a3a9c53106221d4a53ccb210806135c2158b15045a24341df8a7380a204424f5c30f13dd00b60e18051025e010c01685b891532c942ad48a389a2136c59745c592120f3a01dc26100761712283c27b0a0d208613d89ee900f2c9428c8405019d1c4e2588eca8daf07a412486bc85571c741554651880a08822cfcca901ee329a295c9c90e26274c33289e1021108861328505114503be0ba81730f4d03a607480ef068d085e58a85350142094c285812300d60992109cb130ca627ac10988a90d722c6a109cb13042e2c6c3278aeb1636202c535888d0ca618d42c7859f099e084c02682210be5085e589821715ce167c58d42178a562c4c53582171636181c32787810dad085e58982170c0e2c6a10bcb130ca629ac21f8807164a22344f58651111e08bc10b46d79636202c0268820842f194c575855b0dae))) (q (ReplayFast.packedGroup 6 0x2554072887b16260bbc38e8b17034e128c58f80a305d6187418d42eb963e2c74051861d176a14c414c875712462c6c1c681c905d61d9c3da85d7105609920d3c411143e28845928009048a2c5412d856114a2295c59181f50cb62c740a78a07152e224c43d80e513ba275c4aa85870aaa153c5298be507261c740c18b1711ce12bc25d81a6872717c458d429d940e0a721becb25126e201a18dc53106f90bbe2f88b1a834f2c7c5898b1d162a028c592861d176a184c3c58593062a14c449c8825163615341c5866d0ece23444a187af0d9a04c40d385ba853b053c44b851e84b72c8c592855a848b2c8c57241fb962e2a6418d41f589ae2c620f6c56f0d89052e592855a81af17844cd899704d1004e2ca81830d7900265918b250ab2004c2ad8b1d143e288458a865b140e15844c98a5514ae294c52880091132039443d89cd163622f406b8b1d163205cc4f08b150cb607a442e80610b8206dc3c082450d6e2c5c40587b503862adc58940d787ea018417788f480132c9459185590026156c58e8a21162a15840048879062227ec58f86031635002659284111442294c52b8013162a287c59185590cb6156c58e8b1903da2c7c29881fb0e2a144c2918b1b117a05cc50385550ac2153c4c98a5514a22f94257825b00c217042df83f5036e1b0c3c081e9048a1a9c35b80d70a7a16640048b170e4208f4406880b0d76063c3928b13053a01dc2a6814b0d262234366829113e207bc0fa83e30bc224ea12dcb251442004c58a8a1f1646196c2ad8b1d140e20b42ca41fb96462c94009855b163a2c5452b8a531442287c32d8b1b117a264c58a882d03f6018442e41ed964a2c8c2ac855b163a158452286031635004e5928b2300262c742ad40c98256163a009c88d1632295c529801303d2094c3b68b1a8157162c35a40139442032458f8a1f1076096c4ff8013162e2c6c59285611646156c50f8a2110761d9c30188050d85004e592841117ca294c52b8993002603242b08b230ab2151450f8a2110762c7c12d83f70a62294452a8b19134e21dc13587150a4602ac3b081ed0b1224bc15c838f05e2018447d852916350e3e0b78463135a0982100cb190fee236c1c883930d2502ae2988b1902e60284409820b0a1601e405541ed963e27644308b250a6207b410087b7163508061e688c50b4e05e413488fb071e21220f6c1ed0402174a12dcb25164605462ac856101c903260098b25082214c401a4013943e288441d899316462c9452a8a5714a629445f2872f00261e9c3d581510d86225c0648b1b04b50c6e2d6871884b707a42ac855b0ac220c458b80190a8a0ad44e689d704b50ad61fb89ff1251096e0f4852913ba23fc53b8021151e11ca064cb250a622c7c5108151112e1b0c529872f14ae004c3d3882d03d21eac50f883b13262c8c52a8a51082215642ad856109fe28ec07283f71636201458b80190a8a0c6c064878504b6018429488fa819314c413582610f0e025c132800501921c0c20485bd05690d0643089d9118d0c6e58c806500ce142c55389c0856b14a447d415182a22c6a14bcb1903720f9c0b5805107dd0546529872f14ae004c3d381e90f56287c510883b13262c8c18d81510f0a018412d8a5514a210cc5ee852911f505465928b1f062214c413681e916321cbc50f8a2110762c8c15a8b25062214c413681e9164629545288be5052e223429483410b1a23ec47f83f713fe221c1c189d1071e2c5c0a88702856b098402c82f10996118c2a7855509ea07242fc89ff12660ad44238a1682a32a6437885b303260e72009cb251632094c0b98b23153e078c0f2899314aa29444468151111a2c945918a9f0d562c6c58c825302e614cc50f8a21107614bc0098a63114211dc2b089f10a760c3a0a8c6c305e21c1c03088f502a20fdc05087868a93028458c8253100a2c5c52187070a92018416a88f493e327fc49989c893272c8c26b8b189183364c4d147c78b6a277c46040a992ae02a43e3496b9b36039a08ac1150cb2351447b49698c3226945748d2e8aa7154c57049658efe22dc3178aaf15f903360668b20820f041c589435b95f20d6a4a8ce7f12d11f2673f896a8c7f39fc31f46799cfa25aa19ac3350cf118e63e48638917f1f2473447418e8218e2199c3331b19002e199800a82fb05f46c548b782fa36323bfc17d0015187e3bf861e8c431dfc31046198efe362219fc33f0c3118ae19f862a822b045430c43c7878e2c4a44ac95115c5004e00988be815702ac58c489193e22c72423caeb154121164c98b228efb211c58c402180422c623b8cab31639120655f884486572c9429a81e506562b7a08ec06103d20474240401980322c6238acadf16491ba65268b22807b2bac01e8b251646156a186c8b9116e168201ec03d19520cfc44a8dbd007a32a419f862b02fa2bd46c6830d137235f444443a59b7a0cfc315817d112a2bd418689b9074a2bda34fc339146d00f6591803d164a156a34ccac3147908de44889310e2906ae446877c807b194c6de8b25007a143465f81150c5605f457a8d8d061a26e46be8888807b2594164880b112a045465e803d03561a6411b876f0d3e2a542ac8b22846f11ec2c58b23046e156451546998356202c2ea85d70e361a7c5918559152900f644a8115197a202c01e87710ede21d45918558807b) (q (ReplayFast.packedGroup 6 0x7a403083e709a20e9c0dd81750996132409a81870b6e2c7c329880b0a5a021c154873501261f7c0cd83bb0bda0404128808716422c7c0f480610506102c0a6834f00e2255c054838b094e0b841e180390d1a07bc088847900ba126c1b7808c8553156c14f425189522c8209acb2504a22c7c15485190a49030e4ef865303d2018420b86850d1a2c5409a80c30221149640580f913be0d1c142888d0a522312254c7950e0621a42f342a9901603e42964251964a094459140f993be194c0f48061010e105c34280ed01f21a34088425184a2277c2548b1f0ca6202c28c814d05522c7c40586a30d621492154c4c10552021c2f6841702c61ccc07e42a9911a2c7c28c8347050a231446a89cd0ab109465918b2504a2202c15480870a590946128840b164909464058251164914be1f28516895312a4591452d963e0a0c28c834684a32c7c26682830a32094449083468a4b0abc20b44a9964a0a7c2ad4095962a025409684a88a3f2c6c3b387bd0be513564f083c913a512ee09a8ac689473ae43218ecf11361bac39e448d90f2201a23ec52d0a4a2cba1b5c36b0e79027e78c809f0cfa122c7688f1d137d11ce6de8b19162e1ca416489a5155a07ea22ec34f10360d24589808713e6202c2ed441f903601041a44411962e130450843ed87ee281c4ff880f0a150f8e590840504590f864058ac48737098c19c88710d810dee1bd8b8f070100d6205803486bf15841af4037806e2c821c9cb17163e13045088ab4801f003c3558158813f0f843894093813e024c0ce435f8ab2272219fcb23095e2e72193cb151406198441688cc8583226416089cc83b7076c246431b89ae2452177c7ad121e1eaa175ca31050e18fa14ecb190a8a070c0f4873b0fed0a5633b8951050f21fc731426d8f5a243c3b0426b82c61bc428c895884b72c540978a72848b0cfc32c8d450c1d08063de82a883f72c6c2bb893483af2c5c26688de83630e8434941af8766122c0d441ad936a1c3c08a41a986ea263a0d3c9a30e1e18820c0cb1504a61f6202ac693139e00be3498391072e2102004cb23164a06a458c800900aa069c122818116462c6426b800900aa06c40d6826d005e069c12280a3164a202c4048b13162e107c2a785610aaa2234297858710ee27c41fb86050f0e0e1c1c5816f11b506060d881ad035e028c592852f0ac2223459184d70b0e21dc4f883f70ab6153c2aa86050bae07240c041a9963a156a0c0c1e9052d015658c8b2309ae1b0c510802f164a287c208855b0ac22c7441d8767100a081c58b402f913200bc122800916462c9452a8a531442294450f8be50822129c2ad856109462c7441d8b1b0ece234402a89ff0c362af447a88ff09b21b0c4ee852912de060c31986bd105e10fa02ac245164a158450f8a211646156c58e883b10ee15542a784a700aa2c7c0d38009014614c40c083f705aa0de423181f483032c9429882450ac200bc50f8a211646156c58e883b10ee2c6c3b384a3094e015458f8899034e002452a8a51082223d426c869503620c5436189390a9215042e68b250a6200245918a5714a6287c13a86110c26075c3618b1503d227440fd4055964a14c40c08b231132069c12280090146288450f84a70ab6153c2b08555163a20ec193815107ee0b54285837908c62c640c28b17163a2c6c3b38b1b15862c7423e8054830b1fdc100839b0d250606004818104b61b0c0d488790309096e592824504b621e42b0877a84b72c8c5928a21143e20ec58e855a83032c940c08531164906061888b23034e00240518b2503020fdc4ff82d506f21174231854f0aaa07d20c0cb23113200bc0048b2514aa294412d88f516462c940c0815084b71b0c0d6815083eb2c640e487f6830b27643708b1a82ff2c64124886480ab2c7437888090b1615fc3c98520805f00bc38381a6805f07d43618a1f144209145928b230ab62c7441d81a70012028c02a817f005e2c940d3805502fe07d43618a1f14420914591855b163a20ec2b089250ef500be58f826b005e1d9c58d402f864205fc2b08b230ab61b4c2eb835f162e08f40c28019157a27844ef8b13017e020c006802f04b6042213bc4f714cd09ae1908b230ab62c7441d8561014607a43ce8b1904d620c458d426b962e008427b8a67157a2c4c4f080bf010600344a4825b89ea21420bfc531053226c202ac17f00aa07a450f8a21164a2c8c2ad8b1d10761584208825b0ece2c6a12dcb2309aa1b4c1038b16815702ac58e417f80aa07a40fa86c3143e28845928b230ab62c7441d856114ae294c44c82b702fe2c743b38b1a82ff0d7c0eb817f163605245178a29079a230a02acb23034e0154143858c80ab07d4361826b143e28841228b251646156c58e883b0aaa15842a781a708222c6402f878504c213dc1758b1904b60a5402f8b2309aa006402a84af0042239c25d818f0382063414e831f14be2b441328a67157a2c4c4f08276853b0a7458f42eb83f62c6a14ec86113b20fb439c4277810a159212dcb23125e09dc40b41f5801206c450f8a21048a2c94591855b163a20ec2b080a30b0e0fdc4c185310532248c2978b1a834f2c540d386c3048a002450f8a210cb6281c59281b10b0e15820d3cb1514aa2884528829d162a096c58e8b1916462c942aa85610a9e09140fa8a1f1442196c0048a071126) (ReplayFast.packedGroup 6 0x20cc33089ed105a187456b81ab0af627744eb81af95461aca0cec47f073506666be89608327199c4f8403199522c4c3a58d930061062603083a705e1061e31481de8307194c0038aeb11d22c942ad8b2283032a3c2dd417b89ce07ea0bcc06102ea1df20a4cad7029105565908ad702aa0e6a0bbc3a709ba23fa0aac6fb0989053e03081c709d5053630c870f134902e605c862881cf15dc07341418dd606ba09fc3b30351001e3b3800682770a240e6875c8273034446740db81b60f1a09bcabb01ad036e11780da826b1c6c13b41238cc6087c2ea40b5816a3a8208dcd7d111104663cb85f281c303842c841018506146403840ff963e0f5c041852c81f3393c06240f7934a120c30c40e3963e0a0c28c808d00e206c2070c74f157103760c981870b49036e5378a7109fa195424040d98996070c49440d3962e2c7c0ae808d0d1e0fba062c8bf0529030e2da845313cd02e66be89a2800f2234592882d000e2baa05ac99f13a901763d287a10bcd01060c085550a9e2c54188881307160e1c0e483e70376228c0b4813b042d001e5918653016a2c7c0038b1703d2202c03085190a9e15642aa855b100a277c2da87f5139a03e405c880b0b6a03e44ef8b1f0a322c8c58a83110ca607a403084bf0a5a210c02e82d1071627dc02086010de60cfc197822f09a2171c09f849d0d9d02e603486d5050a08d43e084f300ba2a2205ac9db0c0e001c58b8653016a1a3440840b5962a194c0038b1703d2018436e85b5012604440628aeb1016181c2da80c30ca602d414f871b099d001e446800715d5023e29889d0800f20b45928b230ab201844058653000e276c58a83eb139a01bc32980070c0e02d426789db144a0a7c108821d139a023c0f4880b00c223b447280d3099602e434940d38c0e202c28085ec8173001450c40b59016060c2d580c3053d024e4ed8653101612ec35c408f8312061c1f0408b913201ee26b891c80df2c540f480970ae615c409c883e80731e141e04007963e001c1888b24800f00e41d8888d1646001c575406b9646102c10740079eea2c940378e471dae001c0e281bf038600e44f98b1f09621ca43298d45001607a40308abd139a0fdc34d8b15197e017410b892915f2329c6c98d4d0aee18c44da8333155e18dc0358119023604dc2b480d30282044430b89a51b36039c4788f4b1d5a3a647238741094219047948b211cb6251c33b8eb91d9e1bac1d981a909162bb44d98e631c9e24d410f8dbc80d701bc00380610ca600e44f989cd07ee2af434d880b03d20174020806b0546038406e80e300f605540a785fb065e176c217851b0b6e1c940cc872102c60a7c10f87d7011617b203dc00703860184329803913e627341fb8b25157a06fc34d8827101607a402e8041163e2c5449482570fea01bc351807b050a2c844e68abd00d223b447289f7128a208c36a832f0b8e172c1fd85c9062a08ec2f28461049a119a045c7490d2501ee4138b2104ae1a6c405834908ba01ec04381790b6e16d4447832f033208fc2e581630b9217b418a87950f2208ec437824e80d72c7c59286a3038207141ee86f707be0dfc035838301161a4c05a85550a2e107a03dc80b0692117404385b70b6a06640b1859a80df2c7c003803913e6194c40583d107aa2c8c57581c1038a2c9437b84c9163e1a8c0df81c303d2018455e89cd07ee1a6c1c1806b0d2602e42aa8b9d1082145c4ab854b0852021c1004007800e2c8a02ec0f701fd001e01c89f3163e12c474c87290ca6351400581e900c2112c1f384cb1cb6136c2688b211e5215a444680071c8e036c57583b1088201a455e8ed71e9632fc7568af91a9a26d4199862f164a3dd42ad8dbd053e0d8431e84a10c8201bc29a805c80df2abc4dc89470cee3ae476786eb076606a42458aed1366398c727899f134a23dc69887370f8d01060c48a40800f01840f4844b09962c841f384d109b60e9c0dd81751cb600e44f98b1f0ca6202c1e282dd05b60f5c57584a50f9a3d2c472800700de179c592855b053e1e540c186c30bf610bc0204007911a00e44f98b1f078a194c5758abd1d5a1f344fb8441197e2c546a2872907ae329c3158d4d136a0ccc5358ed707aa0f4416d85691e522c842588e991e3235f44448d87164a3dd42ad89571b7a03642a989b90c2e18f427384a103f6190450e889b0cee3ae476786eb0352212c2458f3315da19d44d984b31cc63d0c728843d0ac6001c698819f0bb218040c4888080df29ac59087cd090223941ca845e80bb07a42c2805c80d3232c46a89cc80bb110c4e68b15014215c416a83ef0276043a01ccaeb164a194c4058039037e07ba01ccb1f0a3200e459140418fbe17b201cc06103d22234405865313be01a40dd84cb026a16d42db8b1f098205340d08093033a099403d882d162a0fac091817702f6023c01c834b0202017402082d2807307a403081bb099604d401c85b50b6e13040ce807b012605dc0bd830b162a01bc26884db08962c7c1c383090b7204ec087854e824707fc4ae4069963e0e34034834a80df202c32981e900c20f9c0d981ee80d3021c0f48061149e01a4037888f0d1a048a0f7cb1f0d46070c4ef81e900c211341578519156e053444786930d1a04e40348123962a048c44683ea80732c7c01c86a3164a023658f82830a320d3a01ccb23164a))))) (q (q (q (ReplayFast.packedGroup 6 0x106426b891f00be0fcc06c419791ae1b5207acb130d4a2c84298865310160f8c1328275016a276c3038ac30e3e03941f5819704d20ad41cf885f0a3902d658f8101056a08ba055caeb0ece2c4c0378b17111a2c8c59084d7080610ac329880b0bae07a406d8b1f0c9e02ac78c877501e902ae0378b21194e34c4122862b116e2c945898b17016a046c3bf862f1b7a26e41b9888d1eea2c8c26089df01562c54384844681b72c942ac84470f9a2c541fb8545125102ae589880b0ca6181c0cb883f0bae07a46a2806f164214c41f18b2309ae100c2158449162e1ca46988f2b194e36f4756854507d624a4348879f04ca3a5c65f888500e6156476b80aa816b2c842988b2309ae100c21584c113be194c4d782990ab20b1c19289cd0a1a1dc41fb8b1503d215144cc406f80de2c92055cf4b069d01be2b0806e800f2c4c329880b085e277c44685fb03a6279c2c582ab000e11ea037c0b500de289c58f407b8d6a17a438d80c880df0844591806f016a289c28c840b16261a94217888d0fea29ac04381eb097e0a0c29682d1162610bc2fd888d0b6a277c300865310161dc4055807b067e001c437823b074e23ec2f288ab079a2a1406d88cf045107ae1088b130ca61f3444680b50fea29ac589842f0bf622342da89df0ca6202c3b388d1015621bc11d823509be1b5454d81eb11a610fc37c8acd14fe29b2108cb230ab1060649589e681bf07a41888531042e12f45a982da816b351405a80df0ac102d62b0806f1626277c4058653163e181c0cb86b90c9e3a5c4468b170e52329c3158d4d049e34c430789a5116e36f47ba80b5117622d42f48a6b099e1dbc14f85d7043a08440c080db0d3106060c0850f098506065898653111a193c2f484cf0ede111c65f8b15101615dc14685e91dae396c653862b1a9a093c45b8b170e5234c430789a504321dfc31789b906e615a431e84a11d5a190478c889b1e962c4c6c9899f05ba3ae46be8308816b01bc72d8219194e18ac3bf862f1b7a26e41b985690c7a3a5c2508b1f1d5a391c4a386771d7219245918b17098201bc58986531016181c40f864f111a15a472d8dbd1d5a15542a7855902a23b5c3fa8a6b0426133c4fb876f053e175c7a58211049a3b3c37583b31c8e2c4c4058607016a3c6410f8ac3068206043c740b59eea3b3c375884b06663c742458ecb1d6a046405a428d8f2e17ca126cb171d8607644a088de83ff35f40bd40db81b62c4a06fcb130a1a2c8c7ba84b100de396c653862b1a8a353412788b7162e1ca4698860f134a08643bf862f1b7a26e41b985690c7a223458989df0ca6202c7568b1507d615dc441877103d2085c7948f4b0bd23b5c3fa81ff1626202c3038657129a084406f41ff9d32128432080411b26267c16e8eb91d9e1bac1d981a909160bcc15486291afa268a020c1e90f421e9402041618c660092020c535162a0284491829b0622204c35182170a3225740ff854f00821fdc29d8059074e058435585e70a0d085e188893f011d01be0378b2481b30adc29882f909c101be2b087671646102c03784dd1626194c40586b51062101c38d842f13be17ec06184f70ab22a5443a823511ae1b52037cb25111a2c4c58b8add13be3d2c59184dd0ca6202c6de85590816083c16282bf0ac215542a788830a1a1dc419287f5139a2c540f483f700be00842a281b300de2c5c59181e9162a00840ec8ead194e18ac6a28d4d049e22dc3948d310c1e269410c877f0c5e26e41b98e470e822c4c329832513be27341fb84dd0a8a017c0d98217133e393c45f82eb0c82364c3fa8ed71eea15dc06c8f29049a183c3148d7d134509362fe82870dd60ecc0d4848b049a0bca037cb1f0c0e195c037826f04ca00bc130828d013a0e02126c64f1626194c4e683f71016133c303894d00de08440cb8265000a2792082c10511f209321aec9f913ae2732143cead0d120a1c75c43599d5a19243208eb909623a5c07c42878cf20a1c3e4411f823e149c2ab434f8c720b7425084a286971c3c30f434981ca19a43e2434387ee2b6c02c878686671cfc2b043159d5a3ae4324889b1d2e0eb458f430991ee3c6472d8ead134618a41548ea10d123ad404f86eb10961cfc2b48f1d06122582185c1d902cf3b0476189a914221f7c3ee8977000628620afc80902be059c242430999aa334c4e3848b0d962682170c5691c8e2c5c39485771b26396c7ba8ead126a393c73189b31d421a2475a80bb0dbe15ac3148d7d13450b7672d8a1d04a10b6e511845685ab10b421d42d3882a0ef206cc05f09c6151c06c42af964210141ac4029962a014401481108553394473187d28547200c4b942958ac615aa13bcb1f162e012432641a1963e2c84202891f0a2903a63e080e901d6068212bcb1f0a320e2458b8b150c76082429687f1046203ac4fa42518ad219da05cc0b91ca1093e4c38244849b238c0ad42419c8e17f42af87c8847f16443a68ab883fb2c7c42085170d2602141d4834a83f307e40fe82f0845f27844e6421f93ba1202104cb1f06220f5c02484cd011a28d41a1406384c2018c3564205916e2b4c1ae42018f261e3a0dec9a51a8a185a04cc4d7037901d6589819b038a1a4c04280770132040c1208075041507be101857283bf364c4d18d450c2d06ee363848108c104de09b843e8363081410482f08357) (q (ReplayFast.packedGroup 6 0x12401c8d7d0e86190421e8093137a18a2049cf2916423ab472882a9050e1bac1d981a90cde122c2598ecb1e863ad47998ea110963a5c78c894f054e1f6c372408f962a00ec1f98b250ac22764446808f07d501ce6be817a807700a44ec8f4b16462c5c003841109822c942a785550ac21d9c2bb8ed71a6218b465f8115116e2c543a58f2916421ca47ba8dbd1d5a15a4446803b0cc6272c0338877043226e46a28aa911ee11cc31c8073162a02fc2b48f4b162e10442608b25173a15843a58cbf1e522c843948d311eea3ab403586a9093216341728e471b2605745058e4f01e225dc45f82eb1952190405585fd050e1bac1d981a9091615f46be833480e7396c50e8a31016a39444dd8679050e3ae43758649076606a4245857d0ad6012401c8d7d1d963ad47508e970a320f5c141894d129e075c0e181c906a2204c0768d93018500ee2b48f4b16462c5c2608b250a9e15542b0857700523b5c698862d197e045445b8007162a1d2c3948f751b7a3ab406080731cb600ec3298ca9074a186431e82191372031c01c8d7d0c3e24d450e8a310c82024a063cdbd1a6218b465f8115116e001c58a874b005200ec3298ca90c3208644dc856900e6396c5928561074a18f47a58b230a9e155458b8f751c8e251c51880c706220324727899f086a0b4a064cead0ad23a5c33b8eb90c922c8c58b841109823b5c7948b2113760a1c75086eb1d6a0ecc0d4848b1d9607644bb804302cd031e0038b150e9634c465f81150076194c654861900e62c8c2088b251b7a023c4cf862715e1030e6548960816b34c43318d4511ee1d9c2bb8b170e5236f431480ab1952202c47480f102c635f414688c0812702d412d8253012502d60038d7d162a2c8c01f8b17082200a476b874b197e1ca46988f75164a0994049853501420b4c28540939b7a18b408a88b70ca632a430c82191372187c49a8a1d1e522c847568d9303be18a472882a9050e1bac1d981a9091615f46a28960811f15a472d8007164a1584014865319520e9431e8dbd1a6218b465f8115116e2c543a58619043226e4723894714623d2c58b8ed71e522c843948f751d5a393c1ac89bb050e1bac1d981a9091615f42b58d45015500ee0398e5b000e030401485691e962c8c58b8411164a153c2aa8b9d0ac215dc76b8d310c5a32fc08a88b7162a1d2c7948b210e523dd46de8ead00ce21dc10c89b91a8a2aa447b863d08e6287451880c30ad201cc72d8b250ac200a44ec888d155218f46de8d310c5a32fc08a88b7162e1ca40038b150e96019c10c89b9164621dc6a288f708e6287451889cd01823d2c20885771dae3ca45908f751d5a02d4592856116462e746988b170e5232fc0038b150ece019c6a288f708e615a472d8aa90c7a36f43168115116e08644dc80c1082213042a785551eea23a40f4825b13160994002808f007e0ae416782cd05a21b2438185b101262274088809d04c2057407e81a5005e00ec20084f51082124422c40b5995202ac72889bb0cf20a1c75c86eb0c920ecc0d4848b0afa15ac02482cd1afa27f44b08265016a364a061c20709a217dc32080c3195202ac72889bb050e1bac1d981a9091615f47658eb51d4235f474b8961020e204c6c940c38ad2396c4ec888d155218f46de8d310c5a32fc08a88b7162e1ca40038067043226e45928877139a2c8c2088f7511d207a412d898b04ca0014047827f018e02d629a83ec815735f42b1408f8c0e202c44689d90ece3b5c2b38f1915861a1c1134073800e03040148f4b16462c5c20884c1164a153c2aa8b9d0aee3b5c698862d197e045445b8b150e963ca459087291eea36f426e806b0d52017c24c82e905ca391c4b28aaf141626e44c582650e8200140398653195218644cf8e4f117e0bac1ac808f06f602742c6826f1076073c78c889b1afa19bc0ef84b3030e02aa039cdbd1a6218b465f8115000e12644b28b2516462e7458b86a91c8e22dc55789b90e82364c0358029111a27647a585610ece3b5c58a874b16421ca446889cd00ce21dc4fb8a0511ae267c7278d45117e0bac0398ca90c46259c12080b5043e11841a08a290f5102d659285611e522c847ba8f19062a030458a8b1700b6017c20884c1173a146432382931232027427c871681573d0c143884c811f03041c880d1072e00bc27786a080e72c5402f8b17098223a40f484890ae603ec04e806f82ba1632033c115134a351447b4039962e0124185402996462c942ac400795d62c4c0e98767164a2c4c0378b230d4a2c8405584d71e56194c653862b0efe202c6de8ead053e175c4188d450e3607a47a58d4d049e22dc31780070ab23b5c0648b1f1d32143465f80290ca6202c2eb8b2316420a7c38d88310ab2032458f81e90d4a106426b80190b1215140478899016900a6697860f01ee08644dc837301b201cc5918b21083214c426b84bf085600d419f808b01ea01440148067007101ce2588b250a623dd478c8449097e00d41a781e7067d001e653862b0efe2c4c329880b1a8a353412788b70c5e02ac7a585d703d220c45918b2500de1a9459084190a623dd426b8f2b1b7a3ab47238007144e277c40c888d01860d8478c8b1f1d320fac34884490856046c11684b101b624a449f8cbf13722b940ad8d2f065a271c76b87cd046a01cc0cb834e83a7143458a40d99642) (ReplayFast.packedGroup 6 0x198c329825b19520dc44bb8619043226e44a38a310c8201cc6be8e4f13760a1c37583b301322c541298b1702e214c4044875307de1fc44f540999d2e3a8475a8ecb09160dd47a583070cfe351414a867a81272c7c28c832b00d6198458f895d0e5e0c4428c8389162e11044f080d30d6208f435b877680d72c54129809280cf2c544ec888d0a6221dc07283eb068602fc3e8402f96462c5c0148b25000e12640638b1f06220df403540099c8e36f40038b23164a026458f80b5018e2c543a58d31197e04542ac80090ca632a430c899f1c9e396c31688b7155e26e44a389bb050e3ab474b877f1b2615dc31883610ad218f425086771d72192476b86eb0766158458b87291eea3d2c6a280ab0ad615f42458375060e35f415d40099e962c8c5928099163e02d40638cbf1a6215644ec85611a8a23dc6c98b170e52001c58a876700ce366c44680e513ee28141f5887711a213047568e971b7a391c316877f0aee18c41b08e5b0ad218f42508115116e2abc4dc89470cee3ae43248ed70a9e1554014853109ae0b8404f80c315862184004802f0522118c3fb8185127a1a4a017c461162e17e44888379005e028c07e87f702c605d451e87bb0ff1027e7238dbd1a622c5c3948b250ac22c8c04c8b1f016a031c65f8067133e393c72d862d022a22dc55789b9128e26ec1438ead1d2e1dfc6c985770c620d842b4863d094219dc75c86490ab23b5c37583b31d42351447b8f75013e15ac3148d7d134502d6592802901322c7c59180c7163e2c541f9800716462c5c02d89d90a9e155420c853109ae130416380b50cc6030404d8849005e245c07e815d05e9026e27f809b077902d61f9805f05322c8c2ac854f0aaa158420c853109ae272c43c892d12562124488802f036e0f9c0b786d705ea077204ccb25164615642b08b17000e0c4404c80b50cc2032422089e101a728d41c940b589623ab405a856901323a647238e5b1b7a34c43168cbf022a22dc55789b9128e19dc75c8ecf0efe364c2bb863106c218f42508641164a2c8c2ac8ed70dd60ecc0038b150e9615840148531162e1ca47ba803503c2393c4dd82f309160dd40698653195235f40ef86290ad619ec33f8f4b060d034e5928b230ab23b5c2588ead016a15a404c8e991c8e396c6de8d310c5a32fc08a88b7155e26e44a386771d723b3c37580290a6200d40f08e4f13760bcc2458375162e001c208877f1b2615dc31883610c7a128432083b3162a1d2c2b084d70e523dd47a583070cfe19ec2b5862901a62c94446856111d207a406d40d3995235f40ef40b581322c940148311164615842988b17000e02d433080c9146a0e4c4f080d881333d2c2588ead013215a46de8e471a6218b43bf8d930aee18c41b08e5b0c7a2c8c59280c7197e045445b8aaf1372251c5188641000e2c543a58559111a27643b38ed70ac200a42988b170e523dd42608411006a078472789bb050e1bac1d980d30ca632a46be81df0c5215ac2be848b06ea0c1c6a283aa81a72c5c19680e5129a253c15a80430386237a04ccb2516461554014800701d20a645928311083214c458b805f00b60fcc4d887531092221c349833b066e0e1c1c584270ada05bc03e80d3013103a658a80c71649036614c84d7162e245c2088a3505820fbc3aa40d381fa090c26340c395ce087a014cb2501862c7c18880070a320e245918b17082200a42b085590cc211044f0872d0e4603263b3882d0461031e2b08559111a2972061cb23164a00a43308a07111a0542049cb1f06222c5458b84c1082214641c487f113de09ec25a8a350386096c07980e8807739442b489bb1d5a28c433c82871d721bac324836a80532c94591854f0aaa2c5400384110076034401d8b1f09623ab45918007164a02d46de8b170e522c543a58d31197e045401480930ca632a430c837103fe3a6472d862d116e08644dc8a1d04a23ae476785690ac20e9431e84a10c823b5c37583b31e522c847ba8e471c9e26ec179848b1e9606a2049c0c700522c8c0038b25007602d44468b1f06222c5c20884c10ac215dc76b8b15197e1ca46988ead07d6024c4f080c3011a034c01f80ff05060f0406440d1963e14641888b1704120f5c1418239156e2a1c1828a0a81930d5c45740c79646001c592803b016a15a472d8b1709822c5458f83110a320e243f884b10ac215dc0148ed71a6218b465f8115116e1d2c7948b210e523dd46de8ead018e198c32987e719520dc46c98965155e18640ff80b90c7a26e450e82eb137619041798287075e122c7a5813e818f2c8c0038b25007602d458f8311162e10442b087670aee00a476b8b15197e1ca46988ead0126030c1eb8ab700a2095a061cb1f09623a6472d85690c5a045445b8b250ac2019c10c877f0c5e36f44dc83730c7a12843208f2916423dd472389470cee3ae476786eb0766393c4dd82f309163d2c0d440b5962e130458a8b1f062214641c487f10a9e155402f805b07e61034507826102ba03f435881c503821a4c1e98b2f012e047a049cd31197e04546be8d871b7a2ab449a408f8d56257201dcf4b16462c5c2608b250a9e15542b0857700523b5c698862d197e045445b8007162a1d2c3948f751b7a3ab44ec803b07ee0fcc1f28e5b0ad22234475834907d6194c6548371074a186431e8219137201cc50e808f1462))) (q (ReplayFast.packedGroup 6 0x3d2c6de8033197e2be46a28d4d035a22dc55789b9162a1d2c6c98ed700f600e46548f190b5e05344cf8a1d0075006e74c81010a5a006c2508d7d010e0ddc0ad86411b0e17b44cf87b90a520b742f58eb9069e3b3c78c86eb153228e41d981a909160bcc154862903be23246544093963e3a5c03d8039094232a478c85af029a267c16e8315055218a46be81a6807700240128b23164a09ac003874b0ece15dc7948b2110123dd46de8d7d0a3e17cc0d388010f7218a42f5803a8117102c3544055877a05b4007820b0083058c28f402580122c94591803301162c7c2588ead1d3201542b48e5b1b7a391c65f8af90efe2c8c0128b251afa05f431783610c7a12843208009164215842ac895d1e96001c2aa8029162a223476b8f291eea35146a681ad1b0e08144a386771d723b3c37583b30352122c17989bb1c9e07fc47b85af1a5e32a432989df0ee20fac020408b8ece32fc57c800700122c942b08b230ab20154446883100ee32a4579824f116e15a472d83a50c7a2c847a58025162a1d2c76b8e471e523dd46de80391a8a3c642d7814d043226e44a38a3101023a5c33b83151376393c0fd80731afa0d2a040c009164a1584591855910620284129888d1012001c4ae808b0142094c446880916461e5c3d185f30c061b9c040408b959e1a04333871b0103098c1a4800115b6197c0474055964a2c8c0128009000e1264019c76700a90096012882d0ece2c8c5928009153900a658f83110a320e244c6846500660f6455b40259b7a391c2bb8d93005234bc316877f0c620d8465f8115116e2abc4dc8741004a3a642508ead163e12c43208b250622158459185590132002476b854f0aaa3ca45908f75000e14641c48f4b0066022c0038b2500122c8c2aa854f0ab2009458f851906220e2472380291a5e00cc59085611e9636f42bb8d930c5a1dfc3188361197e045445b8aaf13721d0474c84a11d5a12c432080991dae2c547948f7507e602044cf8e4f01f23ae476786eb076606a424582f30bfa36f42bb8629013235f44d1408b934a01cc72d8e4f128e26ec1798287028100ce4468b1f0622355c4c684650066056c0e484b51206021441a846881032c7c188851907122c543a58cbf134a05344c6846502b62adc2cf80c0804b002459285610ece2c8c2ac88311dae36f472385771b2600a4697862d0efe18c41b08cbf022a22dc55789b90e82001c58a874b1e522c847ba80150072396c78c8569111a251c7a58a3100ee32a430c899f06b2159c44d8f3b1e7a2a0c24b803300122c843b38b250ac22c8c2ac8831002a3d2c7238dbd005234bc3168cbf022a22dc55789b91cb6251c44680391e32189404c8d451dae15dc6c9877f0c620d843a08007162a1d2c7948f751d5a26940398e4f0ace26ec79d8f3d09260a1c54086eb0352122c2be856b0c4632a40c1865314d6218c01240778ca618d40c0858e808f393c4dd40298ece00245928b2300aa2c942b08b230ab203546a28ed70e52391c7948b211eea36f47568cbf15f235344da88b7155e26e43a08029163e3a6425884a10c8215a403b8029162a0fcc02f8b2309ba2c9458f8311001215842a78555173a1d9c4048007098214641c4804703d2090c0e580c1095e1a4c17482e50fee282c0ba8265112a076c08740779cb6251c33b8eb91d9e1bac1d98f4b0352122c17989bb1c9e267c6be8d8680ab20b454e4047962a0f9c43e857280532c942b0800901aa391c6de8cbf15f21ca46a28d4d136a22dc55789b90e82001c58a874b0ece2c8c2ac85771b2600540148ca90b5e06f44cf8f4b1c8e393c4dd8e5b128e0a1c2b48a3106b22c942ac8ed70dd60ecc2b087291e522c847ba8ead0352122c2be856b0c5235f44d140398ee6073c4d34029911a194c31a89e3125613ca004cb2500aa2c8c01480090072155457580070a1a011a02ac039164a2c8c58b8029001215645758419012500e65918007162e00a40048b1500721d9c592854f0aaa00fc264841905a6015415c827080ab2c9416981710142094c0b985310d560984067820b1412020429187bd010e01541564039964a2c8c58b802900122bac00380390a1a026c2aa804796462c5c2648aeb0cc2032458f831104ee148c02487cf008e0fbc1eb87fd02c6066c41687670a6201dc58b80490992066c3e780470ab22bac298808b0f7e297443c8b1f04ee14bc2bc40778a2e01dc349827d000a0a4456c80870eaa1d1c2f7409b8ab22bac20c80938b12226452e403996462c940148b170012156476b8dbd000e35f46988cbf022a361c4cf85770e52364c2b08099134618a4728862d02fa2abc4dc80931cb6287457782870dd6153c2648555162a10440688039007e026c01e8639011601243a184191eea3ab42b489d9146219047a5858905720b4416782cd14160ecc04f8e971d423ad4765848b06ea0c1c33f867b0176001c3a585771b261ca46de80b50ca632a405540b58a622c8c26b83eb071e1fdc0e2876500a902ae6a28960813f14643a989c4813332fc6a288f681272b7458b406780c20fd2017c90b1212282c243400980122c9459185590ac200a458b800702e2024c004802f0ad2396c5918b1700522c940b88007082213042ac8ed70ac2391c698862d0efe1ca47ba8dbd1d5a031c58a8cbf0e96094c0508115116e18bc1b0863d00ce) (q (ReplayFast.packedGroup 6 0x2c540508a79024e1f9c1c6808506c611341ec820c801f1094007403993c20f242204035962e2c5420a808900d5009658a84d7080610ac11683bf05320fcc02f82b108da283c0b784310b1a12ba00dce471cb615a43fd4009874e13742bd400780122c9400380331645001e5928b23004a001c58f8b150622006c0b984d7100e153c2aa8531153e1aac0fa830e800f2c8c59280c7162a0094591801b164a002454f80a10a62202400384ff077a258c020841c800f0094591801b164a15840048a9f0ab21d9c41880a104a614c4404800700fe078c0f283430f8a1c6c3738119112100965918b25006a00242b0801b09ae00cc58a84ff000e013401f83bd083a13ec0b78ead06223a5c6de8cbf15f235146a681ad116e2abc4dc80d50e962c7c00a86a5195216bc0a6899f0c72128416e8eb90c92156476b85771b2614c47ba8d7d02be00943ff86291d9e394457786eb1d420ecc75a8ecb091600f401c82d4807b158478c803c809b3ab4592803506223a5c6de8b23001200cc65f8af90ac235146a681ad116e2abc4dc80d5000e2c543a58b1f002a1a9465485af029a267c31c84a105ba3ae43248e5b143a156443c8ed70a9e155400d84190a62135c7ba8e4710ee22344ec8e4f0cc60edc4dd82871d421bac75a83b3009a3b2c245803d1e3200e47a580ba809b030458a8ec111b20e641a9835505fa2274065846e806b001c5918b25001200cc58a804d007e153c2aa801b09ae013c591800700362c940048033162a01346be8dbd197e2be42b08d451a9a06b445b8aaf13721d2c3b385591062035476b85771b26106426b8f751d5a005403d8ca90b5e05344cf8639006a3a5c25082dd1d72192403180390856057c01287ff0c523b3c7288aef1d423ad47658f4b0175018e7568dbd16462c940048033197e2be42b08d451a9a06b445b8aaf137203540038b150e96006c02687670ab220c403d8ca90b5e05344cf8639006a3a5c250801505ba3ae43248e5b143a3b5c2bb8d931eea3c6444d8d7d02be00943148e5115de0a1c75086eb1d6a35146de8569007a122c2be8ecb0e4e0e643ff815b003234bc4b0404f963e03fc20d83d704c2013c04640359646006c592800900662c543b385610ab220c403d84bf000e00fc20c85311012106c1eb8753050609ac28c80350a3e20040318ac3007220741bb890d12b6253c0344063889e0ff403e804500c501a6335832c80ab135c027c16f03e901365928561001203546de8b23006632fc57c8d451a9a06b445b8aaf1372391c3a08559162a3b5c00d8f751d5a013c02a8b1f1d3212c402684a10c82396c2b489470cee3ae47678077000e002400d8b251646013c02a8b1f00662c540268555005235f40048b250ac22c8c2ac8f4b163e12c47568e990ad236f40198cbf15f235146a681ad116e2abc4dc8e471cb6251c33b8eb91d9e03543a084a10c823b5c37583b3111a2a6458a85771b26006c7ba80071b0e267c72789bb05e6122c1ba83070cfe19ec2b58629004a268c65488f70ca623a43e689df0f8e34bc03488d301bd01de6be8d87133e393c4dd82f31e9602ea02aca990de21d9c404888d120a0d02027c01b164a158400480d51b7a2c8c0198cbf15f235146a681ad116e2abc4dc8e470e822c542ac8ed71eea3ab478c804f1e322c942b0800901aa36f45918033197e2be46a28d4d035a22dc55789b91c8e1d040038b150e961d9c2ac88311dae15dc6c98f751d5a005472d888d0ad2251c03b8a31195216bc0a6899f1c9e0d644dd889b050e1bac01e848b0afa15ac3148d7d0049013e58f8e9909621284320889b009a396c2b489470cee3ae476786eb007a122c17989bb1c9e267c6be8d86809b153c2aa84190a62135c424838b070e072414b87f7096e05bc17a84ae807b212c78e8f4b0e7d00ee026840e80731bc43b3883110122b0c0e787731076279c36985ff0402180a012cb150e9632fc2d781a68037009459184bf164a102c0048809000e15842ac85550a9e006c01d888d007219840638a0710ee110458f80ff13c2229c141851912ba023429684e50e5e078c1c583870392018435b83c1067e1f8c0bb88a302d207cc14d875b115e051c02780eb04cd00e63b38009164a15845918559106200f458f801b0816001c0128b15007e028412985351642202401c80550ac21564418880909ea1aac0008279134e058c38d85f30f2e224202ac07f0652015203fcb250ac21564418825310121c54291807f0be6147c2cd87970416021c2ff868102da2824386858a80ff276420581630dce056409589a70002214c130807f0a0500f600d8b23164a102c0038025162a00fc00484bf10120c441eb828304d614644ae808f0ba21cbc01e8b2312ba1cbc0408b14807b06d4080852d06ae021c1bb88370bda01440548a33145a1e643cd84c4807712fc20584dd056e12ba00dcb251646156476b8561004a001c01e8f29164200247ba8dbd1b2615dc3b380331062351458a8cbf0e962be46a681ad116e2abc4dc85691e96022c72d863d012600942b48007007a2c8c592800910122c843b385590ac2022c72d863d1e9622346de8033197e2be46a28d4d035a22dc55789b9162a1d2c2bb8ed71e523dd475684b106220f5c141826b0a32006c5928025000e15a401e8b2300122c843b385590ac220c40458e5b0c7a) (ReplayFast.packedGroup 6 0x3447238077053a1edc6be806a80ef1d2c16c867f1afa1572035ca7d1115015e3b387731062162c41d853880ab32a472d81988097001c0568e991cb615a45758b250ab6035431e84a1059632a431580050e5235146a689b5116e2abc6de89b9173a3dd458f85771b263b5c7a5804b1e96001c0568e991cb615a45758b250ab6035431e84a1059632a431580050e5235146a689b5116e2abc6de89b916421d2c7ba8b1f0ece15dc6c98ed710121bc40198cbf0b5e06f44cf82dd017226ec7508ebb133a192c05d871300aa135c5ce8b1f07ae00fc3bc82cf0572003202ac56b0c5235f44d1404b9a62183c4d2899f05ba02e44dd8ea11d76267432580bb0e26012c00380ad0e2634c459084d70e962c7c1658ca90ad2396c3b385770e520f5c024877909920b3c1668d7d1416258465f8661146e187441680c910ee066c209853112fe03bc385404b8ad618a46be89a2802b27fc44687e4800b2c9458b88090de2054c0038015046e2c8c00284dd15d601543b9805f0d3e0ce441d858707ee012c12981ee8097001c5758b1710121bc40a980150ee62c8c02a823704c60ce441d858714021e042cb861b000a017c56b84dd1532030c152826d026200c4047826910d625d418e4031836e0f9c0ba81e90ed9005658b8b23000a005458f803101020152018cb171646001400a8e991a5e18b40038aeb10121bc40a9804b0e361a7c65f8115116e2abc2ad8dbd1372035402a874b00d61dc46548619133e18e42508f75067215dc6c98d45163e3d2c54c8ed713fe0bdc03b8b1710121bc40a9800700961c6c5758b230ab61d9c03585d710762154000866709ee198c3b8800500aa017c59084dd15321cac03d805709ba2c8403d854f0aaa1c6c02f8419002a2c7c3ac83cb036e00fc15b816f00620b7c19f405780ae13745908015163e001c4ff871b06720f6c3b38809007e0adc19f82d70019015e46180570a520a3c50d8175044606dc2d481d50a6d01de6ac839d011622e472885fd1c8e03147508ebb133a192c05d87131afa0d9a035c00715d62c5c40486f102a6012c38d83390fc227fc2c34057962e2a641e588c30a52286c0ba82230a2216a429f86fc80972c8c0028b1700aa20243788aeb024a1d9c09185a300be2c8420c85550a9e156c44881e911de2c842988037091100c61dc888d032627fc19c826309aa0bdc00082610106042c1df80cd09e22142002cb2515d6001c4468193162e20243788153000a1b0c0ce4005800e22345758b23162e20243788153000a052c0354005962e20243788a99000e27fc4468b231642106426b800507e20a6c02581730a6611ac1618aeb02a62c5412980310e361fa43bb80770fd60ce40308275090e0bdc47e83ff114a1d4411186ec806300145908b23000e106426b83f105362bac58b880915321bc42d189ff111a012c591815301861d9c0a582a30b3a20bc3cb8057087e2aec290400595d6001c4468193162e1d9c002866101261efa002cb17164601543a580071eea15dc697862d15d60b2c6548245116e2abc6c98d450efe18bc0568e99163e27fc2b48e5b1e962024378815315323b5c65f861900820dcc31e84a100621c6c19c858705ee1fbc6de899f05ba01fc58b88090de22a6400389ff111a2bac0c980310b1621b40258b230aaa02b474c8d2f0c5a0b2c6548245116e2abc02a874b197e186402081530e360ce42c387ef1b7a267c16e87e105ee396c2b4877f0c5e0dcc31e84a11eea1d9c2bb8d931642135c58f80c31dae1cac03d809b04be097456a86fd04560ffc134832f000a171c2e584e90aa21d7419881d5143609943de88008137351444689ff1e962c5c02b8907114e08fc04f407f9ab20e7404588b91ca215ac577807e812720b449886da80ff3a8c03f405791fa23fc19785cf0139012e48480dd11f900c600380ad1d32396c2b48d2f0c5a2bac1658ca9048a22dc557877f0c5e2c5c59180550e9632fc30c804106e618f42508f750ece15dc6c98d45111a27fc7a588090de2054c54c80c31dae168c0d1803105ba15542ad8891054620bc070809f061a12e419c826f162e2c8c02a8ed71e962bac00380ad059632a46a28d930aee3dd474c8e5b0ad234bc3168245116e2abc3bf862f0e9632fc30c804106e618f4250880915321bc40d1803105ba15542ad8891105e168c06187670546038404f803f163e0f5c0f488830b42012c0918b210832135c1dc807b01360f04130809314be015c1df8265141a042a04fc6431d322c7c6978b171c8e393c4dd8ea11d76267405d8713130a00a4045409d84961e2204dcb1f07ae020c335810b025a09f2049c04b162e20242d1876716462c8426b8007015a2c7c44689ff07ae0c3445684b911fa1c444be897b0536219c12587890d5e1c0c55582610f5613a404181750276042c05b83be81032c8454f8080811f2c5c2d987008103050c044808081172c543a58cbf1afa1832040cb210d3a177c130407f8e263aec4ce864b017501ee0b581cd0fed01de3f58a1504c9015658a8032801b2c7c2a785550622015404e800c80ab098402a881b069a021c1dd400d963e020c006832109ea0d1a035c1930cc21efc034c93113cd018e58a866105f501360268b24809f0b2c575404d800e156450186450f9a2baa020cd930aee25aa003c00716462c942ad403d963e)))) (q (q (ReplayFast.packedGroup 6 0x8426e8b250016106401c828f08ea182a01cc007000a002c00c8b15164a2bac51b8661005607a443c8697163e008455e89e104aa13741b48039000a00840038019162a2bac330802b03d228dc26e87b500c2252a01cc265010a00e403084eb0a9e07f41d1844c80732c54330894a805f00bc0a78215162a1984501876715ae0c9c30e882d1356004c54587b2805f2c5450180628057001c0108019162a280c015800700322c54501800b00ce018a015c06311e605e4509402780162c940108b2102e61b8a010cb2300322c543308aeb111a0d740038a37126624c45928a0300160014061802110e620cc2ad8027074e135c3af87810d8614f449d81bb1311009e0038aeb00322c540028a37126224cc330800b164a156c010888d06ba009c0f486bd0092002c0138b6b000a2bac00c8021000e2c5451b802b03d22c544198873111a198450180c300c20474123831700760c8c42e802f14b225bc1198160805706dc0e1800715d6006458a8697000a28dc330800b164a009c0f48879163e008401580390a321d6a024c04b042a0122017c88d162a280c2e2883310e61984061831700760c8c0e88a5b0cba0ffa015c289037e13ac03081d10029009e0038aeb00322c540028a37126224cc330800b164a156c010888d06ba015c0038b15146e198434b8b1f10f22c940b9841907ea00ac3748807004e07940174057809601240ba806105e1012e58a883310e622343308a03018601242e087810d8614f43b18acb1275012658a8a0300c5008600382cb19522c5434b8b1f0cc200e422085691cb632f457c87291a8a35344da88b71d3228dc499887912623dd45928a031dae2c840b984d70a66106446e846b029635f414d8dbd009622246c3855302f626e431e82dd094200840f486bd0b163d2c6988049111a0a2453288fd03a20f32024c1450ac639444dd8ea11d76267432580bb0e2615ac024877909920af4453854f0166103c35585c1019e1e04289823100e9008658a8b211406019c03140199646001c02e80050016094c5758007164a022400c8369151a137402d81430042163437f8423077209cc13283bf010a0b2c44684af031e0634081810d0d16015a02ec0ad163d015e3328abc8097183c2d78d310b161f0c29c402f911a2af443b89e1082a1ba428c8261016202bc30580710a090066003801910e62bac446819313fe2c9411b80050016094c061876715ae00bc02586610cc619a441d86c30dca1bec0aa85dd0bc61f8453a83a70f66055c00a8061031202541f481b1040615542a781f70d2607140e084ab074204cc28b81208097030c002800b0032001c4ff888d005e2c942ad8aeb032608dc3b3887304a6161c55e88d113ae012c003888d15d62af44f089d7000a0064592855b0ece234443b89ff0b0e2b5c43980c300c20f3c2198247121214a455281bb16622aec31980d7132a26ac0e384c10a321f54156404b80960e9c36c805d1426085435e404b95ae0bc40ba8a130ec62a945518be50b762cc44b88632805f001c56b876710e6094c3bb8a43038e01844d583cf086624244818529154a291c52d87b3104e04da00cc00500162c84383888d000e27fc57582cb148601841298777038e135c0b987eb00322a7c5928767011214cc20c83f102ca11ac398829b077e14ac13a808511fa24c429483cd005e1bbc2e187a10dea20ec55e823113c2040c0c7818b123a1084059826080172bac0038b250096002c58a8a371646001c3b38b150cc220b430e8a030ab6004c4f6806a804b1d9c42b81350279002e5928b230ab6002c0038b23000a012c592802514160b943744025815a006420c8b1f041e0ba417282ed0a620acc1c2400b9e5215dc6a2800b1b2618c40038aeb059632a431580050e5235344da88b7155e2c940258025046e22340c98add1c8e18dc59184dd10e62b5c0568e9913fe017c3b380c31dae36f402b89b91a621d0430784a1134a267c07c8e4f00ee19841ae861d105a142440a8a4b05de085409886b31546240203bcd3115ba391c7a58f751d322c7c3a58729197e022c2fe8ea11d76267432586eb0c1206a424587131afa0d9a012cb23164a156c0038aeb059632a431580050e5235146a689b5116e2abc6de89b901aa012c0568e990ece2c942bb8d931e962b747238741094201dc592804b0066009203bcd310c1e26944cf80f9017201dc51b861d105a01aa03bcd311c8e3dd474c8b1f0e9615dc3948ed7197e022c2fe8ea11d76267432580bb0e2635f41b3406b96421b8c4bf80ee804b2c84298802480971d9c0038aeb13fe22340c9806b000e2bac1658ca90c5600143948d451a9a26d445b8aaf015a3a6458f888d032615a472d8767164a15dc6c980c31dae012c591823715ae15542a7855b1b7a03544dc863d0942015c698860f134a267c16e80b913763a8475d899d0c961bac3048055197e19841ae861d105a292c0d7857a8097012c591406b962a018c3308a3706ba01842e0893103562c840358175042a20f4284821b05e101ae58a882d0c3a19843b380c3102a1ec456a897b12da1edc53086d10b76216c3f64055963e32a431587291a8a35344da88b7155e26e474c8d310c1e26944cf82dd0aee364c05c89bb1d423aec4ce86eb1e96001c56b874b1eea15a472d876700aa1c4c245837503520c1c794841109ae) (q (ReplayFast.packedGroup 6 0x24c419c858b04de048c05282610b1a17d2005c5870cca0442000cb25163e0c4400680070ece2c540018b23197e2c94002840b013e3b5c404801103d20924025871b1e961aa457586d30cce20ec27b80011c8e36f456b86fd020a1d2c57c8d4515921dc465481bd133e393c74c88b7155e26e407c89650e8212842f585771b262c942058b1f0a323c6400580210d061cd4461876b050a020c48d40219a5e188c2fe84b11d42190c4db889b0dd6024c03d822500ee35f42a1836700423d0a008c76716462c9404f8aeb0ab620c40128b15000e22340c98011007100965918b25162a000c02f84dd163e14640d9838904c9008633e809c80072c7c59283110005003e58a825303c61aac3f980590129000e58a800304a62c9458f8089164614640078017003a04b44ae84b503c62082007c0211c8e3a6472d856916462c940018005163e156c1818007013e013c65483a50c7a128465f8b150e9600ac44681931b7a1554129800f1e5227fc76b8f1909622574014872f1afa008c4188d87137200446a28f4b0036096c2d78643131601cc44d866f1c9e01ec4dd82251d421c1403b402395f222dc0de8218804322340018005163e2c9428c8b2308162c541298089000e27fc006887310120f5c13584bf0506023403580a9025e01440228283097e102c012816d082a008448588ab115a008a012c3c1095e254c4858176804716e40ea85a480072c9458f831115d62c8c592855b01aa35143b38831001e3ca400389ff001a21cc72d8cbf15f22c543a5809f1dae001458f85191d323c6444685690596064c31e8ca91e96128401585af116e25a405a8aaf00820b740018017003a09d439380850c8602ac44d8e471c9e26ec75089b70dd6257c339807b044a01dc2a18f431e7a12b40ca8a3f08fe008c03a40039d3232fc57c8b150e96001c575809f059632a401588b7155e2c8c592855b1a8a16bc4b48041016a0b7472d80d50ad218f4250800d0ece3d2c44688310a9e155456b800f1e5227fc76b8b1f000a3c640128b15000e2bac04f82cb16462c940068767111a064c4ff8873000a102c58f851910120f5c13584bf05062564470852d011a255c04380a90aea17b400184ed0a521c0c4bc88b1116a22cc42789cd14d219940c840259c8e393c4dd84b11d42190c4db889b0dd6257c339807b044a01dc2a18f431e763cf424785eb131612543e586150f721bf4028876903d2044419c8a9080470a1425a40118cca01a4548400f801a2c545928b23013e2c7c0078089004621e418f8aeb02e6094c00389ff10e622342c380210972227c4ff8873153e290c130806104de00442194023964a003c2998b15163e022459180050816052c006809f0a32201c39781e3060620c40b98253000e27fc439888d0326008454f8a43004609840308275000210cc1e6858b04c6294424f402382e6094c26b87eb153e1ddc282826106361144058827b0516029a007cb25163e0c44007401194a2044a007c5771b262c8c26b80050892396c0068cbf15f22c543a58b25013e3b5c58f8e991e32001c7a5888d0ad202b445b811b15d6156c0128dbd01aa32a44dc8d450c7a16bc4b484a1016a0b740078e471c9e26ec75084b10c8626dc44d86eb012601ec11280770a863d0c0478f1d0f1a19f44c286291afa069a007cb2508162c7c28c84bf12b203fc4ab84af08b60f0403e8714801b2c545928b2308162c7c28c80071642135c01e871b0e3a0ce4006825302e614cc16187eb153e14144ff83db010a004418f83b90d56003c03c84390689004658f8b250a32201c0168070801b00f4591800d000e1c7438d833915d62c9459084d7162a2c7c4ff83db111a2a440d08011058a008a01bc2bf0e8900462a78555162a017c59084d7081614c400883f3052610ac01b8a0e801b001c4ff803d0e3a1c6c19c8cbf15f235147a58b23164200142248f2b162a1d2c04f8ed7164a3c6444680ad097222dc08d89df195216bc4b480b506be20ec00080a116462c9400389ff163e0f6c3b3880904d60a0c01f800c81432bac2b48d9315f215dc040804106e6026c72d8a1d14623a6416e8b1f1c8e393c4dd84b11d42190c4db80a0807b2c9458f8311164a02bc5908b1516462c7c20588070e5e202418984d707e214cc0b984d304a60b0c23b846b077e155401e40b795d614aa057cb25015e0c4458f40b59b26366c2bb8b150e9632fc4f48d7d034d02be5928b1f015e1d9c5918b21162a102c404800713fe2bac2ad8313106214c439680c110020f6c1b687bd067226044bf89130f5502be5928b2316421d9c4048aeb0246156c02581e90b0102b60158ca915d6299a055cb1f07ae14b2015c1150e1e00aa050c89b0cde1bac4c8409f964a2c8c2ac409d924e023a04dce5b0ad218f2049c84b0ce1023e4258f3481031dfc318407f8efe18ba03dcf75076901de7ba845480eb0d94131403189d600c2035c101163d018e2058b2480bb012417340578ab22c92025c59d163901261228618807729f416c87b7053900e658a812f00a20442017c139107100b613d86aa800b0014591402b86b626d2002c0050ab22c92013c1b903d2165403084ea80430f3c56088fe8033094c016400b95ae052453d4005964622340038aeb00322c54002800b164a156c51b89311266198401581e90d7a008401384dd005e) (ReplayFast.packedGroup 5 0x22345918057157a2774005835d1d322c942ad8aa91b7a34c431682c9116e1ca46a2804d1952183c4d282191372026c2508ed710663d2c78c8907114e391c00d801100022c5c5928007000a2c7c446866100ae2af44f089ff10f61efc26b865102e60e4c4c086b10032009a008cf29002220a44018acf12b900561e7878302ee01842e08aa309d61e040e180e30a7a391c00d893b00220a847948841100e019c11083a303f207c404280bc80232ae40cf8643113619bc03d822500ee150c7a1895f0dd626dc75081ff008d002600580070006223435f8767105a05240048aeb0f7e27b42e080148013002c0038ad70ece000c5918001162e0024422400380022c7c4468b23164a00d45758b2500223b5c005800715ae1d9c0008d310c5a32fc08a88b7155e2c8c58b854f000a2c543a584111e9621cc4ff8e5b0e523a6478c80031dae002c0038ad70ece0004698862d197e045445b8aaf16462c5c592854f162a001420887291d323c6426b855b0aaa00ec6de809912ca26e44d2809b133e128416e864311360154533800680073ca400e800714ce3a640008d310c5a32fc08a88b7155e01fc58a874b195201240208373013612841b88ed7162e002c3948b1f000a3c6448589091416270c0018dbd1151007673883cf02ee060c6a2803b19520dc402e855b0aaa012405a80e71b7a0b7419e864311360152008cb230ab1002e590800b08062c8a005c00b0cc2000458b8011146a2bac064401180022c5c5908b25000e002c50186611646135c2608aeb0b0612bc26c889910f22af44f0839280172c8400584031645003e58a812d003e130402f81090fae22741ec83d304860964048806f086d003600e8a9280172c545908001162e2c7c0028b250a32002c2718b230982153c02d800d002e282c02181c30c8e0bfc1808743077211f401b87150fe61bfc2aa806508e2014c236400d963e2c8458a8b250016138c59082af0a62247c1f98299070a025c282400b964a2c840008b17164600142608aeb163e111426b800713fe396c3288d31197e045458a874b08923cac3948e991e3215a44468f4b0b0612bc76b82cb0ab632a41b88dbd00920e9401189b90c7a128400181730a660064059890d016e003c24640039b26267c2bb80b905ba26ec7508a48800300045918b25006500060018499000e27fc0038767162a2c9458f880900022bac00581e90492012c36988310e36199c27b833909aa0c44396400b800600045758b15025a017c04f800d10f2002a006c00115d62c945918003162a04b400f801d002e017c26e840b013e2c7c003855b001a09ec204400d8ece20c4404800b1266))) (q (ReplayFast.packedGroup 4 0x5fc08b850d041e0b044f08b25002a0422008c5830436004c34f400f863221ea006c00100062c5458b8005164a2c8c260805b09ba0b1c57580151e96101c1078555003200343328b1f00022c5c58a8017164a00142ac800714ce104408483d31dae3c640058ad70ece137401d8e991a6218b465f8115116e2abc3a58ca9009201046c9857701020dcc1b880b50c72128472380f90c86226c727854f00be1ca46a2808b0bfa3a844db86eb00222c7c00b8b25000a000458b8559000e299c58a841107e6003a008cf2912be19cc03d822500ee150c7a1843d04860704225400d802e000458a8b25162e156458f800714ce153c28c8abd13c2003405f8311002100665918003000a000458b8b2509822c5402d8015041e0afc20883bf09ba2c7c28c805f0016001c56b82650d26191c50587f305c604a40518030802b2c7c28c8b17003e002432383b880232c7c0428b1709822c5402f8071089a09ec03683a907461bfc0ae80fd10820fe412c857280132c7c140802e80073a640028b1f00022c5c446800b000e000c5918b250012156c1818aa91b7a34c431682c9116e1ca46a2851900ae27fc330887b009a32a430789a5043226e404d84a10aaa2af44f087bf12623b5c2a7883308223d2c4398f1906ba277400a8661000e001458f8001162e) (q (ReplayFast.packedGroup 3 0xc00282cb1636001c58c40058ab22c8a001cb23163a156a000c001163a156c5914001964a2c8c00389ff000224944758558800300040318b228003000458b8b1f000e000c006866114062c8c26084dd15d60b1c5928559001e001455e801713c20e4a002cb2300022c5c00184dd163e001426082c715d61044003800d140619840058519001e00241b48264801b002c24c80028017000458b80030016001c3b38ad7001a1984501882d0c3a216440a81ed02ea2c8c26084dd0efa2bac0088001162e003441680070cc2000c30e81ed1646002c56b84dd0062070c0028aeb0ece20540ba877d082213045018b1f00b6) (ReplayFast.packedGroup 0 0x1636000c58c80011649000e59285611626))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008040000000000008000020008000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008040000000000008000020008000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008040000000000008000020008000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 87, 101, 123, 174, 183, 205, 207, 219, 234, 242] 0x404000800a000008040000000000008000020008000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)
