import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc758723e)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x610a212422843084)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x160eba572))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12f82e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3946686d)) (.fork (leaf 0xf21d42a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe2dbe37a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2844e895) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x113e2043e)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1da1b435865) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd5da4346)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x10960b414)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xeedd63aa)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb6d66234)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x121e3c272)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 6 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 28 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61bc3686b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xced96242)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xde13c1780f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x102dfe3fa)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e42c839) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a8d3)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1378be)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1de1bc35867) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdcdb224a)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762744d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10e615266)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2744688b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12d8aa)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xbfd782ee)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12964b276)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a433829) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x18620c21803)) (.fork (leaf 0x1a224446889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xffdf83ee)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xee1cc33857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1288a0)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1368bc)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da39471865)) (.fork (leaf 0x1da1b42682d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd9dac248)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x20230440841)) (.fork (leaf 0x1b22644a889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1338b6)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x11e23445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12c828)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xbbd702de)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x125643484)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61ac2582b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd259d338)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105e04262)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043e841) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xeb5cf252)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb2d5e2ba)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11de34270)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d239464869)) (.fork (leaf 0x1e61dc39863) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdf5b736c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x110e1a432)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x5b036)) (.fork (leaf 0x19a2744680d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfadee25c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc357f2fc)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12d653278)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235464859)) (.fork (leaf 0xd219c32849) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x120810)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x12223c46889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfedf63ea)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e23bc678af)) (.fork (leaf 0xea1942a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe3dc037e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1622bc568ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2b3))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x114e22442)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d2394718c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd7da8248)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x117197) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10a60d418)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19224444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf0dda256)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb8d6a236)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13a844)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61bc35863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd0d9a244)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x103e003fe)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe95cb252)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb0d5a2b2)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11be3026e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021c434851) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12681c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20238440861)) (.fork (leaf 0x17627c4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10fe18268)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x87)) (.fork (leaf 0x19a2744888d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf8dea25a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11e80c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13c8c8)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d21a433849) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x19222424809)) (.fork (leaf 0x340580a012223846010) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x101dfc260)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xee19c2b837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe6dc6250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da394668c5)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x117e2826c)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdbdb024a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4e89b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10d613266)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x110a1f)) (.fork (leaf 0x19623c45883) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf4de2258)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbdd742e6)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13b846)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd45a1246)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xea1941a825)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x107607262)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x12622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xed5d3254)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb4d62234)) (leaf 0x1141a1)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11fe38270)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ea1d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe0dba24c)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3345688d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x111e1c436)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x72064)) (.fork (leaf 0x19e27c4788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfbdf03de)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11f80e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f65727a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 27 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc7d8830e)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x640a813024043084)) (.fork (leaf 0x11018f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfe5f525e)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe35bf37c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x114621440)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x141852))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x124818)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x109e0c416)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12b8a6)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xb7d68236)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x122e3e272)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61b43584b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x122814)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2744a893) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x129822)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11ae2e26e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde19c2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdd5b324a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb215c2a853)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x134838)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x85)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a864))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf7de825a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xc0d7a2f2)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12a64d276)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a433849) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1322240c809)) (.fork (leaf 0x1a228448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x130830)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1458da))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe65c5250)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11762726c)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21bc3384f) (leaf 0x142854))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12589a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xda19426845)) (.fork (leaf 0x1b22844c889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10ce12266)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15623445883) (leaf 0x149862))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf3de0258)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbcd722e2)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x126645274)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b435865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x123816)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xda19416825)) (.fork (leaf 0x16e2644b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x106605262)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x20220438841) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12a8a4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x11a804)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x10218428821) (leaf 0x11ee36270)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x145683504))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe05b924c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1422744d895) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11161b434)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x6704e)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc4581300)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13d84a)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d21a433865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12620c09803)) (.fork (leaf 0x16224447889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xff5f73ec)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x114a27)) (.fork (leaf 0x1ea1d432835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe45c1380)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x115623444)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239471865)) (.fork (leaf 0xda1942682d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd8daa248)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1722d41c835)) (.fork (leaf 0x1422644a889) (leaf 0x151872))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ae0e41a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf1ddc256)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb9d6c236)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x124e42274)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61bc3582b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd1d9c244)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1318b2)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea5cd252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb1d5c2b6)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x138840)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x144681286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdedb624c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xde1ac33863)) (.fork (leaf 0x17627c4d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x110619430)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x5602c)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e82c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc2d7e23c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12c651278)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23746689d)) (.fork (leaf 0xf21a432849) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xcdd94242)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a625c49883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1025fd3f8)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe75c7250)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c678c7)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x118e2a26c)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xde1ac3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdc5b124a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xa213c2684b)) (.fork (leaf 0x1762744d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10de14266)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1962ac45883) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf5de4258)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11d88a)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x128649276)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xda1ac3284d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd55a3246)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xde19c17827)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x108e0a264)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x18622c41803) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee5d5254)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb5d64234)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1398c2)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x146685508))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe25bd24e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ba2744d895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11361f26a)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x79072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xfcdf225c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xc658523e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13065927a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 10 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc758730c)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2402803004003004)) (.fork (leaf 0x10d18f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12f8ae)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1d432855) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe35bf24e)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2844e88d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11462126a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd65a5348)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x109e0c264)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12b826)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11b806)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12263d272)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61b435863) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xcf597242)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea1541a815)) (.fork (leaf 0x13a2644a893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1035ff260)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe7dc838e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc6a8d3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11a62d26e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xde1ac2782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdcdb2362)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b62744d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10e615428)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x5)) (.fork (leaf 0x19a2744688b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf75e725a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc05792f0)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x129e4c276)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d21c434867) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xcb58f240)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12222408809)) (.fork (leaf 0x16228448889) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1005f93f0)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xee1cc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe5dc4250)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x116e2626c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0xe21bc35867) (leaf 0x13f677282))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12581a)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0xba15426845)) (.fork (leaf 0x1722844c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10c611266)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1181f7)) (.fork (leaf 0x13623445883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12c8a8)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbc5712e0)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125e44274)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd2d9e33a)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744a815) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x105e04406)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x20220438861) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12a824)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb355f2bc)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11e635270)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239454869)) (.fork (leaf 0x1e61dc39853) (leaf 0x145683286))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdfdb824c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11161b268)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x6604c)) (.fork (leaf 0x19e27c4888f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc3d802fe)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12de54278)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b23544c859)) (.fork (leaf 0xd219c32829) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x120890)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11620c05803)) (.fork (leaf 0x14224447889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb615429813) (leaf 0xff5f725e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe45c124e)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11562326a)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d2394718a5)) (.fork (leaf 0xe21b42682d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xd85a9248)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x720dc1a833)) (.fork (leaf 0x1722644b889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10ae0e264)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15226444809) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb956b236)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13a8c4)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 22 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61bc3584b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd159b244)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2744c895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x131832)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe9dcc252)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb155b2b4)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11c63126e)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23a472869)) (.fork (leaf 0x1021c428831) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12689c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd219c32863)) (.fork (leaf 0x1b627c4d893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x110619268)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x4e01c)) (.fork (leaf 0x19a2b44888d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x11e88c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12be50278)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1d21a433829) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xcd593242)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xda1341680d)) (.fork (leaf 0x12e25449883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1025fd260)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe6dc638a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3946a8c5)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11862926c)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1bc35867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdbdb035e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xee19c2b847)) (.fork (leaf 0x1b627c4e89b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10d613424)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19626c45883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf55e3258)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11d80a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b8c6)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1b435865) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1328b4)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14622c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xeddd4254)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb5563234)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x139842)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x146685286))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12789e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2744d895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13583a)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfc5f13e0)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11f88e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12fe5827a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xc8589310)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x11318f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfedf625e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3345686d)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe3dc024e)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2744a88d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x114e2226a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3a4728e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x124898)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1622b41882d)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10a60d264)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15224444809) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb8569236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12363f272)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61b43582b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x122894)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1aa2744a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x103e00260)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1298a2)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11b62f26e)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021c436851) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdd5b3364)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762744d81b) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1348b8)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x7)) (.fork (leaf 0x15a2744888d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf85e925a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xc157b2f4)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13c848)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d21e434867) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x121812)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x15222414809)) (.fork (leaf 0x1a22c448889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1308b0)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e638c698b3)) (.fork (leaf 0xfe1dc33857) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe65c5388)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2844f88f) (leaf 0x63e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11762744c)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3382f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdb5af24a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xea1942a845)) (.fork (leaf 0x13e2744d893) (leaf 0x152874))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ce12422)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0x15623c45883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf45e1258)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbd5732e4)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x126e46274)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21b43584d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x123896)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x15a29416825)) (.fork (leaf 0x1ae2644b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x106e06262)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x20220430841) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xecdd2254)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb4561234)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11f637270)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e23b4728ad)) (.fork (leaf 0xea1cc32835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe05b9370)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ba2844e89b) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x111e1c268)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x6a054)) (.fork (leaf 0x15e27c4788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc4d82302)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x13d8ca)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 17 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 1 2 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21a433849) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xca58d240)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14620c11803)) (.fork (leaf 0x14224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xffdf825e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023c4748b1)) (.fork (leaf 0xf21dc33857) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd216424809) (leaf 0x128820)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13683c)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da394718c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd95ab248)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x133836)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1922a444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf25dd256)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xba56d236)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219422825) (leaf 0x125643274)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61ac3182b) (leaf 0x140850))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd1d9c336)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf616c1d81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x105603262)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043f841) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeadce252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb255d2b8)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1388c0)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61ec3b873) (leaf 0x144e82286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdf5b724c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x110e1a268)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5702e)) (.fork (leaf 0x15a2744680d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12e8ac)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc357f23c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x12ce52278)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21a432829) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xce595242)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1a626c49883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x102dfe260)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe75c738c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1a233c668cb)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13783e)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdc5b1360)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b62744d893) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10de14426)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12d82a)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbf57723a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x128e4a276)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023846c8a1)) (.fork (leaf 0xda1ac3282d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd5da4246)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xee19c1b827)) (.fork (leaf 0x16e27c4b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x10960b264)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14624c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee5d53a8)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xb6565234)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xce19431823) (leaf 0x12163b272)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da394668ad)) (.fork (leaf 0xf21d432835) (leaf 0x144858))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe2dbe24e)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15787e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x113e2026a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2102202402803004)) (.fork (leaf 0x19e2bc4780f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x10c151) (leaf 0xfcdf23e2)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc6d8623e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x130e5a27a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 28 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e044cf877e896b23ac36d84b4896721fc44384b311f11316410882911ee0c041c444c38e5222c442e44c1930a130211ec23d11ed130647985c904961d0c38e8766897f1f2c339855f0a4112f61ff895b080112ee33786ca89731f2412542d591ea0b544ac82d085ab0b5447a4107820e175447c44b78e861c6c3b344b591d620642b2858a89670ee4219429985320a4c12444b191ea09a425087330f0d12be47c83d307b6028c2048250895b04541fc44ab86ae0d4c12844a18f221e2c13444978b1e23aa243c82b10662422241c7fd090508f611e87d909072004134447b8b2623aa239c94d0cf511ae47881f9127e07d2234c78511e908f647b87d5047a1f62233c30b0612092222cc2db05c2094222bcd871b2d0cb61968bc6889f0cb45e2444b865a2f0a21dc32d1781109e1968bbe817b02f456e43f3817a2b6a1f8c0bd15b10fb605e8ad687d702f456a428d851a2b3a1f1c28d15990f861468aca87bf0a3456443bf851a2b1a147c28f15610eee1478aae876b0a3c55643b3851e2aaa1d8c28f15510ebe19f8a4e875b0cfc52643a7867e292a1cec33f14910e660bf8a2c86630cc450e43838662286a19cc339141d0d0619c8a0c859f27fc1a082cf13e10dfe1a089ec80af239c02b426384c61cbc47c4377916e14c433d4371811a0dbe1d280ce86d718f44bd863a86c30c44124435b91ea117413c82cc867718fc2e68614865b2eec0008bbc862b1a8c35286a70d5209a43d487ab121100b6067802d01a90c1647982bf00860b1a148ca25144e01ee299807b11ed0a3e552827d154d0a365618ac50233177408c88f085172acc49b8ab4817b2b441408ad2816f02dc53d400b80162a2c53d818100160c3c19f8a8b017a28fc5278a6100162a345348a748303294c4968a54817b29ec51a8929146d002e1ad80bd067e29441878a43067628cc1988a2303020a341478291060a0a2c0058d951b2626ca005c00b13810a2e14589ce860b0c544ec4291860a279a147c29113ed0a361468a0683030cb450a40bd867e0c3c0bf8331067229945338a5314aa293c51f8a41146a28bc50e8a0f017a0b3c14789ef13e227ac4ef818113b902f64ff80bd13f10d6e5348a7886830d044ed826b13b90d0614789de867f291413f8a46861f05fc19d8a3082ff0cfc1a0830f059e0a3c5008a0313f627bc4f889eb13be05fc4ee43418672284219fc331143d0cee19d8339065a284a19dc33114410ce6504800314150cc650b826d14310cb6146830f14090a36148828d13e90a46182829113c90c1618a830513ad0c5618a832d1b2636444d8432d801626fa18ac28b13990c3e14682cf13e50a36148828d13c50a46182829113a90c16182830f1b22363c4d7430f801626f2182c28b13950b3e146828f13c10a36148828d13a50a4614882cf1b1e36344d642cf801626ea148c28b13910a3e14689d1051e0a446c58d8913510a4600589b6851f0a2c4e2428d851a0a3c6c68d8b13550a3e00589b8851b271c145c8e71385002e47189b4801300244ba800a851300244b9800a850f00244b8800a850b00244b7800a850700244b4800a800f00244a8800a800b001448c80068503001448b800684ff001448a800680070014489800680030004488800284fb0004487800284db0004486800284d70004485800284d323a4472890484a3239c47189028497239447489008493238c47388fe848f23540054243907e002a120c73f000d08f639c800684771cdc003421d8e2a000a10dc7130005082e388800283db1c3c00141eb8e1a000a0f4c7090015079e2f5800683a7179400341d18bc6001a0e7c5c1000507362de80028397154c00341c78aa2001a0e1c54f000d06fe2a68006837b152c003419d8a3e000a0cdc517000d066628a8006832f144c00341958a22001a0c9c50f000d0646285800683131424003418389b6000a0c0c4d3000505fe268800282fb001c267800482f7001c266800482f3001c265800482e3001c263800482c3001c262800482bb000c261800082b7000c2608000828f000c25f80008273000c25e80008267000c25d80008263000c25c8000825b002425b800a8257002425a800a82530024258800a824f0024257800a824b12b4004412389560022090c4a10011047e2358008823b11a4004411b88ce002208bc3b5001103e61d9800881e70a3c00240f185160012077c289000903b6142800481d70a0c00240e385020012070c27f0009033613e80048193092400040c784820022060c12d000902ee0958004817304a400240a3824e0012050c1250009027e0918004813b0484002409b823e001204cc11d0009025e08d8004812b03cc000409381de0002048c0ed000101fe075800080e3028c002406f81420012036c09f000901ae04e800480d3026c002406781320012032c0970009018e04a800480c3024c002405f80e2000202ec06f0009014e0368004808b01ac002404380d20012020c067000900de0328004806b018c002402f80c20012016c05f000900ae02e8004805300bc0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x227c47e43b5913623f21d3c26d0a410ce62078415120d06061da88eb03022a645348a8f15222a6c2d38a7b14fe29bc19c8a530ace29520c0c70f074e29ec5348a6f03020ce22becc7f0afa320239bc6c5131a1b222b4c6db0ad1059e0b388ec85630aa415882488e5f126408a817e8e5b02bc05482488e3f08dc02580ce8e332c543238b168987130c47c43c38786092238ac05304a11c4e47d896108651a6e34d89fc874f0e9c541447988f23572388c4791ab51c3e1d38a8485230a4451446838d0628e2386c13b02820d82384c8f3007601741604707853e23ea382c8f1011a08dc0f746ff8ed223ca37dc1db1272077a36fc7290fb90b8e61782e318611b36136830b0cf91aae5b286ab16cd1b0663f880319011ae63b684f111d51ade47982bf01da0b0235ac64f035609a4359c00504a11a965d086f9173d1a7e5b98b7516ca2d9c5ac894f16a11a5661787931861181e34a88f085870b0c47944df919e09d420143ad8dea1b0a1ccc5710d850dce47b84ab11ee0c041c78336867f044c47886ee861f23d414a83a30c150bce47c825f09120f4a169c8f904b610241eb428f91e207f40fb428d86e6200c47b428b85a623d20bfc4650c0d041e13584de820b041408388ec817b0d541a88906816f30bc1798c3080170a2c34f80bd051a0cc4560828f075a0e64005817f061e0cfc5508a8f1546294c53480b714aa2a44513857511d502de5168a41016e294c54780b3146902de5278a3d149a298c53a80b7150d0e661cc8a5d14d229ca1d6ca69075a29d4544800b15451a7e0a18aea85172bfc57e869f15da0a2c577469f86622af41f183f30777050c574433187761a7c1d38a8906620eb453b469f953e0e9c5418a7b153a2a444988a8e874f0cc45348a7286730b3c52c4331859e0e6452f42cf874e1a7c352833106721a6c16746a5852228aa34fc68314751a6e4fc805513f51a665d68007175d1a5e5f3800517d1122e5fa848b17ea0a8c5fb448b91e6122c5fa82af17ed122e47a874917ed11f665d83a919711146228847d11f234c44408d2e88a323cc228847d11f234bc4418d3088a323b469784511a6111f669784411a6111e623c8d5908fa355a23cc8f90916356423c8d568917122c47e468f9aee0a246bc43af9afe00246c043ad8732298c1d78683061e28fa1ccc3ad0d1e0a441cc468f8d0628f2148c29111d5050e56f814315be17e4570414391da2b840a188fa8d172f6c13d8bd883df07bc478468991f20ee4257421396ca084c5b34683946a023c51b4681951e2a442d885ad04d119fe6148c3d187e30bc6188c2312c6306233ec07700e519ee270858a8cf323cc3a6881909c61d9a335c26904fe094232dc8f3103223cc276874b0ecd196627386168caf000414d8255049919563de85270a410be617c879311e5104e68784131a21194e47b864513461f6a325c8f910c2266c43146458fa623da320c2fb05ea0942316c8f1093218b4317c8f10b7a0214128462d91e204342df461383560592308c8fd1132268c4504361861a0d820fcc1f911e111e623c860d88fa23e2305c8f508b20944304c04705a9038e1a180e30691181e13c83f88c0b1844476460391ea0e94300c04d059911f645a847d11f917be2d182688bdb06c40d9824888871b7c11488ec886f10dc22189068bd70e542c8c59111d517a6476813711da03f40c3816c8bcf044c0f745e5836601ca2f1c8f9087e0f041e945e18812102c12845df8f4e1eb413445dd91ee1ca440a87b7116217422eac8f70fb2266c3ed40c1813603041ff45d18faa23da2e0c85d11f116fe0ff81f68b7b07bc0fa809b0b77080412842439012202c13441e983d2090c48445b98c962422220c44111f516de07f84c88b6723e420580ff07ad02ae04480ab01a916761388409080624f41fe44ff905a20dc484405580aa13fc47a459b84e20d8c1a245998b6616d448445978a4e162a25cc7cb097115a62fa86750d89009e01388fd094e23ea019c74b0495009e47d88eb006623b401384a90a2b1b6c2b44027804e009401b83a111d600cc47680d701a62494478851509aa23ea245cd571ab2122c45c88f68a9b11742a644bb8db612ea2cac6f10cde1b222c9c45d0865163e36d86c48afb201c40282688ad317c42ac86f50d8d155e244832e8aab12843b442d185a223d22a9cb1b166115465b2820516cd153e41c88108a9b09e416c454b8be21b3229ec7dd11ed14ce47981eb04361d9a26bc8c709ad072e29184be838723ac0e581c30b1114a62fa851f8b92170a28ecd43050a351228dcc7f06b2320228bc2690e461f7228ac6fd0dfe034a289c8c71196133a288c92501a5143e6298c668a1b331c1418cc88a0b358c282450b8e5223e2284c5650d91141e47a846305a10a1e1438d6c8a0b0a1c6b5426584ca1cb447c41d391da18440e9860e8a07155c29045018c8219144844435850a10d2206cd0f081a344221ac435080a114c236448b9aae122c6ac44f98f1225ec3c344dd91e61d9c4cf8764850f359c1438d6889b719dc33a824a89a71f1c26944d991e61e3c43c876889af232c48444c5903213120cec19d0495135625486db097717c425d44d38f8a092a268c8f10d3e265434b44cf8f1a1e3c48444b7896e23ca266c8ed0c1e262430644cb918a232448444c987ae255c1ec44c791ea) (ReplayFast.packedGroup 6 0x223613b8782910f095c3c14187830e062c255410f821e1da2441c18703160942436c22904461652433c2b3056a0922432c843108a092a395c8430e6a1c5a131c2630e5623ca431cc8d191e146c639886198aa317a42fc5f10daa1b2a2b9c5fd0ae61b0a247c407091e100a42ec43d052e10ca3e5c49902260fe23dacceb1a091eb66758cfe8877336c657843a8f57321464c47a9891631d23d3cc5b18e91e5e62d8c6e8e1730d462547038706307a380cc09183d1a666048c248d171a6434546e596d62dfa35acb6b17091a961df8b548d372cfc5aa4697967e2d6a14cc29916611a3e5798b0c806300c4583468395e62c1a335c5490f96326a2a4c5350f6a321a29ac48b0f5a31c2245c48b0f563172245c4270f523132213c3df0d4a30da1efc3830d2e30821c1c48b07060f7c2138bd08917122c60543838a520e0c3d38b968a5314743cb8b808a3b0fac3858b6c87d70efc3808b56877f0efc34d8b40877f0a643478b328533050c1f58b1c828700c41df8b0880630ec40a18af4801f003c006826b009a0a6401844b3896623ea17dc2fb0f321e8417a866a88f319240d186b4875717f437a856d0d85072e136853503950d0613e88450cea14a2144c6e50512207c44288c111b508fe381854880b708fc02d405987560162167c2cf14fe0d043418a9687630b3c1d8851d1501114622884788fa311443e847cd8f9a1f4242dcd0d1a3d212e6858d1e908f343468e48419a16347241fcce319f120f66718cf6906f3294227481d98fa324a403cc7b1925201663e8c90900731ec64847fb98a631a23f8cc2b18811f8e6168c408fc330b462147dd87e23052196cb8b06591f6e5c6832c8fb32d8c5bb47d796c22dda3eacb6316f10fce59c8b4a8017002c59443e380162c9a167c3e3059e296a1f1ca5714e10ebe6b783ae877735bc6b9418183022c421bfc181161d002e0c0800b16250cc61bf8af683031f541dd83f307c606041988abe8fab0dfc57d47d386fe2be21d7cd71075d0a1e6b2828688f3355423c47d19aa611e2388cd510e211f3e6a7871088a334b422847cd9a56114233ecd290cf919a6693867c8a1b348c334444f996e113a225ccb5089511f6659850d08fa3302286c50d199d1f2e64187b598da1eb662c87ab98921ea661986a5983a1a5e2458c0687e32f5c1f843ed97aa0fb21f0cbd307c11a2e5e783de8917109c2458697179a1a2c5ee46978d2e2faa245c48b17f10cb65ce832c87672e6c1d9439d97320e7234ccb950705109e3d384270d322e4c3528ba28d331a645d847a796fa1e5e5b4870b96a61c0659e869b965e1a3e58c83eb960a0efe0a18af087632a541a041438d06050c1f583bf156e2a4c1d8414382862b8a341ca7d0a3b295c536429193d60a4222bc9e905210ebe22b83af0d1e35f21d7c3af1b09115e22b851d0d1e35ea28ec3af1b05114628e8d4108a234da28ec51d1a9519f633e8d3f08a234d233ec51d1a9119a63348d3d08a234ca334c51d1a8d113e227847d1989113e2868cd28897112c23e8cc288971434668443b887611f465f443b8a1a33321f8c3f108761a2c5f2443b8d2e2fca1f8c48b18010fb61f683f10d162f8a1f8c69717e10fb62458bfe87c30f841f6868b17c10fb634b8bee87c3122c5fe43df87be0f843458bde87c31a5c5f643df89162fea196c32d07be1a945d543df8d322ee21d9c44f07661a945d443b38d322eda1cec44b073a1a945d3439d8d322ed21c1c43b07061a945d243838d322eca1bfc37f07e2060455d83e086ff050c573434186820fb41ef83b315710d060a18ae485230e74341829107060d041bf869a89df13bc47546599a72118469d4655908a172c33485c28b731ffc3fd85b9090516f62de88f08bcb09b404385e481eb09f40a2810f01e90e6637a83988b7f23b432186588b6f09b432a451f84fa147a2cbc26d0bc9140e47c840b0b6d12fe47881090b7d09360008255077a0932256c8eb0aba165a236c26d0a05115646688cf095a23c2207c26d097d0cee19d88ec850b1154142840f05ce11b2183c34912b60d2a053c0a704da022418381bb0cf916361a68927068d05ae475858d12fa11ea0b4c8ed02d224cc0b540098e020024445883d11c1144628880d68993132447c44f989f223d2052c27f01491a7634e88f0800f001c38546178c2e23b2197c32f11ed1c5e00087168f2b0a14448478990be23e23bfc77f11e9162e2c588ea8b13162447547878b1a23aa3c2c7d711ed1e0e000824c8a8f023c47485468f031f6447b451980061462141c28310811dbe3b788f28edb1db447947758f1223d23b5c78311e90f4e1e988f88ed309f407a4333866623da19bc33711ed0ede14183b6866b0cd447b407384da01ca15fc2bf11e51d9e1358030857b0af447943db87b623e21e8c3d111f10f5e1eb88f887ab0f5447c43d987b223e2097c281025d05be0b788ec8ecb05a4476416582ca23b23adc16b11d905b60b688ec886710cc47d45c384fa170a0f9c1f311e107d60fa88f083e307c44784245800e09120fbc1f711e10b1e16388f2858b0b1447942c1858223ca30ac61511d91d5e3b288f28c1f183c476475590ca23e23a9c76711e51d0614488da8e7f1dac47942d785ae23d2166c2cd11e91cf644e88fc8e77228447e473980122382387c89911f9148645188fc882b))) (q (ReplayFast.packedGroup 6 0x1c84125426184c2098c479458f914a163a098c13902621e223aac75511f1277e046834893bb1b6c07b88ec93b71b5c298858a930b21cc00182508f131b5445286c48eab1e244c2875493b3000c1b1825093af210c4eb492591e207dc49281f293af1d2c44e49d58bf210ca4e9c2ef120d274637c86ef13a223c208dc0f90236241a4e8c08d03dd12d647584ed096927363778572888723b422189cc939f1bbc42f49cd81ee26f24e5c08d01a103fe07f840b07b90cce03c8332833b034c03080ce8307060c10d819c8ad7306447a8c3918761a546028700835715ac46b41a3962a2c5c0d181ab04a127261d289c7811a0d0a2f7c5a10bdd25c6479825f087a0afa04fc167013e1d92447c30304ee223a079c0f304a1257e47c843d05e5019e036806703a90b164768103007204f40b342bd91e60af44af82c492b30a04134490191ee22dc4ac488191ee22043c248378aca1cda286c971106d10ee48089710875115e22b850c88fb25c423e47d38cb21f4a345c8e50d150e0e32c88e505220e0c61243e191ca0f8228ec659052214745c243ed91ca0fb23eec8e50fb90dfe32c837e8663196419841818cb20602245c29111ca19642458c6e87bf1964472829107bd1c0e148865911ca1c0a352c65905221a921f5c65905220faa29ac29111ca196429a4427852219644728427189500c61488659006114a632c82910a51271614886590a3a2dfa14cc65905220a620a1c6590522050a1d8c65905220ec2167c65905220b3a1dfc65905220efc5ad43f380160fca3d4c65911ca0a443d447cd88ae1f32228c45708a11f4622b87d08cfb115c33e466988ae19a241fc901107d20f6480883c889725c4225444f92e2329c22749c39202337a4e0c90119c1209e2ae856104950996413874084c7098c13288f68ed3044c3b449bf84920d8413b8342937b059c020816c937704540fb414f91ee092c4db871b0ba105360a6814f049126ce2a88b728b7f23b42df84e70c8626ca4dcc3a501aa034c044804d0491265e3c289970f0126de3dd87bd049526d647686171367261430242fb985e0bec61849b196ca08445b3436586ba0d94483429b85360a8412449af91fa19bc466870e935b236424c89ab8cde23c22d3ca910b4e2a3a498c8f718ae146c49849a991e2126408a81f08ba704142e981de934719bc2ca86f113161b0a4cfcd1b19f6340a4cec6e30c1d266e68788731a21264614886590286154c38c42df85ba0b7c48349898ea2261e41888109307116413782d680f7098c195807b0ba125fe47d8447026e10ca2b6c6c70d9615b426d497d983623d461e8c3f12f70b8c6118975980630324b9cc3918760b8c601870092070a1c3e7850511410ff63a1874704950f8e1cf83010685002e32c83e312e62c0448183fd001525ce1bf800a9207063c576490191f633541e58cd68cb32acc0828ab488af196447d429192020a442778456920323b4480829111d613c422b490191e6115c01e829091cb240447b88e5120623ca4b8ccab19520e5c47548a19aea0eba1fec331030104961fc83fd024a238a2b7c56f09ee228216ac4a10bbe0b524b7c71915dd25a613c896788ba0fe2439c87310e209a24aec27106a616324adc279073e0d324acc8f704c614c42e8488192fa14f229fc8f30eda1dbc278844102cd11b629f846c88832204220495791da21fc2e984cc8883110447c482984ae209211dc6ff04761d4a412c2750f050e5e4128829072e23ca412c82511ed066601c8766832b06640ca858883a3074431b44bd8bc212f205dc0bb04a1254631f85d906d5253647984a104d21c943b7494582320daa47fc8ff0edd17361748250867723b431f85cd067625e430b49418c7e09a249ec40d1a3124ee085840b097924de5b286af16cd24c662f892d98e63222167ca69059d24a661c8927981a308a490cd0f10e634420c7cb15031e2c5a48ecc7f06d2320248cc8e307b516e624c82790686259c1a742838b720a0c484491787fa25642004915811a033a489cb150c9e2c5a488cb3b1685243e5b286b116cd090e63f82431901243608183d8921714f40e385d0855b1c6c38b41bb855a0a9c12441b9837206ec124476b91ea1dac4ce8468920b2c543248b1692072f241328bca92032f241318bca91c7101c47148e98d4623a247fc9790ed91fe62e1824a8e6709a424187330ff123be11a80ce91d31aa448448e798ee3232472cbc904c22f2a3bac8f5094209a43998774851b0a3412848e3880a241a297c6ff132e1cfa292c525074d145e47b823d090614bc28b48e191ee1ca446185d091bf23cc276887f0ea5235e2a083a68c1b1b6c46b448d891a1832382c8f10932045438248dd816208cc067479f833206543c3479d8f3e1e74484426184c6098447b48db83e624ec0fa48d98922126c38744d187f20d0c08c808f09a1235e2f886ce91ab17fc09f86c2919f1b0c4c586c88a7314e42d0859e9183138c08348b98886088c36448b591e207fc08483c2915f17f42fd824a915304ec12448a58bee17d412548a189ca041a44fc8f1040202140f9489d8e3a1c5a44dc3cb07720f1447c88b307690dce03d88ea814723dc47c825f07a60f6c0518372913323b40c58891807605a21e1c8f103ee24ac0fc43c187820f0a1e8c8f90206113412f82f312d60f42447c2530f05) (q (ReplayFast.packedGroup 6 0x295251fcb4516b218f2486c08d147d234e3748c268c8b23dc41085310c89234647c843f12191996124808b0685198e33186650495169e08081d887630ec416785a714f515be47b88150a79151e36d86c684c71d342b7424791ee220413185d4847f06f434282470a8e234411f88d294eb00d401582c294e723e412d82d312720f6a1c9c38d072502661b188090131103e047808d081e23c2257c8f904a2097425749c78932271a460c5631181272613c8499139129c61ab8083060d29be36b873694db199c39b4a6b8bda179a320cc2f0c8230c2533c08d12c929961ce8b6f1705298e61789d718612986022802f01a125961a189650689297e01c824894bb24c44fd4a5b895625741a4808304a1294647b853114a129661ac87de88fb26ec23e865911ca0a442a48c9e873b26ec1ce43f193760fc2345c9bb0d150ece4dd83b28fb726ec3ed432d93760cb21efc9bb07bd1c0e4dd8702884f26ec2134a5787420c040468307005a12aa528c8f7116e1742527c381070a0d0a48dc55b123525662ad8819102102664ac8250812f026404b816c809702bc0258766949b176c32a4a4b8bf60e62524c8fb0772291e21f843280cb0d340328342948b124424d873a948713b4476473d91d62084276858a8b7723f445b87b10e7914be1fe852e83af30a42dd41b98206088c0dc807703ad290647c810108160f62450cc5f18f2207428688410f9a0a1c45085050f9e19a468c8d0713c62824646886314571b04635491196e61a7c3558910940723f433788cb0829261620c841b04a10f2e1e588fa89ef13dc519497989ea280a3d0cc2f0f4230c231ec55116dd15ee20d89848af315ec2bc89b48893112422088f28b9b30bc61880b70b9918ee31e863b00aa118416646158c2e25e430a423d847a23da4c2c4191309026e478823303ea026c0f749e192ce117404ec09d080508f64f0823c8ffb19bc515472791ee1ff43934a3f846607ba28fc8450a3d27de04089f68f1304543c44a3d840607f4483491f91e207fc0868924851723d416b891f051528ee36886ed0d9528e661785df1861119647a846500a20b3251bc8eb0b5e13a42c449bb972208a45c74181937606044a48b0a830306045914949962a2c5c4a48b00946b311c1898c44946715844604a31832e09a2063c1d7018e0762517c1b107921da2516c02f005605ba515c6ef0bfe1b0a514c8f500a20e8c1664a278a4e0e9a512c3a1005925ae0bf846504f225ac1fd4a2391e60e3c12f830494171e044cb839511e51b3e2ac86ce9387322464586c118d61e5a4e0c8ed0c7e173c30a47278e4e22021c9c393120d2656479871d11bd248e0ee892303bd253e3db894e866f2d941078b66866b23dc19a8923066d253e458883e8fb312a447d47d58fb21f545b28b6716ba2d444a78b4e8f0f20543db8810837f1e1c0df858a8023004400b836104e60e7c1a1483f91fa0ed44ca8520907b159c362404191f20f5c0b6816700821782227c44f107d0f86227883c873b0e741f0437f86fe2c8a4ddc181164920fe4e0883e911f270467a466b88fa321464f43f18876239414886590cd50fb61f688e507e2305a414c3ed18251ba61f68c1088fb11f44e1444b9946112a114c22911da1ba447545f3854e0c24414407f82e601fa24ec8cd11e212744dd456f8be615ba443c39f052a0e22395c7c50e55217642e88fa8f870ef413b88868d731ae447942a98552282a14ec29d078e223a0d5c7c30355275e3cc86410f4225623e4c7c913ad279e6878d110826279a4cbc99711ed14be29788f28caf0ef418682770cad1a3e3e9868e94430c041cf82790695287e04080d4943b0c044ad4a01940223c250dc8b7082928664668414942f0f1c1e48248942b199c1da4a1389d21db2508c1d5020623b2507c565141b1bbc337860c94170f1c4124a099942112a503c4ed09de0afa502c23b04d1170e2e585c285bf0b7c1634a038c8618e2500c23308d527fe02680d68acf159c475450d8a1a20f2178cc0518190bb617682f1120d063e0a182990aa6063c58049fd991227ee4e18c9d08f9264e01080190d8e1b1437c89930b7a020447848db8042006447884010102236a435c86b1a2127e646d88f093ef008400c88f1046616f24a0c643128127d654880df151d267e6728cef1a12216c3e68287114214143e7899f0cd122f645e874085ef1b1c4c986c485e330bc1788c3085db30c461782ed05ee258e47a869511e50be6617896318610bc617c82f111e91eae3d5843a93e717c437786ca93e323ec22389f080671d3401949f1886617fa4cec6eb0da61b2248dc839102e20423a4c8ed02de246c0b6465f8d86260436545258b5a23aa157c65f0a861492151c2af054623d43a488f281e303c4128406983ae01a40ee497d91e22d3c35587bf96b22dba33fc8ed09da267221ac435017916ee33f897c880307fc2dd40eb87f203ac20045c191f2173c2e046898f7e1f0c125415191f2122412e868880ff01fc01481508d3f2dd434f89ef969e2d624f6c3c711190b2612982c893d713ec2f9810789c2041a4f4c937121e09a24f3c417120d2796475881909da1e1a2f3c8f10932179a4a9c8f30586254c16041a9834a06a44834709811201ca35bc6b70e1209424f1c9c119e51b6636c887b0e81278629682688f13117c1fc42638a4e) (ReplayFast.packedGroup 6 0x1ca133c2670f050a8604380ce826b0a8409a407d80ee179203ac0a900fa01d2411c8231179107e4e2868a826b04d4481441d883e10741284b0f8df2197a586cb6f0d692a9e5538a3e8a3b04644e1439d8a3a0e724edc9db11d52c262a986968dcb1a6c54a85528d4b1a942a886e4925b24b42254b07873e16e2552cc3b15491b2e37c86ca960b1bbc32f4aa795fa2dba1a6c59b154d03c6078834c96070c041c78388958709e4561471195220394547450588a2115c1438711077614141d7493591f20f6c49a83d4815b02b4007421984321b0a563c7230f161db231bca8f01ce2b1a0c8c197032218da57fc2810b992bf63558b5095e32bc43454afb8d021c0a4efc3a113bd18f631e88f08f33223c68342f58f320bd43458a9515e32b74372454994d22bbc5788553000a15224d9cc0511e623d460d82e3156d1e8648282fa8ad730bc61887a11365064e0c9858a85f32a9417c856a95f3308c5734367858a15445b7434387420d0a1afcc7f19020d7c1b3890695ef0c0405e8306851f067c48340f387ce0f9420580f2845723c4115828e95eb2e1c1d9489191da2b844488aaa95e7212468843699a1e2614688409986d20262078c06500ba03c24f4cb1f1541223648989e885370a6c4464af194d223ac57788ed0aa6063c48286808ccb0d843324aeb848627f2574c08306d20d123b4c0f70ed111e623c8b1695cf30e45524371846e0dc2499cb6f12652b96341855295c7317c6394ae198fe3204555836706be06a21a1c089068524ce6118b83073a3032336c66d08d91c264a581f083b71cb438441d983b224cc0ed4adf8aa62d1256ec5530d352b6e1628b6f0aa626c40d14ad998fe320448e809895af1c4428240999016026256ac9bd04a10ba661782e9186125ce4b98aa4955322c45544ad38dae29b2568c20f000a27a254acb15162e068c13f8648858b2d1454a422391da088c1624acf8072059a54acb4f12fa2d6454a4acd97060e7203ac07500e503ce1a6806501e50b86479803b05c20b0a04dc08d01352b2e63b881d10c61434504884113c6341c68c8ac98cd21f42563c0e9120d1c7e046871e831723b40c5804302d12b16242890684e709cc3c142df91e60a5416f4ac380ca1162494c929154914a6294868a958302a404480ce957f13a437f4abd91e202344788a3d045a07c24a8c6ef12a1242e39488b112152aee68788731a21270e37c86ef13a223c44a5808d03e123966308c731386239464447038e06109c3858ab985c6300a55bc7010e152ad62f588f8942b23f445b8a1493e719bc4f94291852214d463586c10f552ace04180dd06ba0292486c90d11e12ac6617879d18612ab627385a302d524e649c88f88cc7198c53749d98cda2ab2321c8ed0c86139c3024497960227620c9c193092d2abe07185bc9253306c47a88f3180a0b8c4944aad8a86289a4ecc03113b119f633e87d091c314c447041df86e6077a01ec79d099e0b1c161803d11e52aae48e825106c731fc1b18c8093b3154c4b7818e92e7306c47a8c0f184625ca121cc7f190224744ec824288db149c2364aa98e521742553c36904a12a1639085d08c931924327826894ef03dc5174a538e422202249c49f09261482107cb65041e2d9a48ac3a112292286086812e8bd7040c45041d183ce074201fc821029d00f601e85ea804f009c01f4a358e061c2a4ddc1910b1126ce3cc826891cb146c62a47cf8f9e1412450c48d11620f4a32cc22904461b1202bc05500ad15264d98a7688fb2a14450418f9366294c0c7443b946a26cc529847c87e328d452989b307e10a4651a8a53136626ec21d88e5052219642a48c98933f2a144cf49919366294c4c8470b946a1c2a1c1c9b314a626ec1c1451d94a626cc28e47fb946a1fea287ca350a1d122e51a8a53136626ec24543df94a626cc1ef470394a626cc38146a594a626cc35243eb94a626cc1f54535946a26cc52989bb0a6900c652980308a53294c4d98528938b294c4d989c48533294c4d982988287294c0a142cf94a60b3a2a9c9b30aa50efe4d98a53077d0fce4d983f2801726cc0058b3916991ea651a89b314a626ec3d44287950a0a1a282ca850a092a9651a8c4e954726cc59b4aa193662cd254fca3518a111de24684770769238641088e0855f209c157403f807e1d9a16fc39305bd2a76124872d001f00e40074a9b807202bc0074a998ace02c436449038072012a06dc22d01b6287a213c9b3146a294c1ef870b150e109a3e8ca850fa2240a54bc551169d077647680fd0e9202e40ee4873930a09fc4394a9596e22cec34d4a9380560b623c4c4990f112a3610689068d6b1ad41ce4a8b91fa22cc50a4a8980de014c078456f8e5215ba248c491093226ac47e4a8798320be460d4a859abe126c6b0469f96be1a7a23dc4a10bbe23d422e82ab04f20e7c16b4211892e25dc23d420f8422083c1284a8391ee1c8c32249b3965606dc596467191e22d445ae89b2836f19c40db88f09503129c47e493987b624e41eb4a7f808a09422b6c6f50ad929f64f18d068ea31d3c3a8824a915305044544a798dca1a2a4f5c4ef007a23b22b1c5630ea227aa495c34b12560d3253bca530e3223b40d189f5031d08265b2820916cd29564b083888a8f15942a3471784961a2438b40f581f603d21d8ca53076223aa529ca530ace)))) (q (q (ReplayFast.packedGroup 6 0x34c0ce8a7f03091a4647e88b1076a1f6442288430bd7209c36240ef91fa22c447586db08c6148420a897f0fb22114421882709b61b1c27089b50c45033607780cc84631be411885ea8cdb207c33640cd819a0fea342c8fd0cce286a2e0c1371491090647984ed104223e4458887f0eaa17043ab82410bdd19b645687408ca3106c07c46458d96033a2f5c6db0ab21b1a2d9c40d1a290126128845900920b62216c137148d0f361e6840282930524216459191fe23ca2a4c5c90c1d138e4358d0e88c323cc01988de85431efc56640ed819a03b416c410b8216102c48b414582920514124872d054110b60a28248885701441d18a290f260b62214c221107910762b286c487af2dbc1d940e595222a3c07283d685370a6c12443d793ea107431b43958dd22b6a1bcc23515810d9e475856113b509ce1d88272864b118447d403d807a117c47d43219342191217fcc3d0ff50bf653c86ab15590a9e34a8c0484e71a3c4f4423d8eea23d20ebc2a704e5064647a8c190d2a2ada01ec03d094e23ea09ec90f024726c423c40f98b9a09fc51c403d91fa00f43de87bb115e23c433786ef11f612a432f88ea81e323cc41084e309b9035e4048a8280b7016c11e406591ea306c1718af8807b00f447888fb163625b4476842111fa233433780410829016e3918880808322c455a403d95de0cc45808b0b11e223b463588fb163623f46a6842b085210b42108d210dde19bc4758a6907621a0c4e2804115de0cc45808b0b14d20ec434189c511e22d3c0c08b4916ba244400587d511d623ec58d88fd0cde1bbc6908421085a10ac0918d4d08c231ac47688b1140633ec22e845311ea306425484a316f6197c41f841515ea17f42fd8843118e126c1f688651666209c336826d0b6e149c59d87371172267453d87db011e1a4434286e1074215245b3813d159a20a46078c271846075c3f087fb007a0e8447585b7011e149c47a837d070a0e1c40b830701c62cc447982c7057e0c144f5879d01f200e42c882fd03220bfc04c805b0baa0c8457b80e701ad00f664a8b3711e6301417a8701154231dc40388631412113c01e884910aa3444565403d86b20e5440d8585057e135c01e8039186226fc38580f70d4a05b44fd8651111e267c42688510f29010647c8ce70bd6040c50183d707a633ec254865f107e10542fd88c7093611742d9840d07ce23d460c832518aa03c41c08385106e0194114804081e332541b3882703da0e844408ae90bc203c447886ef11d623b447c810307a60f5c1f3832518aa2bbc1988b01161629a41d88683138a2d3c0c08b4916ba24445bd8af50ab229ec2a4813d159a20a400587d507da309c3f0850f081a33ec673866f18d61a5459a8c3d0fb62aa2078c8f3060a00ec1bc82c301e21d6a1b3c8f1169e2bbc198818116922d74488800b0faa2dec57a83ed11da1cdc537899d04521b8459d89bd16862aac5ac8367159a20a461387e10a1e200c28688410f9a0a1c3e786691a32341c4f18a09191a31dc51f8ab118792b2e6728aca86b317443ef830106b12cde29388b10e5220842e8830116612cd647c85eb0cbe208429881030aba15842fd893907a6053c1f383249667209c5374b318e5222c42db8527011e253c1ac87de864b0c04192858c8fb729ec3ed4b2f887e040c24483dc965b219441f43af904229421acc359060d0a1e14383ae8eeb12843ba432986520f4a336c66d115d18de31b8a9095fb1ad457e839c8ae313ec519454f8ae2153a595cc8908952ca6352844a964f20a46134b259916112a57fcaff14711dd627a84688ed723d4250877509ea1daa3fcc8af0ff11f6e5a788f116762c045778a6907621a0c47587da8b332a442cc8a8e964711242238678900314b440087de94ef04ec53b47db8a921a6c3ed45df8bbe1d5a53acc1b11ea303c5648c2318060b8c573432194ea015a18bc31706420d22590c6670dae20da17acc0511e62b9c5528c2f18620bd43804b1f8a4e17424bec97d1599276e475882109c6276a3edca79126e26c43ed8a91151e1a040728005041d045e08b8906963b0b3c3414adb984e223661e8a3e86cf0d9c56d8b6f0aa6001444645b58b6a2a3a554caa915952c6e25388fa8f5b33c46818d1b0cd2114414383af15ae115c68a8d17081a33943d64b1998062b22565caa115952c4e59d8b430d2e0d9a588cc791919069e58a81a7162d2b2634c8ae7154a1a5460d87008a0b34542824aad96760fac53c8a97083d2aa66078af8954f12344404aa380422a7e04085bc93b315744ec4a8d96ca2d9c1098a8c8fb72bbc4768a79083e243c23cc479162915ee687857b1a21192658a8649162d06e6447899f1a0e103468c885b1591003600a800d03710fb63ed83ec865b0cb41f647dd8fb61f721ddc32d0fb90a1e14383ba8ff72a7c3fd4aa1953e319251fca9f18c50dfe1bf8aa28303060455143b397120eca4e2cb21154118ee1b5863a8ed306c43b4494f955223da485caad11d5239648588f689ef17f427b48e1888e23cc224843f0a1613721abc35709320c041cf808504f20d3a460c94f11f90546010801d02a11f0e47088f68423084447545f38e9a23021dec3bd0be50c0e18187c2858b2a9c16246a591ca24c209eca3f058902b609e80ac8d171a943454903845a289245ec04701ca034a2f2c08706e6) (q (ReplayFast.packedGroup 6 0x2bb438c8ae4813b02741fc46fb91ea117413a82cc884b1094210828a8dbb199c42f45b3858a2b3222bcad70f6a16cc22b44b586e612d235acc8b13f51a96478808d13f10cbe1b9832e8d2306fc4a0468d806e00ac068458f8b1e23aa305c91f0c1519b647a891f04a21164137828a873319941cc42e585ca28f2084c109042519962ff8432888311042194645915e0e622fcc45f12fd178e47c81030bc50c563a28786821f043c3d183148bbf01bc03083488bab2d0c3388b5f1221167600f8019010612ac1a44215845206dc10a86c486b7015427e835a8adf12641a7455386c2271a29bc2490e5a01340ce452f8bc2147e1288401114113be47d84a90f761ef433788eb096d0b161d887d3161627a45a283bf058a08aa275c277078e1e2225fc277138d12de4578b04895b11fc468449f9a32127633487d088ab129c308443791fa1edc1da442d91da17c419d441f89da21fc30c441d8f22284a20cc3eb15f90f565a8841e80970924433804a874f23ac41084ac873b23e41dc85e111a10e3625488fa86e3117c25941919806064217bc1b70df507de29b83a680e723dc03988eb06e6205c2ea41a3834623b438c411391e209242f6811303ed0b6e11486db14210b0e47682290206059a15ec8f3071e25c20ecc1b70cce076215bc43f11f508c659d88f116a2154424541b999f606e2115c3b10fa62c2c4f486830aa62c4c59d83eb073a2a5c35a421d8032006c00e830e840713ac4da404985560122087c8e90f4a0c52080c91f04a103d6475882109da1622069c10108160f5204ac3a506b5021e47e88b1012501260248463010e02544c585f90bea0ee442e88f311d61cf44108527114a1c6c38a409581a601440438049012a23ac36d83b903ae12a417b88f106e203d4396410b80662562069c04907721cbc06940ef8dea1832069c087094e23f447887d91345021e02483b90ace03bc028837101de129c47e88f10cde0e8c028856700920254231842d0fb223ac36d80d313aa1c4c04381d701120522069c55d0db6129c47e866f00a201242318449087a23cc2768821021e184424d810b0b3a0d6c13c84b705b22294069410f91e6208427682030e36043a101c55d0db6229441381cd0c1d043e10e875281d703ac54640ef8ab223aa075c2e50419024e43283b4810f23bc322404f8db61072024c8f9056e129c4758049009e0e8c02888fd1162118c13c82d905b6021c36d8313139223c425489f2810f021c1e583c7107e024a043c8fd11621cbc478866f107e1a4420a8843108a1f644528827119e1a34513404f8746014447e88b108c61ec43a088f1022a08dc02783cb07920f1c1da8493036e236c25f86a508b209bc16c404f91fa22c43d886db012a013c42188450fb2209c2f88737112a03ba027c74111e208dc252811500a21b6c47e8463076a148424981b7093a115407588db045607bc25f820304ea084c04386a508b20af40a4810f030a04142f886470c2d01261cf84a711fa23e4458856f0796147c290883f11e2127c1da8677036e23ac15b846304f20f241e3811507f6227c0278231114a1c843aa841908360122027c89f11e222d40f7845901160b640278248857b13bc27682c3057a0e3421b451f8ade23ac2ac84a711fa0adc18987b10f7a1eec452852f11e2147c11888b5073e118c13c83c9078e12643328ac3009e0b62297c6f10cde14ba2b7c8eb0ab21b6c25388fd0e5e23c43ec85948a93213c429860e8a3f06dc0d7858e89cb02240f744c389b60ed20ebc30d03ad0ba6418875110210ae643e8822856f23e4479872910fe23ac41084ed09ba01441d2835a848310041758a3c842704dc4418184841b2d945b38213041e083417589d283f31b7433640ed914a152205bcae714ea0ba405b820f14f103363d788bb0ffe15ba064c8b70a2d02561558463019a0e9402880ed057203241e584a711fa0ee447c88b1012a024c41f831311820e94064827907920b6439682b7110d025647e88f911620f2c04a88fd0f7a23cc47c84c3136e09e42724095907e0ed40db870481270e94028846311e2023411b837101a205143968093012a07e40c280450801033606683b9057103361cf851f11e20ae41e584a711fa098423188f911621d5447586db0ab2242c120849904f204541fd80cd083621cc00c80488a3f1bc425388fd0cde0ae41e583b911f222c41da87bd0f76229429788ea848323ac479824109da05aa15cc72f0571074e47981d30bbd03d60d880f485730e7c231851f13aa1124130827900a2119416c82b911e623ac367c82109da13722edc8fd11622cb228fc5db11e2147c36745eb8db617aa367c4a70d2223e413c8463127601441d282d901da129c47e866f11d61b6c25480d38cbe1b1437c856701a51a4647e866f11d61b6c34845db894e23f4478866f0de214bc475451f894e23f4478866f08c60e7c28f85db00a203b4367471591e601441cf846304f20d6c21583fd0b211b3e028839f08c624ec13c82d911d61b6c25484290cbe1be4069c19d0e2a034a2edc4a711fa23c433786f111d614be36d86ce8a3f129c47e87bb0f7a19bc47c851f095223ac413858e89cb28a4479887f09ca10ac297451f8a3e176a261c8f910fe172442284c28eb708dc478474191fa19bc50c46cb8ea2246a352c23700a2118c1d1872d028a) (ReplayFast.packedGroup 6 0x12843b6879089bb23cc224843f1486137241cc8f7060209623d7c8fd0f62233414943c587960f14460478398d624c2380c43f026e1c4a327cc5711ee1e9c42843cd879a1e0a0dfc8eb09da06fa17ccb15162e20f455d864e80cb019417c8ae68d0f129c47e44eb89d625b22f1c45f0bc5054e2ff8712806b00d4029851080b301640a9467395ce2a9454387008aaf23dc3d8890088db23f43e38754886f06dc37c86870c5d0c0e339846c80ef23dc03b855683b7164c21b4013802a004c0ed42b385660c0a3c0ca91151e27d42928a628d5f0e8406a42058d5e0814478468591fa1ec434246fd983623d43f087f115721ba21b2c25b04a106b60d6836485cf0b9c172465389fa2682272c49b119a1392303c8f70ca61e0413080408a0f23d41d1826689ef1d3427b40e191ea1ebc15583a300a2038428345398dfa14e22c6c4db0c890d2e1a5858d011e126c303453989fa20e429c499196021c644c846918baa2bd2237c49b08de1c3a263c6910c090b2e02a82cb098d116e229845b120d228e13088a293a7136c07743f987f21a6a031c8f1010a018c0fa416b902e05aa238c3cb093611c414949af8da61b8448449ab91da13844da49a584de102420147e38f820c4c4e447e18fc21f8c5438c268d070ec434149a38a8a268641d859e926f2b1c479491b91e620643a2891a8f231e44479491b91e624dc4878790886723ec22384328f23128455f894c85432d3c15046b992361ae231ec63d1599107620e879109d2246a4c8cb0b13d1026e04d88f08a87023c2a183a512c91716099814702ba19d42e2498f8be217fc52488ec931712a447d498389521b0a4bfc7450a9d25de0a08a4892e31be437781f092db29dc12445d78bae23ca4abca73080125565ae8b7286db03741b680a48bdf1c4456843c391ea306434a8af880c7018c038834884cb2cec2a88528812f025c56a40a18dc2099204bc0a1012e0f0a108c5ef0421116622c82d892a71244522416d8f7211b205cc71911d9028605080b902d9084636b821088cb27dc478426791ea09d4232424f849e099a24bc49711d9251e2e7841e8a57020450042118a56084249fc8f10bce1d9246bc7c711ad1e9647685f50f4906e650489fb089e06e249ac24b07fa15c248dc9990dfd178e1dc87128b270f2c2c9425591f209542f14765893226fa35bc8ed11e600e404f86b70ec91a7647684470782040c567440588a6101420142a58042008c47a829708b209bc22e828a833305041528198837b1a740de86068d9f1b3c479491791da13b44ab406180c201b40f84117823a045a38bc24b0e6a1c5a146c57d00060a321a9c3a116050d1e1388353068d140e28188fc92232194545490b91fa1eec04348ff91fa1ec404342b5856a009a477c0891449140e43288b30dcd0976281825c8edb26643b648e98ac21574432439b87360e2c52a48df91fa1edc04348cf91ea0e9413c8464897b0ee425e48bb93060942156c3fd05591c2600f82fa83df1c240f7485793f6214628d8c888c1f215c42188510c1d22d613c83a5069d097647c82510bc20972451c4f105761db23b8c5df04a11c8e39187708c1f23b4452860e82d705ac0df8a30842f08a410b86c69143129c47e4895846e01440c2488791f210fc281488591e60a7c511437591e60dd43b742bd91e60a7c15e487d8ace0e8452a487393d623ca435c3a10f25217e47e89b714291f2e13c87ca90bb23c40108019035e18b21fcc3b107f1063e4c8818f11d9034e47c8a4112aa034a429ca0b04c20afa04fc8ed0072027a426c551121e23c229fc05509fa08cc067437f86fe2c540c0833115de2bb44a38b1688331ef459b422b883208aa02dc8f71042016a14dc36105350b162c8853e85330a64162404b8292012a2d9c2990b6502de05b88f4847b05c411e408b8366022a2fcc5f911f50b6e36b82da85871b6c161441d883a23ca04ac09511e9170622f85c081a7034c47c40ef8ab203ba2b8c5fd0ae10ebe1d788f68dcf23f439d89a507690a4e45188fc849b0a4c12641f9910a07e2066c0cd11ed0ae637382b88f671ecc4ec428d851a31fa41ec01d0032068a00fc023003e068a1a2c499068905d608c81750c71096647b825906a60cd2411c2370ff1207e13d8735138d01ee246807a8117022c36640bb87b202ec0b642d785ae00d416647f9811a2892291c8f902061fe20fbc52303ed0c3e48f821d11e22a7c18747f9889a0bca3c4cb1911e5175e21e8304892f1b6c3c443f9892e0fe2261c4c311f917162eb85c50ff11ffe47c84890ffd20263338b328fff23e412b85e28fb3092402a86fa8a6f0e8c29b467d9a2a353433e4403880624fc1ff425d84ba24d2240c20109011f4629a87aa851b320448e828c8c3f199c459873a817726f405d46198c3e18623dfc8ed0db6281c30740f981f22ada3dac5ab04d11ebe47a82ab08c628a23d2c8ed0b8e19fa39fc8f90772238c264448180f207521bac9770e7d0cce47b848106ea0cca3d1c44712a51e76363898f0d851e4e2b3856507111d563aa88fc8b7f23b436d85f10b7d1e2647685f113811dd647e87c10eab1d044d389ae886f22c421b47539a9a06e2126c27504991cf663c881d0a1a21043e682870f9e19a468c8d0713c62824397c51b191908d637c8235046e26ac32f47158ab229ba1fccb0111da))) (q (ReplayFast.packedGroup 6 0x1142884709805600dc28842f78d1e29e460288f3156e1c2421342e591f217844aa4133826604e417241fd960207f401882f68e7b23c45a8855115e10a361468cee8e2f22344bd87d28dab2d64366c55114c91a4645384148d0f01943c4420391da21fc4e08941040609a2078c45d01e112be52084ae8193032447b41f58df21bbc0fa434f89560c041a7467b922223f2320c45f097918ee1d48831011a038a0d6cb15162e069c0d681a2856323d422e82b08c27048459d85d4885b10b447646018be22542216c6d5085917363418add14f2306447a8ab70f02109a108c21111d5155647981bf0aa9169e04486cc8b2f2064348456f8d1e2b744fa84788adb1c74395456b9042253a283c8ed087e26f2247c8ed026e111c44c44219a1e21bc68843cf91fa134c3aa43cd947215ac47982e311e90d762e6864112c50d5e47a82ab119d0bae17f80c70e2d08e62ac86f501de2354476421786962644577420784f212641d28a6683ff07fc2d341d78d322b243e98c5f03ad07f6580842083af33ec39e847c832b22343e980c7950e308a042c08d005901c647b87bd163d010e47582691282139c0ca85b10a3100462548279077219ec00885e108ba123c2028043074a011c04682ab05b2014c17580d1045a08e44ab404380861564475404384f211741dc867b00221784155839f008612640fe898f0dea25a408c863b0d8e08a4038851511d501c6476810311da10fc309404380862a4a008c0850932117413c83b9091e19ec3e5840505560e7c1ab88f700220aac1dc845d0f961e7425484a711fa031c1cf82ab08ba1e74254898f0dea021413c83110ade01c44758559042e165a063c0c70932263c1cf808504f2000418683cd0ada15bc03882db11d5031e12486a511da14544754011894a00441cf835d01ba0d3c28383608023255c06d82070e5a23ac32b801103ae0c341e688f3079e15bc343882100d6155c06381d5036e159c058860092af128c483479d8952117415583b90f9602141cf8279093201ac1a783610d4a23b428a88ea8a0f02bc4ff42f795be25bc1d842178d86085c3ce82f6837717ec5264017828e056c33b85ea802b23d400b80150376141a100c2010bc2255a4b5c6f904661b1a4b3c47f1589255647c83b91271252636d88ed087e0b0a49ec83f076a06dc382492b8a4e176a439c8f1011a1c144a589a889e313c44394219836e1be410c437986f22c3c56049178cde20da1a5c34b13d227144a4868288fb315447b8cfb08f9197656e8b0c876f19744e7438b87160eda485c333120d21465848a650d361544428428d93f60a346444295873e0a545814901846e272a461c3c704ea259a33dc45d0805152e36d854a85cb209c36d867a856309e41d282b084830904177840084830b9412048bf8d2e19c2300c2290e6d0ac647a82b10c02092245dc22d040e02040fa489d8dc6245a40ac68315b90dbe028836e8edf1ca440a876e90fb157c5134851969e2b72414c3fd11391fee22f82128fc323c45a885510bbf2d641eb403f807e23da0b9c17313d227144a48b1c8843108458589c513222bbc58e4321864223da139c8ed15da1c6413943218e52230c19087c287e70fcc2ef432d80161a5c3ea86710659070e0f381c283b7076c47e47d3987e28fa3c8cc3f15411c5e61f87fa8e1730f455043df87be1c2a380c8290fc11ba64148c288db31ba43f043b396e20eca34dcb7115990dfe1bf8b48830306045a3469783022d22005c1810015063e0c786968d1f063c34d43b1831e2d121a5c3b10d1d0b3e1d887d282e70b3c347407f92560d2a02cc8bb11e9015e0b9802900fe016402b46b98ea21c5a156c15d05590a662b2887c84570a6411544dd887a13722adc70111f514e62ad85388bc7178c47d46b38d7223ca352c97711f5187e30f88fc847b22fc36c412d82b6242a095c49b0d4902de05b89288253058411e4127825604b40948127157908fe24d823e80fb02a403e42cb864a0b2a009c31100250c0e3de83028b8b21142e242b5815e0ad210bc567042d17062e088fa8ae31d1c2b846918e8a261a098c5610261177e3ea85de865b2bd419645df8d220cb2210c2cf0fa50fae4788b510aa225520fec11512d504864788b4f0d562552078c3b91349025e570819f03420d7a031c8eb00c615643de87bb115e1bd44c1409194ee1d92031c7bd0f7612a447584b711e2126418987b111d61eec25487bd096e23c404680e3115e197c37c89c300c60fac3fc80d50bbe0434128406389521ec43de87bb115e23ac32f89c3062612dc478808d01c61be44768063015e050401380d50bbe0434128406391d61eec25487bd096e22bc3d883130d6623ac3dd84a90f7a12dc47883130f620234457865f13861be43c8822911da0c4c3d880e30692128c25288f104fa04ec04889dd136e2abc03181f5012e28b409081fd01e2108408d82d08f231e4405488f1011a1d923c8c7f9155e06cc3b246b391d6197c478808d0df210a439b87f9104e2abc13e81b30ec9163e3468a6102c9142e25388fa856f17ec1d640f1888e112415b88f30a1603c21f5c5670b1d0bf61f582fc83230644479407d861601f230ac4a90cbd0f5630a88ec838703d40e18a30831306244dd42fd85fa0f5222bc9f50e221acc340445191f2339c677893d0cd2114422b82868edb) (q (ReplayFast.packedGroup 6 0x1bc1e4804b09e21acc3a184b680df09e4389817f013a046c0888a89045e26e2003cc190fe2143c401806f040a12dc37782810436082c30a86290c3a18ac23484a10a2616a4003412191e21c1438f84bf0bd902ae47b80ab0ac21574253867b09de23c411b887281571a3433388eb0dae1cda037c2cf06961a5c53d871110460ec4090897d03710176346866711d61b5c39b40578d4623ec1dc86890742117c346866711d61aec2b38131053e10f41a989d511ee08d4024855b00ba178c188808906f202ac477830700ae01bc320413191d61aec2ae86a30d1a199c09888fb0772117c36b88f309da156c0e188fb0772117c2ad88f311d61aec2b3893b0d460d5c1d0868d0cce0c045388299072e07a41d0845f0296052411a808906f223bc1b78057097907a62f1844909ba1e9441381ed03d62364102882311e20eda0e1c8f70a6222dc144882101ea053c2fa85c70f4a197c11a837707aa21e443986f30d52070c0f48a828d771a3433388eb0dae1cda351c56d11d91a3645088fa8d1323ac59088fd094e23ea104cab70046082417d421191d615640bc82108ce731ac43180c718ed198e6358807100631dc28d8c550581031e38580c70f2116c654885b1151d193e2718421121106e657a81b88b4f02a42d3458b95222a3c38885b115b114a653d8528893f306447a8b270b1506e62868c1911a6315c67d88f518d6162c6068c77184632340dc8a091262278c5738d0700320f3442d8abb093d14a63c085288b2f303c61180648b1f0a9c51a420586020e8452d402396ce08145b24021804600841ae43cd82c205c41e6417d82f605f41e640198032006c1ae450391fa1f1c281458b911a0a9c160457d90ca1eba2b6c8fb08be0ee42ad447d8ede23ca225cc030f121a643c844458d762042003c6d10dd61a8c0034431916e1ec43ef441996121b32197c763065d08460bd821087bf21e430241d796a2075c478438b89521b22084c10904a10dee56f87e0865f23dc3b0838f04be0cbc2c54331832231820b7c56502dd032647b87b101910b260198a0481b3159c11086c480c323c4040806101b10b06606815483af2b7c36a41958d3219ca0b2c28106b90556374819482930acc0a440d191f6285c2fc40938e5a0d4a02ec8fb087a178c32b8148808b1224257403b8d12165a01bc76d11e500be4788019154500ae40c84b912fd007647d8093005e007401b802b120100be58084a700ba011401788ed003a00ec53488eb15de034401788ed003a00ec47588f30ae202a42b388a90002136c46a86f9011a1a32068c50701a202c447988f91a42339462b8b7b0e2229ec41e85b3066205cc34b83b10d3e2bd46018c0d0dd206546a6800b0faa1f7436c850f0ae2159c00d801906ba0004184866316762ab42a8878918be31e4397881d07c2055445781650f06193c2368b5107bd059667285670896278c4cf89fb192a05bc25f4155816215c42b384db0d861be4046868c81a328bc3964093894e23f2031c7430ad90176476801d11d600bc058803b11e602a42788567006e00ac41088e1137a17fc454800101a20552022c8ed003a00ec01780a911d613c42b388f311ee208447089bd115200042b8804509b6235437c808d0d19007600e804591fa129c47d401d95de0cc453d81730d2e20f400c88ed003a05944418b01163a2b7c34f802f01622dec57a871114d216cc00587d507da1c0402281d70e8623ac2b387470cc62ab460786e905d6154459d80af0152348447d801b06ba0e1c64a8a7704920b2401780a9015e23ec476804503ae1d0c4758567003200740b2888301621d1c3318a7704920e1c64a8aef066229ec0b98697107a2c0458e8adf0d3e2dec57a871114d216cc00587d507da1c045568c0f0dd20bac2a88b3b0546348402e801b06ba0b0402281d70e8600bc2b388fb00c6129c47d406391d60a8c3a3809309b6018a160c8f718ae129c23381951a9a12fc1608c030f12317c2188c790e5e1d5440e81b916a20f7c32742c991f2339c3ff8507081a31543fe8195094e2d446a6838315ce11f2160c447071e0b220ebc045054623ec0b2805d005e23b4479844706f60b02049c74709b622c404987b111621d1c394882109b6021c09d84148127106404941a58f4623ca09dc5b70a4e1fac3ef40459a4223ec577833114f605cc34b883d003223b400e816511062c0458e8adf0d3e011402e81a5005e002c3ea8711027626f42838447088a23e44798c030fba15f42b680b111d629a45bd85670ae216cc57a8701181a1ba4175816f192a136c331873716762ab425286d30dc21e2434c87910862075c458872910420b143c6878f094e132c20a41d799ca23dc62b84a71a9a075c4f38351071515f647d813b005e02344768499015202bc4df8a170ed110c62a884db066229ec0b98697107a2c7456f869f16f62bd400587d50fba1c442d98701181a1ba4175801b00320d7400187b109a61f1c47b8c570b8a12dc2538c5f0afa2d446a68c790e5e20141ef864f037105be3e0859682ab15c449a84db0b6e05bc36140d18cea1b0c37c808d01a104ee47d8431005e23b409f8567027617fc0b2815500ba02342c786f90d8619dc33a837b0e5a23ac1608001126905be04786f90b1d0596476816f02ca250c47d402f91da1c24017816f02ca250c47d402f805e) (ReplayFast.packedGroup 6 0x2cec0c082170baa2bd408d88e707e60a9c28788031412113c58088f511e61a546018c1919f62cec3cc884b0f5a0cbc3d582f90af626c4245458f8abe0642091cb3b16022c34091822a8abf2cec17c899b15ba213453c453988f2130639e8ab68787306461188f507860bd225ac681006111a65808469003e1732234cc1911ea2c0455b87a10b991076531853914f510662cb8ae287a30efc197c41d08d104e609e8077083225bc09c42f3983223d42c7842683ff33ec425410591d623b42b188f309da21fc3a28819099a173c260855f0aa903ee59d8a69042e2d0c5a78b5911e223cc58088eb027a2994341891b10fe2bba051c6810d1d003647d8a8103fe00341e088f6801b00340ff88fb11d623b42f886db11ee23e41dc895f020a10f42b2825f09120e3c14f87bf01460e1419740a3910a028a006c8fb11f223dc0ff825f071e122421e829f07720f4447c81ff11ee10f417980fb053e003447586750cee23d449a80010e5a0d4a1e8c30501450f0647c848907a1041e27d810683ff003433788f111ee23ec240800d11e623b447583c10cde23c42a88b3b14d2085c5a18b5116b22c0457686830e322b74586811111f223dc24481b7096a07fc62b82cf030217543f0811b11ea05bc635851b11ce15c433a830100560e8453d88fb18060e441f682a70a1e126452d871104ca06442fa43c1801a23ec33788f1078223dc240c4a506d90f0600688fb094e325462b8b3b14d2085c5a182cf0302175433787e102360e441f682a70a1e2d445ac88f10aa22c044768aed0e321a0c56e8d21161a044462f803b99ce23e467d840d0c81003647d800d094e23f2006c8eb001a159c47b88f9091200ec11087370db60f44476403b91f623ac006892f0ace1cdc36d88ed090200ea111c8f100fa0acc0468a6b049101de366813c809f20141f0400d91f6191c475800d0c8e23dc47585f100ee12a40274077853e0d4a006c8f711f223b4291800d085e097c1c780770d3a08a439b830105310036476843d0912088c00683c0861717c4377861480ef23dc18580768c8f23ec32384a711f9191e323866b11f623dc252836c890323dc252836d894623e421f815114ee1ffc081848900fa22a412482b5073a10040408079090208941b6873e8ce302044b8466b98ae191c2a88a69059e2cec0c082170baa2c045768683168623b438c8b0907ae046c47d88f511e61a5460c8c0307221f743f8850f11f2339c475840d0db612a45bd883714ca325408884a718be348467d86408beb315c62f87a719f623e42068ce711ee31ac331851b094e2ca43cb83e10be9191e47d8647007623c432388eb0dde12ec476403b91f2040c21f8c5714d20b3c59d8181042e17545bd8af5023623c44758d210dde23cc47a86951832300c1c887dd0fe2143c47b848919ce2d0c58083b9081a221c468803b11e21bbc25d88ea80772bbc341813d0222317c253865f0cd617ec2ff83b90ae232540a9883700760f941148507040919ae67d86408c8f12a447d45f5885629f42fa46418ad623da09ecb4f16b223c4532813d10a1085e16782168bef23f446685f68b7723f446685ba893b33ec4f3849c86ff0dfc338462991a612f22facd1919de340c2fa45f78f621052224cd03050e346c22445f5876e19f22f1c97d097913ce635851b100613ca25ecc0318d623d40888c0d05e20bac3398397097914a61bc85288a0b29f468c8669100a27f42868cef083a340c28245df885633ba178c70b05e2031a2d4c2ff05d60bc634a82f0851b33ec68c8d1b1a1e34444908d0308360a32279c50d09e5168e47e88c50d090f562e383d48ad7146c2adc805162212f61f084bc893b210424e446986f211a2294c449050d05261cb879707c22c944208a7d1a32052201dc565007513ce47384bc854f306447a87f1054e1b6226ec39718e614341ca84bd9082282424ec37914fa11a61438d19089319a41bb443b8a6a322c21d442b991219aa20ec88f108d0efe4478d08876f278c42343b198f2323a1cbcc77100d0e5663b8c8e8017002c3eb439180161f521bccd4d0f990dde6a687ce8403080447c415b82b620a202bc05711e90dbe20e88f285cf10fc47d42d98ad623da120c2e704810ab60ad82ac8513086c1df41078ac2041a099c13311d508f63dc887c83df07bc478418f917623c209cc21b031d04b609c812c84370d2c1d8420b8c8e18120f4c6f10ab207a2088c8f318060442104c8fd119a1a120f5c88b0e7107a627985a31345070e4788b4f0d56177a0dccc1911ea29ec10485cc82ff1a3c586400791f612a4003414b887a112421f867f11e505262538d4d1a421272083c5f7020d0196573852900c904c62cb8c5e824322bc1d6411b980623cc47a8c190d2a0e52088cc0d078502ae271842109fd001e47580070ab21a3433386d70e6d001e003805c80df0e5c1c789950e8623ca003c007076d01763ad887280af1e2c3988468800f23ec02b88f90d1a23ac05583a1060201742b3812111f61a24346805711da01742b388eb0ac20c0414c88f91166199c2ae8865148a0e5c1c784a70cf613bc62b873b1a9a34845bd8a69059e002c577834b0d2e1f5460183bb11e608f41ab86950a36339464a8c6b000e12944b08301071e23cc1c88397074204dc1ab845f04f2014421582d912b60d0c1aa831b13da))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc14e851b18d623b42238c57183223d418083a1107229c40d180fb0d6e298c2bd885119ca09244468c0d14ee110c4738c23169e083c1f08ae715ba29e462f8ab703a9022e00680b30dde19bc4c5857311d6197c2fd84b919f615940158a0f11da235405f83a118d6315c53482cf1676060410b8b7b07e6175457a82a70a1e23dc28d88031a42245c370899d16022bbc34188b9183223d45a18301071e29c441c83870346214424f88e701f633941f0808b1032204c4068585180a2a446068c2302fe21041bc828706ee19a468c8a7d165631cc62f859715ce107417e408b98d6315c53482cf1676060410b83f30baa2bd4153850f11ee146c4018b4316022bbc34188eb07420c04538838f1072068c428849f11ce03ec67283e1053a1b844768447001a306447a854f088a29ec055884106f20a1c1bb86691a3229f45958c7318be165c3ed82fd093229dc04587110492027c10241d598e61e5c594842b14fa0cba0bfc4e30842135c0f5890881f723b41dc825f0206141c2f08b2e817f129c0ec407787ae26c405f402b816623ac2b2800d18ae23dc60c88f5167629a410b8b43059e06042ea8391160223cc601869510321d140b787dd0fe231ac287851b100605fc4768aef0d0612a45bd8af5023601dc25488f5001a23ac059856511e620643a2817f11da23dc0b7830106de1bbc33787fd11720e84015808d14ee271c03e8765060e09ec15a87c9095612dc14080fd0396253423d81d4805723d400680b311d61594254866f133a245c37088f30e8a20642b886ef0cbe17ec25c8811015600ac0b788f70a3631ac62b8a69059e2cec0c082170baa2dec57a811b11ce05fc476839118061f7460c86950fe2143c4018d2101f61f6c088819118be1e5c5948c730856113c253832f19f61e6203bc8f116a202345ac80770222317c28d8c6b11ce31cc595844f060223c424c834714ee129c6908b3b0742167425f81a30e7a06443cb842b00fa22a412482b506d20cbc67d8798845715c40158675149507564cc82c482ff23cc47586db0be213b443f81bf0aaa08ec4a0894681ef2cec534821716862d6447580f702f205ec426817e81ef2cec10b8b4316b22c0434184790ade03da0bfc68102fd03de11585ef161902fe1eb83b3121e11e456e40b391ee23ac0ea85a111ee12a45bd85f511d60c040ea838f053212944b084a30dde19bc26a87fd0e6e02cc476844704520a7418083a106a602bc05480bf0e5a285c18380f7088610cc1a8835509561d24229828e81672c045348aef0d0623b422382291a4223dc28d8c57059e2cec0c0821707e6175457a82a70a1e31ac4018301071e096414e8c95183223d45a18a7b07420d4c53880af01521cb40d18a1714ee03dc221885108662d3c3ed874902ce083c128849f08a6165c0cf8281017a2bdc62f83350166173415d8a8f05ed17d647588f703aa12a4253800d03b216822e6c8e71412113c3cb87ab18e627f418f45a191e20c041c78299053a25841a9808d015e1cb42f68a770bce23b436d85f112d514ee60c8c05042e2d0c5ac8a65181a308c47a8b0115ce0bd43c08030898314ec2d0865283732c04534868316a223c45bd8b3b11d61c6428a873d037111b632484c0879f30646028c0d184623c42a88b5111ea2cec2cb82f5017302e439e41d98cde1d543e281d8863f33c41df8cfb03fe1eb20ecc46d096d075664a88f70a36315c0ea88f10aa212a45bd8b3b14d2085c5a18b5116b229940888c5f0bea31ac63989fd059e06042ea8af502362c441f982a70a1e2014504844f09320c0400688f511e634842538b0111d60e84046807d12ba167425f81a3079e0c1c25f807d15da29dc45487650e5a0ad452a8401063e0c740ec8aef00de0d021e7c683079e1cf453d81910a2a1e5c47687ab14ee22a46788765077e0ad41b4832e879f315c4788551167629a410b8b4316a22d64532811118be31cc4fe82cf0302175457a811b16220fcc153850f100a282422788f511e61a54601800d18322c0447586830e7a06443cb83cf02f205ec3408cfb0b9917d662b8a69059e2cec0c082170baa12a45bd8af5023623c42a88b4316a22d64532811118be23dc28d8b1107e60a9c2878805192a2824227800d11ea23cc69088eb0ae21a5460184a718322c0403184db0682122c4768aef14f61a0c2c781910f4e27f42fa817902f61a0467d85cc8beb23d4690869518322c0467d87990b9a0cbc4fa857a8b9b1e64425832f0f5a0be43e8458f91e215445a88b3b14d223ac39e8a790a3f2414347856f02f61a02245c4a90ab21bd4090838b0a82235c2c08652879f0b3c59d8181042e175457a811b16862d64532811118be31cc1d883f3054e143c1cb8a09089e122c3d589f519e215ec1e843418db617c4276887f0cbe17ac1a085c90c31075647b800d11ea23ac4798571094e1bbc33786150bf60f3c18085ff09aa23b42548b7b094a128c64a83a114e2163c24c8a77011a01f425f895d060e092439682b514aa0814200831f063a03f40ea822515ee10440d0851e8b1f23dc00688f511d623cc2b883cf0a36315c53482cf1676060410b85d515ea046c63588e707e60a9c28788031412113c5808aef0d0623b46908b43169e04f40888c5f18e627f467d879910960cbc3d6857b0f5605842c787968013232c004448b859e) (q (ReplayFast.packedGroup 6 0x341d08c6b11f623e421f84a90772129400186570c2a128c2f885ff0bf617f44db83b508ee034c03488910ab2260453d806a833723cc2b889610c2a12f42fd8665192a26dc527847707ce234205ccb3b11ce0e5463f8c81123a31cc40584790172317a06cc7bd115d01a632f85ff11da10fc08187371172252428380390bda0774034825101c6096c188869d0081000e00184a711f5000e001800d116223c424c89c3067e0f42033cc191676085c5a182cf030217543f08b5116b223c42a88a65164e23d4580806681731cf42cb406b91f210346738a69059e2cec0c082170baa0e445a187e107da0a9c5a88b5911e2154469088fb11d623d460c8b0116f620dc5328c95164e16a4401850d10820de414383770cd2346453e8a0911ce019e24f82f118aa0444240819f0172165a001c00311f21bb437b86f50df229a41678b3b0302085c2ea839116861f841f682a716a22d6447888fb11d623d400683a1011a107425381ef0c220ee419f810d07a2123445388ad156201ac3fa87f319f6019c0d7885d01360a3c46e83650bc209c447982cb0805019e00686c111f2103447588f511e223ec25284a719ce263437a86f914d20b3c59d8181042e17541c88b430fc20fb41538b5116b215446908c1916f6299459385a900ce1b6c4c088ed02060db410a8c5511e604444468c5f02de32542ad406798322cec534821716860b3c0c085d50fc22d445ac88f10aa22dec5328b2707220fb415388f50b52003436088f9081a23ac47d84a5094e023467386f514f6263437c8d211602036441b86af0ff2325402788ed15da1c64341873d181e308c57382f10ab63184033802e80d71be4478808d03de23ec47c88f5094e0e8467386f50aa2066c47c83b904521b6c476810311a2007420485e107de10041a2806b05b5066e2548c1911ea2dec5328b270b5231ac086840d131a1bd437c8d210d8a20dc2b38c950ff2295c56c8c551006127c28688e714120edc1bc828706ee19a468c8cfb14f9019e13b8190809f23e41dc810311a20e741138066800723ec25488f5000618844448c19167629a410b8b43059e06042ea87e111e215445a88b590dea29ec47585b107f22c3459383cd12262c040188b7b0e7a303c6118ae705e20e441f682a70b5213d40b888f90dda263437b86f91a4223ec00683a1083a129c4e1833f07a2229c45689090b5e1e6c28c84f109ce13a415e88ed15de23cc62a81030e0e085462f8565009d00be478855116a22cec62f8c6118aa0d8c51a400391ea23c447584f5000605c447c86ed131a1bdc37c88fb001a0e84046841d094e07bc308811912f218e447681970c9a066c17383b9067e0f4424688a7115a23441ce890907d200bc40d8713036605043b287f305050a464788499011a0e8448f834512ca0d34440404f992a30143d483b1141223cc67388f90ace2c0c62a853505221ad467883bf08a2103408683b70486013a113c225044d107624d84950c210c360db891f0df222c447883a1011a10741898301061a0d840bf826b086e136c2cd8a52883b23c404683a1097e05fc55743d18dea1be437383b506260e8404689c3097e038c086872d0ff206763b886ae816323c424c80b111e20e8404683d1121900a622686f50df223c41d0808d0932195c4e1801d0b7a043419f85ed04a21cb401c819d0052059a04dc8f1035e1264147809b0c5d05fe478808d0bce05fa1e8c1190a7e18d21b7c3a104f6207c2a9870d0569085647688f114ee23e421e808d0cae1cb43fc8365036617b410a88a9159d0d9647c843d11e20ee4100846a844f089c06e88e286c7120457643498f6e1b2a19ac7a70f2e1ad41d88a09089e173418f8c7f190224741b1880b14c6068c14843058e7a2adc2e642e58f4e0ec450483050d8220144fe82e4860b31ac33187970a1a1ad417bccef07a10b962868752857f0ec450484dd1456141211dca7b04750aee2d885ee851f08cc05887f884b329ec53488eb11ce0e546398c5f04b2165a0d2ca7b11f20ee460c8b3b14d223ac2cb81a505fa308c2d88277181a0a040698c05091a016a13bc8f9087a27d4388836505c909662c582fc847710ac21d871115b1069660c81a511e907ae250872304d1016e241805a834b165c573878105f9067e47c83b909121a0c0188aed13ea1c4421f84ae82d323cc394887f0d9d003647d88a1001a23ea08fc3a1011a01f4479838f0932270c19f810d049209dc1298305069d02ce2ac86f50981022e53488eb0a3e2b7203ccb0114d21a0c478855116a22cec08f402b8f320cba006c08b131600ac059800d11ea01e4475411f8b1e11a203cc8f10932023447b829d053e0e3c41c84a500fa0c041d081d511da111c53b84a311521cb412482b5007210040b4819f02d223b447b816f034a0afc08f826100f21d3c395407982de09ac47b84a307420c0426d848b106e08a435b80790666036c0f5419f840a0d240d0819f017907ae559890683ab23c436d85f10a2a151c41b86f9036e179c316817f8e5a1fe207dca630a7102fe4738a090939022e00680b30dde19bc4c588eb0cbe17ec47b802b141e23b42b288d5017e129c67d8c6b18ae29a41678b3b0302085c5bd83f30baa2bd4153850f0a36200c690891716022bbc34188b9183223d45a1808b05461d143a88c05071e09b40e588d3180a) (ReplayFast.packedGroup 6 0x23ec03988f1011a23ac47a8c6b19ce23e460c8b3b14d2085c5a182cf030217543f0855116a22d64580801d15da1a0c476871915ba2c34593839107da0a9c2d486db1a4223ec206806b0932195c37c86f5138629ec19f810d0e5a09dc52b8a2504ca31541b28aab0b2e127c0d7880511ce317c41b83e118e6325459589fd05ed01ce67d840d095220dc64a84bc805312a42f5401d800623ac47a800d003a22c44228843104e03645808a6911d623d400688f111f612a40148003003a211442188270a962bbc34188b118322cec10b8b43059e06042ea87e116a22d642a88b7b14ca2c9c1c883ed054e16a403987b10c2a105445787f70b6d0366479857110421ca449a89b70a4e16dc3ef808f0fde02661d0835880e723ec22388f5053e23c425488451086209c2a584a519f622c460c8b2716f60f2c6908c6b0742023424c861509460e2c02788d5117217f433288af180a0f3c4db826d0a4e303433180910ce600e415a809f058608144488ce518aa0f8462f8c73165629f44258379050e0ddc3348d191a1e34441b483e710922ba43c2401d98322cec534821716860b3c0c085d50fc22d445ac88f10aa223ac47a800d11f612a45bd8a65164e0e441f682a70b52348447c8ce7003a1b04039800d003a1b0447d88f9087e23ac0818ce70052306459d8a69042e2d0c16781810baa1f845a88b5911e2154447a84a916f62994593839107da0a9c2d4800307963484580852318aa127c30a85f10bfe2bbc3418cfb14ee1034169809911d615642b28a7b192a163c098855a81330e2c45c89490a0e00e4016407391e604440b782f1192a12941b6840d18aa317c67d855a805b23c41b084990cae09242f680750201007647d88f9087e23ac006810319ce00a460c8b3b14d2085c5a182cf030217543f08b5116b223c42a888f509522dec5328b2700060f2c1c883ed054e34841d0808d005a23cc2b889610c2a12942f885fb0cca26dc192836d081a126467d84bd192a15941c28a4f04561d1445c830704f60f9c00e812912aa234404c8261154d00b6478808d11d623d40068c6b11f623e421f810319ce00a460c8b3b14d2085c5a182cf030217543f08b5116b215442548b7b14ca2c9c1c883ed054e16a400183cb1a422c0414f852318aa127c1cb86150be217fc3328aef0d0602e41f08cfb081a126432b884106f20a1c1bb86691a3229f45048c950aca142452788b912920fdc2838039040217b40f940298006003447a88eb005a22c44228843104e00a43d8841501b2306459d8a69042e2d0c16781810baa1f845a88b5911e2154447588f5001a23ec2548b7b14ca2c9c1c883ed054e16a40148b01000600b44218845131a17ac57786830dea29ec2c78c0f07860bc437688270d8a1b8437b87b1116210544628ab112c229dc690844700e5036647988210e5204ec49a40738f6222c420a86c1108a210c4138cfb0df20f2c478808d0fee1fb42db8865126a09ac602811f06c201cc42a8223110101ce55b888119ca3184130884913da0a6c688872d0bda156c0398c94805323c447d8003005a23ac4228843104e33ec37a8a7b131a306459d8a69042e2d0c16781810baa1f845a88b590aa223d400684a916f62994593839107da0a9c2d48d21160231ac1d0808d0932270c086804f11e6301429d8c0d0cc619cc2f5865915de01e46308b2918e6113c06c884510860e84478808d009e23cc24c89c3021a22c437a810310aa00a400e80e30b360814189888081b3339453e884b06f20a1c1bb86691a32346c6878d1112420be4681887104860bec34082310bbd013e458857110421ca449a89b70a4e0d62016cc19167629a410b8b43059e06042ea87e116a22d64478855111d623d400688fb09522dec5328b2707220fb415385a91a4223e4673804f11e6044417884a506da103462a8c5f005a1b040b78c9519f6156a016c8f111f623ac47a800d11f2103460c8b3b14d2085c5a182cf030217543f08b5116b215442548b7b14ca2c9c4798ce70dea1be41c883ed054e34841d0808d0932270c0868cfb097a32542b28385070e0c5431d802d0339013e47d829f11f210fc08186f50df2000c1e588f1074202342528a7705a6126432b89c30e5a043404286af0c5e094402780dd0bda036c23f848508b61a92020c82111ca080a001c8fb094e000c47d88eb001a0104069c8b10c2a04b406c83b48083000c47d88eb008223b42f8861480d723ac47d85f10c2901a62b2860c808323e42068ce711d623d400688f111f6129453482cf1676060410b85d507222d0c3f083ed054e2d445ac85511a4212a41b68b7b18aa2994287849f00d21b040358a69059e2cec0c082170baa0e445a187e107da0a9c47888fb11d60034252836d18aa143c5a88b590aa212a45bd8a65093e01a43d888f9087e29dc1dc840d19ce000c6908b01053e115423786150dce11dc2f885fb0bfa1994020825511a233ec577845304c21cb420383e90d061b042548b7b11ea0e8409387f70fea1fcc1c980d3047a1ae2069c8f5192a29542ad836118be066416583ce80d723cc088816f18be325467d855a80d3306459d8a69042e2d0c16781810baa1f845a88b5911e2154447588f5001a23ec2548b7b14ca2c9c1c883ed054e23e421f83b9081a339c0018d21011a126467d819b19f623c424c808d11d6))) (q (ReplayFast.packedGroup 6 0x31ac0db8491123e23c447d84a916f6019c62a8a6916762d442a88127042e2d0c16781810baa1f8424f8b2707220fb415385a9072e33ec0358c0514ee036405c83cf008a32541a48a7b18be31cc580802f00f2113c3cb810118fe320448e824310160d7423c8171124208ec0154101983223d453488eb08561e6418f832f1a1e344449082f910e20bec34083f081f72bbc2f88546808b28242278c5f167601143cc832f12420be412182fb0609036624888b10cea2c0453488eb0d062bbc36d85f10a2a29ec18680310d8e2a442b088270aee15d44db8a8480d723c453b88b10ae21ca449a8865136e056c13d836f0521019e04683a100fa0a74102809111520ad2022cb3b18be31cc4fe86b518fe320448e8797101603ea017c8eb11ea003447d84a916f6000c33a867714122ca464a8079069229ea00ecc19167629a410b8b43059e06042ea87e111d623d400688fb16a223c42a88003024e2c9c1c883ed054e16a433a86771a422c0447c8ce7005e23cc088857105e226dc67d840d003a1b040148c950ab6317c6308c55032212044768aed0e321a0c022873c803b23e447588f5001a000c01788f3081a19dc33a89350e3633ec5348b3b11f62d444788551024e300c60683fd104204446738c19042e2d0c16781810baa1f84593839107da0a9c2d481b71a422c0463586630ce612f424883e1192a247c420856506920c541bc8a7b050e0ddc3348d1914fa2ca40c8801d11e212942a88b51167612a41b68b7b18aa29e462f83f918e61c445558b2a803b23b457687190be2164434187730e7a00745bd404589522dea017cce711f2306459d8a69042e2d0c16781810baa1f8447588f5001a23ec5a888f10aa2000c0938b2707220fb415385a90cea19dc6908b01087a036403583cb112e1b04014840d095232545bd812911da2bb438c85150d0629ec39e80670b2e0404602869519f6156c62f802f008a3152080c8eb11ea003400186770cea036444b806b005232546738c19167629a410b8b43059e06042ea87e111f62d444788551024e2c9c1c883ed054e16a42548b7b025223b428a8a7b00ce1c645808aed0d061cf42cb88f9081a34840dc8c6102020b92022c9f50e220112094c8eb11ea003447d8a6916762d4447885510006049c2548b7b0cee19d406c889700d600a464a88f9081a1b044498ce71832085c5a182cf030217543f08b2707220fb415385a91a420f0462a849f0252145453d8cfb0ab6317c2cb853b14f20fe42d882770502016a094ca69167623ac47a800d11f62d4447885510006049c10b8b43059e06042ea87e10cea19dc1e08c55093e12a45bd80d9112e01ac0148c9511f21034360889319ce3064593839107da0a9c2d48d2116022bbc3418cfb0ab6317c2cb83cf0e7a244c482805a824f085c5a18b5914ca12a45bd411f91da2bb438c881481b3339c47c80030cea19dc53482cf1676060410b85d507222d0c3f083ed054e2d445ac88f10aa2348447d800d183223d458088eb09522dec5328b270b5201ac3d88029192a10340398c05181a308c08f88eb11ea003400186770cea01ac3d8807311f210340148c950d82306459d8a69042e2d0c16781810baa1f845a88b5911e2154447d84a916f62994593839107da0a9c2d48ce71a422c041e08c55093e33ec06c411f91da2bb438c85150372019463082f105ca04062d08c5481b3156c62f83cf0a7602c63418a7b0a2a2bba039c9350e6a0ab2035cc19167629a410b8b43059e06042ea87e116a22d64478855111d623d447d84a916f62994593839107da0a9c2d48ce711f2000c0db8d21160231ac2068491123e09dc03988fb000606dc248891f04ee23e447588f5001a195c1dc88f1011a306459d8a69042e2d0c16781810baa1f845a88b590aa212a45bd8a65164e0e441f682a70b5210f4580810305a602c4577851503aa29ec64a803100d502c66358c19167629a410b8b43059e06042ea87e116a22d64478855111d623d400688fb09522dec5328b2707220fb415385a9000619d433b83c118aa127c1cb88f9077210f408182d3036e124448f8277081a02341d084a50946339c6908b010d0602e41f0806b192a0e141a4830714f606b417982650b2e2ca41db8379050e0ddc3348d1919f629f2039c8ed15da1c6428a868314f61cf403382f3181e165c1cb867316520f841db8379050e0ddc3348d1919f629f2035cc6b0782315424f839719ce306405c83e111f210346908a09076e0de414383770cd2346467d8a7c8053159440b82e8803b06dc35e80b0800723ec253800311f623ac00e88ed0be201ac4228843005101ae60c8b3b14d2085c5a182cf030217543f088f10aa22d445ac8b01003a2bb434188ed0e322b745868b2707220fb415388f50b5223ac69088fb001a23e4673806b0d8201cc006806b0d82339c47c8c19167629a410b8b43059e06042ea87e111e215445a88b5916020074576868311da1c6456e8b0d164e0e441f682a711ea16a42f888eb0db6348447d829f081a12a42148b7b0a2a20dc39e8a7b192a165c0338cfb0ab6317c1d08b0318a901ce479811102de0bc464a8cfb081a12a45bd855b0e7a0cc2035cce711f2306459d8a69042e2d0c16781810baa1f84478855116a22d64580801d15da1a0c476871915ba2c34593839107da0a9c47586db1a42) (q (ReplayFast.packedGroup 6 0x1ac2ac8303024200242ca899d11720ff438d86e1058a133c289869080d723ec47c843f11d600340818ce70026300c60c8a69059e2cec0c082170baa23d42548b7b15ea234c479857100061bbc33786150bf626dc580830b15de1a0c2ff89610d2a0e443ee87f1104234845a1802b074210341dc898f19f612f464a8565122e0e143a2899d11721b844a4850701e6255446888a3091a144c20a4067811e0262032c55d007b16dc047804e803f317c6308c55032212043ed4013800619bc47d88eb11ea003400987b1119a00f4253801e807b1bbc27e855903d2151441d84c113461ccc2d285d90d4207443568889111626bc1c5401f8006004c46688eb11ea00343d987b10d8219bc3778d2111f6306459d8a69042e2d0c16781810baa2c0453d84a90616128c252861508aa2dec0ec841511da2bbc2ff85fb07960fcc57a88f919ce123422386830e2600a42918cfb054e040c20688d100560c942298c9518aa0b4c20380e5164e16a424f855b18be069458b81a7152a186c176817b003d0076458857c802723ec25380030cde23ec00688eb002600742ac8303095204b4090401f983223d45808a6911d6165c57382fd184619246068c0507fa015c49a401d801a004c4588cfb18d623ec47588f5053e000c33786ef1a42306459d8a69042e2d0c16781810baa2c0453d83a109520c2c069861516f604b44768aef079621142fe89f107e62bd425b88270d0626dc15385270b6e1cdc4ce802b140610540478693047e1b8459385a9118e013c5a7803d0fb62d9c5588c050a76098455b866305e202646308817103616146398c950c9e2a4415f833519ca097c62a401399f631ac001866f0dde348447d88eb11ea003459d8a69042e2d0c16781810baa2c0447c8ce7087a195c1dc840d0026156418184a90616128c252838b16f608e415b834911da2bbc114894907e62bd464a81030a461a0c3a48039054e0b4c62a80970a1e200c286884106f20a1c1bb86691a3229f450488e7093e04f44288a770bda068c00e836100e9004e47c840d11f60ee421e8ce719f631ac475800d053e000c33786ef1a42306459d8a69042e2d0c16781810baa2c04254830b0946129430a8b7b11da2bbc2ff85fb0bfa263c1f98af50206148c34189b7054e3154015850f093e0e5c0098aef18d62cec4738259003e2242009c3e110820de414383770cd2346453e8a09192a159448b88b90e92025c032881711f20ee421e808d093229dc527801d07ce06cc009895500f62342032cb2b0fb61062015ca7b10a204e45488a8f13ea149423c401d8cae297c4a440038006129c47d4003800619d433b81b711f6003447a88eb003a01ac00e8a69167623ac47a88fb16a223c42a88003024e06dc60c8b010056019c6028c0d184601e44768aed0e321a0c04d83cf15ce01945bd8c2f1862008400c85590dea13044eb84010a55026e47588f5000600ac00686770cea1ec401488fb0136168462a409b98322cec534821716860b3c0c085d50fc223ac47a800d11f62d4447885510006049c593839107da0a9c2d4802b0d820bc4402807915da23b400e8067180a19dc33a87b1005232546908c5f16222824227802f0f4e12a40dc406b91e605a4033806b11d901e660c8a69167623ac47a88fb16a223c42a88003024e00740158067180a303461184a90136306459d8a69042e2d0c16781810baa1f8447588f5001a23ec5a888f10aa2000c0938b2707220fb415385a900561b0433b86750f6200a42d08c55093e20140db8491123e12a45bd8447003a019c6028cfb192a12946908c5f00f22c445778a090be214542278a7b005e1e9c05c81b711e2008400c82fb06ba10dc31f8945113d02e655b8a7907f22a4454789f50e22149407480e70af609442ad827119ca040c1dc85e104b610144b383dc80f32c04534868311d623ec47a800d000619dc33a802b0f6200a42d08c5518be348400e8c9518322cec10b8b43059e06042ea87e116a223c42a88127164e0bc43608b1114120e441f682a70b522014227802f0f4e22c4393849109522dec67d81b700f229ec2ac86f5098211b448f88f114ee008400c83cd0c5e2aec06180cb0ab606640168ce481372dec60c88f5160229a4475853b01620bd2033c6750cee01160318934805f1b044fe8752805700745348b3b11d623d400688fb16a223c42a88003024e19d433b81b718322c040468491123e00bc4768aed0d06019c6028c0d184600ac478808d053a12a4180834703aa1682015cc550136325401583cf15ce01145bd402b98322cec534821716860b3c0c085d50fc223ac47a800d11f62d4447885510006049c59386770cea0074046802f00ce3014635839107da0a9c2d482f1072e33ec4768aed036e124448f8d2118be00ac25481b8805731cc1d88a09089e17343cb82430d6a2484015409b91e202341d088b10f6e205c1a485630496091c000859b03aa08cc04d40678b7e23b4458857110421ca443f83fd09da26dc04c84970a5a07aa022c23310ba0d72017c003036e124448f8c6b003a306459d8a69042e2d0c16781810baa1f8447588f5001a23ec5a888f10aa2049c593839107da0a9c2d486750cee34842548a7716f6019c62a849f072e33ec0358c0501b202e41e78045192a0d2418680fb11d623d400680030cee19d460c8d21003a) (ReplayFast.packedGroup 6 0xef43528248815f15c403184db091502a657a84a916f501be0d388fd11e623ac36d85f1074208c411f88f50ae205a447b83010952258407b821311e201bc0468299071225ac05480af127d08fe47588f30db6063c43f84ed034e23f411f88f710421ca43ab84a904861584109853311ca11ea121c8eb11e623dc410887f09da1ca43ab81bf08f508fe11885f111d6069c47e830101ee2724478423191d623cc36d818f10fe13b40d388fd046208fc47585f1034e23f407b84a911e6090c2b0821300c608ea121c8eb0be2069c47e80f70952005c4798569008a08ea11fc8f50ae2018c26d8228846323cc47588f7104208c211dc8f1011a0aac1d0827908ba126416b891f069d08c60d388fd11e623ac47b805b074e22c439487b10eae083c3cf87ed0ac2219414942038df223cc10180050c5908a625483408427136c1a041fd88ba0e8c155805101c2099c08a85370425066e47584a90a29016e47b87b11162016a0ccc19b0332282422781fd081a339410a422791e621fc38e865a8447269c20a421b86120aa2033c33d00cd08560cc819b0a1a282453e884b051a14a2107c8f711621b7a105c8b10e5226dc293807114b22872100ca09089e07f63cc832e83e723f445887b10fda14f20cfca691602067a004c2cf06961a5c10d869f15ea0b0444680090b65067e0cf81a483a329a44758c7f1902247456c880b08f207420f7c31d06360f6a01dccfb19ce00ec360855a83d733ec20684bc83d323dc4db87c2832723ac47b80c90a6220840c941e78ca22b9a0eec8a504960ff4519419791da23ac36b88f7019214c44108367116e03d40a7819707a9075603185710376134c1578934834f129c47d40c991ee2084064413f827e069a0e8c5b10b6506e6635851b1259069e2ff865e834b29a410b88eb03fa2b7c5488a8f13ea16b423c41a3913a23b20cec7a710ad066e28d8b108333146c402418f8c7e173c2f8841e831318fc4a340ed91da1b6c479881910fe13b4076846082fb098c4e9417b823207ba047c08f0479039647c80e5095a18da065c8fb150223e4065856d0196017447588ed0db60e344f9417991da117c08a85f1041622520b9c11b09e505c61f08b2b093902e61ff847107f502de60d8c03014630346118a7b167629a405b80b913ea1a3a05ccb3b14d20d2c5a18b59180623cc47a88eb02e22b9c347817d0171042e41a87c1021505c660d869b124e02da0b5cb3b14f605cc5a18b4f16b223c453482cf0302175447583d707660aec34740a3967629ec0b98b4316b229a40518a650d36001410787110d1d028e0b98b4314d223ac5ac8a650d36008c0514165831e0b7a03bc7fd00ee23ea0adc181072104f63868a9b0121032e47d80cb094e23f2065c0cb000623ec00888f8826300d430440f78cde1bbc30a40cb826223e400188eb11e219bc37784bb11f6197c47685ff055601de22e8a48801b2cec1678181042e17545a78b4316b223c44768b0115de1a0c03b8c1b11a601ec6068c23001a031a04ccb3b059e060410b85d5169e2d0c5ac88f111da2c04577868300ee306c469839107da1bf4287807b01ee30344738c231412026406540c3983600745a78aef11da29ec0018b3b14d21f6c061802b18c101ae59d8a69042e2d0c5ac8003160223ac17f807902fa2bfc0358179096904e606384f310c21372098c4a911f5037e06f88bd04a104a647584ed0db6206400b8569037e0b2206fc0df143d006659d8a6911d62adc00c817d05020cdc57d40c3981a306c61180c2817302e457f41238a020f7c484411f874609e42a9410186261ec44e4402196761e240108ae681371df43bc8810804300840be809a81f720ac4198565090e26bc37686c6817305e4340401996762adc010801906ba083c05c402b960200aa07bc88d0e2e008400c820f14c903ce475858903121ed206ccb01023d004e5808a6911da2bbc3418012819720144fe850d05ed030e59d8a6911d62b9c05b817d07f21a044fa8164817327d4213409b952a1cf204ccc73001a317a045c681084d01ee59d821716862c044768aef0d0604f2006c0b7001a2b9a03cc2ff05d60b8c4ba406b9676008400c817d041e2a5432e402b956e008400c817d152a083c015870280cf180c1b0402b95222a3c4fa852515fd007e0b588ea803b2cec53d88ed169e2c045348aef0d06004c10b8b4316b223c44758b0d003a243c2d88122803b2cec57788ed160229a4341808b042e2d0c5ac8b0d136203da009cadd12de022a006c02102fa1b92004c02102fa2a52001c003114223ea001c8fb094e23ac47a8003002623cc004800d0f6623343d885710cde1bbc47d801d11f20ee400f84fd0ab207a42a2883b09821ccc30085d911da1a8421f81d103ce0c940a9836a803f23ac47a8003002623cc004800d0f6615c400e88f9081a339c0b78c950d821a5460c8a69059e2cec0c082170baa0e4460187dd0fe2348447d8b431602019c2f888ed15de1a0c67d84a916f62bd401588d302220bfc178801f0ab5019e47588fb00061bbc3378614801323ec25388eb000619bc47d8009061623b2004c8eb001a004c479882111ea15c4001866f0dde23ec30a85fb136e00244588729025a021c413852700ce16da004c8f511d6004c4798571001a23ec00186ef0cde18542fd89b70bfe12a441088f90206)))) (q (q (ReplayFast.packedGroup 6 0x199c443830105660814183835109522584251871514de1e4c0bf831d063608b448c406d91ee22dc29884a90e2a29bc2b3855d007e05742fd865f0df227440fa808500d9031e47b8531116e199c537865f0aba17ec01f406d81aa0434239806d039a0944261831301c5015e479811911ea1a5460c8a69059e05dc10b86970722300c2548b7b07761fc447580650196069c47e866714de157438a8a7b0946129447c80ef087e0ee45808c95018e1aac104830b01ee12dc47b8c5715de054c3a1819f0a1e0c94229869f15ea062c532815101ca015c14440c791e623ac03280cb034e23f447c80ef087e0ee40c888f3023223d434a8c1914d20b3c0bb82170d2e0e4460184a916f60eec3f88b0106fe2bd446982ff11d6019406581a711fa199c537871514f6258447c80ef087e0ee464a81790316315c08183a10602031c3c9419191ee208429886850f621fb43034057962e2a5430d80568317044462f803a818f0c9c194403b980630644698c0d0222031c47c840d1a4200ea0bccb51033e2d6431e40ef80ca23e42068cfb14d20b3c0bb82170d2e0e4458088f3023223d434a8c1919ce32540d388fd180623ac4768aed0e3217c43418adf0d3e1f743f880ef095203dc5bd837b03ae348431440ef91e6046447a86951832300c53482cf02ee085c34b839111da1c645808aed0d062b7c34f87dd0fe223ac0d388fd00ca032c33380ef14f617c4276842d11f2103467d86d719ce325425480f70c2a2dec51d801711e22d441bd86f703ae34840cb88d3181a04442d480c70ad6317c091cc6118ae064429885a303f21a2c07a85b5024505de03288f90ada019406581a711fa199c47588ed02ee23ac0d388fd11da17c411a88f300ca032c08c814482ef0c2c47841458cce23b407785f109da117c00388f50dae12a44b08615002e18cc31886230c2e18142e384b3126a0ff40bb80010e6a1dfc1d481448233019447c81a711fa046415588eb01ee04be22e898e82330194478801111f101be47683a3055608dc028814506e205e2032c8eb034e046403288f711fa22c447988210e5201c4033c8fd0cde12a409684b680cb069c47e81190cde23ac03281bb017a315c479806f0742019c1808a7100ca001c04881a7031623d469086951832146c6358a69059e2bbc1a58697072223b464a8c03025e01bc62b81a711e6062c47a806700ca001c6908aef14d22c04341869518320e841808a710a3631ac167834b0d2e0e4464a8c0311d6343c688840d05f224842bd887119ca2b7c34082110d3e29ec3ee80a90fe2046c28788e7100628241f081a109522dea0d0cc950b66044452e818c825f009c30987dd03861fc408d850f11ce200c67d820114ba04444be84a916f502f647e84a9025a2022048caef14d22c04341834b11da069456f8a7b042211e2013c5a709460e841808a71093229dc04684a5097e08fc048895d13be1cb4454802704a2100408680fd03f608b405e81a1082204ba032c8f3031623d434a8c190742069c47e81190cde019c53482cf00de2bbc1a58697072223b460188eb1676000c5a185d50fba1fc42548b7b15ea1bbc2b888d31a4215b417f80f719ca17ec0ff80d3025a019443241ff992a31ac28d88030a1a12a45bd85a707420c045388c570236239c504818d14ba04440de8cfb09e506f609b857b06d2213415a8a6509d627ba0c5c3a100ce0c0453881a711fa04643378a69059e01bc577834b0d2e0e444768c95180623cc47582ab0952081c22e827916f6184c1dd8af50db21bbc69080f7027e17ec2fe898f19ca061c62b818b0a1e22cc003871510122c0453d884319f61a0c0d2895312fa0d0c16084f30af60da435382b5142e13420c5cc95055611744758119034e23f403784a901ee263c672806718d6146c53482cf15de0d2c34b839118062dec1dd82070c262bd436c8c570a1e200c2868b4f16762d0c5ac8d2107420c045388053160201ec3418c0d0582239c504818d14ba1e240b08cfb09e5061e47e88211162034c4db8865082a126c10541618af605842af40538556117447e88ed09521bbc33780f7131e339409f84a3094a34845bd8279040e0e841808a71192a300c02886270a9a01fc0758351030e299416081ff11da15ec1b489e7037a062c0298225045e091424d84230d6213420ffccfb09e50286455887b014104660d388fd11e623ac47881ff0dae199c459820d11ea15c411888f703d214c42fd88450b96170c239811909322492118c06700de23b4478807d060202341d0849914ee12fc3b2891f11520ad452d420d83fe069c47e88f111e623ac1068067040e23c2106c8f702021f0a0ffc1ff00ce01bc47681a711fa23cc0ce88ea83ff1c14001419d91e227241038a7704f20c4c386836111ee0ad445887290521063667783bf03fe0de467d844880cf069c4758067046103ae075820d031a10e4142406791e2258403788ed034e23f447988eb042629dc0468705000611740cc88f7104222c439487b100e2083c3f68b070526019c2b88864833309e44788499123e02341d084a3094a2584180834f116a011c1a883550a9a0bbc1208907045a11aa0a1c7a7033a0662084c8f515de23b43418143160227d4388846300a2038411b8108847f29dc03e8866846323f425481d8842723f4459866709521b9c4748a6e82d3) (q (ReplayFast.packedGroup 6 0x79412880d501b60ccc08b4015800a032c00081b511d623cc47e81b70f8200742b288190fe62042000c8fb094e23ac065800111fa009c0ec4001800201740014001800a032c0db88f311d600ac47d845d0746001447881b10366219c4a588fd019606dc47988eb008e000462b87b1116200dc00e86e704d6126c1e585ed08ce093c412827511861bec19383230656027416b81e514aa094405a80a48003011c60d8c03004e2dec478855116a22cec53488eb000a06dc06588fd0366252c0d888fb0032005410b8b4316b229946068c23059e056c1dd818107d62bd436c88d300f22c04433845d02d2339467d8d21192a23cc160802111e223ac00281b7019623f40d981b111f6011c479822900020ac2010caef0d06008462f856b042a343c68882f912421e9c20d873d01f1005622e886711e204540288137046e0054070818503fa012c3fd8559056e0eac0af808109a6164c23781f0808f001447881b1036623ec433845d003205a46728cfb1a4229a41678b3b02b6300c0138b7b077606041f58af50db215445a888fd192a032c0db88f311d6018c2b880af068229ec57780a3181a1ba4175803718ae0b0402e8b01002629e45648c5f0ad608546878d1105f224843d3841b08ae109a01bc8fd10421ec4458872911fe00742ae813a803329a41678b3b02b6300c0138b7b077606041f58af50db223cc47e88fb019623b40cd8b5115da028c60686e905d621fc47584ed0db613342e48a7b0b7e063c02d85f1136a1c641d1800511e206c40d988671a42154464a81b719f6117400c88ed0db613b4311806f0c4a152c00080150aba077200ccb0101b229e4564844b003223cc47e80630451006660d801918c2050c62b88210f6222c439487571002074c16a828b009a09d42f6402b91fa23dc41087b10e5207cc00e4027843e001200ec8fd04461c3a002c00511f5006e52e800d94120804227840d19ca0632002c8eb00ae15940d388fd000a032c33384a914dd00164758057034e00142b288fd0cce12a45374005834e23f402b88f311d6011c33786ef001a23d42b884a90cbe17ec25c801d11e6003447a86951832300c53482cf1676056c0c088eb00ae069c47e8047141e2bbc1a585d50fba1fc4002800309522dec57a88d305fe1dd4635851b100619bc2b2899d01421d1440c85710dde197c2fd84b9102202ac69083a1003633ec013856d169e33940518c0d022219cc1f0884106f20a1c1bb86691a3229f40dc8c5f18ae04b42ed808f009d007647b892b0bb900360d388fd008e19bc02b800511d6159437788d511e60aac06281a700ae011c3ba83010556300c53482cf1676056c0c088eb11fa283c577834b0baa1f741d0866f000a15943778c6b003629ec4798cfb040e11745388279169e05ac36c800d180629a41678b3b02b606044758057034e23f40238a0f15de0d2c2ea87dd00361dd4103816b0db22d3c13c845d19f60c0428d800509460aac1d0866f0aca1bbc46a8c6b14f623cc05088190d2a1d142b88d21149233942548b7b122e267432f80a30bf6303425c86e905d6026c40888030f921ddc05584b701c6072c62b888d11ce0f844208379050e0ddc3348d1914fa06e462f87890fb6014425286270a9a03ac03f8a790d1e2a44547858315120a0401b400d9836233c16b88d3003a0da40358c0d09522dec03b89cd0cbe02dc00687db018633942fd8673005631cc0c38c570291031647b85dd0e5223040ed852716462192023c0c5000a12a447588f3034e23f402b804701820672062c7050005030647988fd103223dc3db820f0bba149c4588565018223dc2b288f30bba149c33a80330f0e20643db820f0e52028406687e50f92136c457867910ea03ea060c8df082a1d3404ac7e70f0d011e023823a80d319dc26d88af04d61f642f9404791d6015c47981a711fa00140b7819c8037001402b81a711fa23cc47580df01da23f447984f70cde006c47b87750aca21b403482ab0b4e025422e8279008e01340628a17144212ac07e80c1124503b647a84a90455037e02b88f311d613dc00281a711fa12a411588f501be23ac4798057034e23f400288f100fa128c254822b11ea0aac2b283a50dea13dc3f18207094a117453b883512b21d2c26d8645047222e441b849911ae15042c0859f00aa0b4416686fb04821cb41248923124a1d9c1fa81630731037e47b85dd0a4e16340ae810b033901a647984a90455006e47e87b702da176a002c8eb11e6069c47e80570aca206447685bf09da1b6c507887f031e17c411381bf13ca04144788129098e05f447a8221000a1c941d280ed046619dc06f80690036080a071c8f3078a110423e406d98d623dc28d88e7100628242278cfb09e606346878d111242079c52e40658e221a2a02bc8f3023223d44758571034e23f403280cb01de015c03688f10dde038c479811911ea1a5460c8c0314d20b3c0bb82170d2e0e440d38065019603bc02b806d0c261f743f888eb11fa23c436b83a111f2103467d8ce7192a0c046908a7109522dec4f98af50122234c2f140e38952031a036c3a111ea23ac2b888fd0cce1b5c046849900da1bbc54c80e30dde04fc47c843f07720c044b28713060e29541f381ee81c712a4063406d893202341d088f511d615c447e86670dae01b424c808d094a0e8447c843f0772) (ReplayFast.packedGroup 6 0xeec53d8c570696067c3f886970c2625f42878af50315007647b8321104214c42dd83670f6622dc47c88fb0aae0f2c0a781cf039a052c0e481c507a5006e00d84a711f5006e0008007003623b400a88f511e623f447d86951832300c53482cf042e1a5c1c8871916022bb43418adf0d3e1f743f888eb0346339c47c85f1000a087c07b8b7b16420dec0eb8d21192a234c0f5401b8a16007447e88f3002a23d447580010ae21b5c002821f14da23ec2ae896100360e8447b8027018e14c445b88f90dde00fc081843f077223c413e81c907b212640d9808d137e270c015c3e90d49009e2e281e8803b23ac4798001002a23d400388fd003a23ec34a8c1914d20b3c10b86970722300c5bd83bb0fe22c8464a8571160231ac36b8005036e33ec53687150ace157453d83a112c2006c26288f718aa031c29888b70a1e1be435f86ef007e23c41bf8499011a24540428af50d5e0154469811b072e009c0bd8654804f23e4673840d0a1a210469081eb06f20a1c1bb86691a3229f450488e718fe32040e880d71016010c577401b91fa00044758b21000a06dc38a83a1060229c436b8a6d0ace33ec25284a307360a6400d849913be0d5418e831b004e10fc1dc80ff040a295c0d48035045a10d2013c8f3002a23d434a8c1914d20b3c0008007042e1a5c1c88c0316f60eec3f888eb11fa1b5c5368b2106020a6424c8005036e1c541d0808d062e315c28784a3094a159c1cd8a71192a2c046728d21004e0004003801511e63484672808d192a29a416782170d2e00140db88eb03c60c2c512809106d21a7c0548172804f0dfc57a811b09e60da448189e6803723ac000800711fa1b5c536855d19f623cc00a88f50d2a306453482cf042e1a5c1c88c0316f60eec3f88b21192a31ac00281b711e2184c1858af501223484469897d05fe303408886630ce6009c64a80670035009e47c8ce703d5007610f8004802b005425388fa802b005400e88f300020d9c4758005036e082401b88f111f2004447d401d803a129c47d401d91f6007400088f3002a0d9c00281b711d629bc2ae802111e200ac47e88210e52009a015c01111f1008647e82ab01ee019c09788f8803b087c002401998d604e200ac8fb094e23ac47e801511f20aac09780f7002223c200ac015000a23f400088eb043e2c8200ac8eb00021b5c47988fd014229a41678015042e1a5c1c881a3000a07140e08c9511660aac62b88f7036e300c22e84a916f60eec00c8301073e09e453685670aba15844e38a71098a19ec43288f10c26254c30f86ef01ee06ec18584b715ea0d0c465813f025e060c690809119f61c7436c8ce512fa0b1428782c1021e13cc2688369056a285a00cc8eb0426000200ac8eb0002001c109400191f6228400c86ef000223d447988eb0ae2032c00a80a10aca1d140018819000a06dc00e821f000900764ce865f0bf618ac30e84b9102220b423a88f3003a135c28988750f2a0dd4424885907690066000805d0005000647588f3002a00040658005036e006410f84750f6e22c43948819025a007424d827900420e144e4402191e212dc11e854300e1006601088eb002a00140db80190002032c47d83a511ee09e422e820711e21bbc4e6865f08ea17ec25c82ab003a180c16b849b12ca017c50b809d0409008610f80048033005447580cb11ee0004002821f0aca06dc39b86d311e615c43a280a1103209e410388f10dde197c23a85fb09720074222809b0936231c28984ff0f920f8c43a84b70dfe161c207401591f600040658005036e23cc47588a1003223d413c845d0556005430180210362047a010c8f10dde03dc2fd85fd08ea061a00ac019000223d41cf845d055609e416b88a1002a2dec64a8c6b000a300c53488eb11ee315c180851b06ae29c4103836911e21bbc69084d508ea03dc04c812f19c9006600083a11142001423a80cb036e23cc4758019116204b4015800300ba13bc41f8845104e00f4033401999f600041d088a1000a11d453482cf1676056c601801516f60eec64a8c6b0302032c47b8c570602146c538801911da2bbc1a58b430baa2bd436c850f10060084001811b00ba239c690856d001a339452e84f3022215ec0de890f03660a82015c8f30e5220844508571004e23c403386ef028e061a013c8b1040e040403880868043315c53482cf1676056c601801516f60eec0c08cfb00322bbc1a585d515ea1b642878b4300020e8447b830114e22584450800508ea325406588f311d6081c4788b4f16b203dc0298d21025e2c0403d8ce50d063034160806d09e6058434c4019800223dc00281b711d60064001805d0615006610388f10615005610f800480030004065801511e21dd425388fa802b23ac00088f3000a06d447e816f11ea032c0db801511f611743a68037054606bc41b86db11da1f0424c801d018206cc2b284a3070a0df41c08387094a00642ff88a9085e08e410c8275049e230c26f8131051627840f2811d04a2035406d80dd121500664758005035e06dc00081b511fa032c0d981b111e605bc00a874b11f6203c1c3838106fa0e143e0801d01821d3401b82a30946126400c88370aca1bd40908541035616041ad859e803300641e382b0803323d447d84a508ba06c40d98713056223d4098845d036a23f413a824f1186137c21289e103c2))) (q (q (ReplayFast.packedGroup 6 0x23dc475801911f2005400888f0803323f447b87b1142a199c42280bd11f5005e47d88fd11d60004254829f16422b4c2b38352800f23ac47686e3116e1ec4410833b0a2e001c321401591fa22dc33085f6801b214c3c2400b88ca19b2004c2530435001600288fa800f0004475875f075d00166358cfb11fa000453482cf11d6001462a84a916f6002c47c8ce70196103421e83b91642199c0038c950e2a2c0410b84a5094629ec690800911e22d441bf832d00222bd460c82a70a1e005c0028c5509522dec53482cf11fa002c0658007042e002419688f911e20044580837f15ea0a9c2878c19011a2d4447580151a42199c38a8a7b00022c8432b84a3094a0a7c1d08ad30ace32542068ce718d633ec38c86dd0df21abc042801901960034000401995da1a0c0eb849f072e13742868c5f0b2e1a2c54885b101d2039c56c80be802f23b457781030d060b4c0d28b590c7a127c1cb84dd0a1a317c420859706f20a1c1bb86691a3229f450488e718fe247404b81ad00ca14ba006c6f911e2023424c88f90772270c1b281c90bda00ac468400991d6005425488fd0016032c47c83b91a4229a41678007042e1a5c1c886670e2a29ec59084a3094a2b4c2b0855d16023254000843d081a339c5bd800518aa31ac67d86ef097603dc25b8021018e23b457785fb0bfe054c3dd8c19180a040c341885f08a60eec0d281ed0d3e294457a8577054e234c548850f00120e5c286884106f20a1c1bb86691a3229f450488e706be025c11287488017005447e88b109522dec0028c5518d633ec0008a69059e23ac690801b1676060400588eb0036000414f88fd11621bbc33784bb01ee034c47685ff088e00342c98002801723c45a8805d07d6126404685511602085c0018af5065a2d0c13c8011020200645ac8a4f19ca23b457680d914ca325438c85150db617c400b8a790e0229ec0db8c0f0a1e247c3748155072e002c3438699070630140c48456803723f44588667017a17ec42286550cbe254c28e40178be21b6c47e83b50e6e005c2b088648033272418883a5011a04f2002c01511fa000447584a9000a0e3c180829f10d62b4c065800311620174506800d11d9005600a88fd11d60064001805d003612a447d401b8cde1bbc47d865f0be200044768447091e23dc47583a1071e0c0441c829f10d629c445c85e904a1006647b88fd000223ac00c84a911f500665698b210ace0d4c14f88fa802b23dc47e88fb000b081c47886ef0cde0e9413c800111d60a7422e82970032000414e88eb000a029c507814d002a23b200cc65f0be217f42fd85ff11da111c4f885930792024c2b284b9117226b44b280890106285c026809f08b1005614b845d015a285c219400d91f60a7c47e85f909de0f2c49e400b98d619cc62f8019001a31cc4908aea800b24bc14a40018002129c47d400191d6005447a88f30036001410f8025003a000436b81b711fa05bc2b8842d11f6084c5368715006a258425284a311f2159c21f800b104214c434281030412126c0e481b311a20f4c130855704ae0c6421888a90bda0e6c3f387e914920ad439f82cb07d209741168060801723cc00a88f50d2a3064002821f16f6300c53482cf0002009421688eb003623f447d8961042623e40db85c1042e1a5c1c883bb0fe22c0438a8a7b094612942b88035120a05bc64a88f718ae067c287800b0d3e03dc1858af5131e2bbc0c5845301ca16ca005c8f3002a23d434a8c19180600940118a69059e2d44005821716020dfc3ee87f10a1e0004216819f16b20f5c475801b11fa05bc64a8026804b007400281b511f6006c47580010dae005447a800511e623f42b8803111d6006c00a88f511e623f40b78c9511f6007400086d70d2a306400281b7180629a4167802511da2bb40d1827309da17c438c821f061618545bd851514762d4445f832d0df21bdc57a8a7b0fe205144698b0105fe1a0c0eb81110316048c01d403191ee0c840648193104214c445b88f909d215742ab814f077217ec0cb810311c207241e9402591e6005447a88eb0ae2006c47e816f192a23ec00e80010dae1a5460c8005036e300c53482cf043e25841098b7b14da1c5401a88f90aba29ec2b6843f033e085c34b83910d3e0eec57a87f111a60bfc012874307fa12dc45781790c2a062c37c8c570a621ec445b81030d0a2854264849b039a11cc0e481b30ffe044c45486a5056a0fa4338839c804b23cc00a88f5000a087c475801b11fa23ec0008213036e1c542b880350dae29b42b389610946007401288f3002a23d434a8c19000a087c5bd8c0314d20b3c475801b11fa23ec000821311f215b410b869707220eec3f881b70e2a29ec0cf869f15ea234c17f8571006a221c22b8b01006205bc64a86d709da17c438c830b1476075c0c58c57104214c40fc868501ea24dc26c84cb105e03cc51b85ab0961009647d88f9087e07240e081c5036606c43ff88d102a222a41248a4902ce02ec19283e907ce0f94012827f01021dac1d480cf0a22036c06e8124806b23f41dc889b0a0623e2013cb7b02f2062a00ec01d094e23ea00ec8f1003623ac0008005036e23cc47e801d11f623ac47988f111fa005447a801b0002075447c86ef02de32543558a69059e2d3c0058695183200140db8c03043e13544b08b7b0e2a08244768aef0b82) (ReplayFast.packedGroup 6 0x1b6c0208c050db2143c38c8aed1a4223ec478855116a21b0467d80491602049c160880516222824227802f0f4e00442548ce516f614542ad8a7b1242022a007c93d0005002e47688f71356138431f84830a922202000c00918aa001c53482cf1676060447e80cb11ee22c400287b10e820fac0ad800d04e62d0c3f083ed11d623b42f887270db6010460286d90a1e2d445ac85bf000223ec14f8d2111e215443608cfb11ea306c10e82a505c611741d1804911a62aec06c888d161a24a462f800b10862114413800f11d623f44228843104e23b42f886db0cee136c4d584e10c7e183c00f8ce5192a156a007c4150d8a126c11981af061d002e47685f111d61b6c47888fd11ee22c400083b5092606dc33a860b001609fc4c98941104e26d42bc87210afe1742006c8fb000e23f4065800911ee22c400287b10e8223c42a88b5111d61c9c59d800114d2262c006821d054a100454a800f000e032c47588fd000a002447b87b111621c9c47d8001001a0a9454a874111e208742008c5514d20b3c59d818107d6262c5bd8af502b60fb437e850f11ea0e8c22e8c1b14ee111c14f855116a21b041e588430b2617e44f881411602085c2518b4316b229945938717100a00540db84db002623dc53488eb12e624a439e82d91042083c3418373038e2bbc4a086db02b2174c20f401398be2c4400d8c95070a205c1c38013036e0b642f280688027004c4d9873d0d0600645774015800a002447b86c118aa001c53482cf1676060447e80cb11621ec43a083eb0002262c5bd8af502b60fb400686fd0a1e306c478855116a223ec14f83cb0bf2085c5a18b5914ca2c9c47a8717100a111c2518b010b26050447588451086209c22e89f10e4e0a9454a83a3043a12946908415075a197c2f5849b14f61be45778109061e1cf42f68973118609d462f810d05162c4400d805905ba32544fa8385070e1c0c12680db0f4e33940b8400f876a148424981b70256247c093801712e6001400488f718aa001c53482cf1676060447e80cb11621ec43a083eb0002262c5bd8af5183623c42a88b5111f606dc10e82a5080204ac0938b2711ea1c5c4758c5f002a306c0048c55000e29a41678b3b030223f406588f7116200143d8874107d600044c58b7b15ea23c42a88b5111f606dc10e82a5080204ac0938b2711ea1c5c3608b1102b60fb437e850f100a19dc33a88eb102e159400789b311ee1ec410780330129003e47a88fd11621ec43a088f111f629dc1c3801d0282003a00ec8fb09460e140094015802a1ca441081f2802f2c0447e8005000e032c47b88b10f62148446288c916f61d04478855116a223ac3938b3b14d229e439e80b1002d00660ac815703be04ca009c1b711fa22c43d887410d821e9c595844f092223d41d188fb08ba0a9414f88f1094a3484187860b045a01d41248275049a0a2c67282dd093900360038a69059e2cec0c088fd0196002447b88b1000a1ec43a083eb02b600044c58b7b15ea0fb447d8447053e23c42a88b5118aa23ac00683cb108621142fc8827042e000c5a1859316b217fc53287010a1e00740048c55000e29a41678b3b030223f406588f7116200143d8874107d600044c58b7b15ea056c1f688f10aa22d4447d829f001a0f2c2fc821716862d6453287010a1e111c00184a30b2617fc22e8b01108a210c25288eb0e4e19dc26d8029008a13ec64a8c05181a0b0400d8c5f032a29e400c8a7b00260fe40838a91151e27d434087110ef603a407382810c7e09440ba826f067202e200ec415075a17ac53d801314f2303c0aa801d0ae200da00ecc05032a317c00d8c95102e00a411e89890fd6091a00dc8f70d820e8c69088fb11fa22c43d8874111e233ec04680110e1a16e4672888115e6156a006c00714d20b3c59d818111fa032c00488f7116200143d8874107d600044c58b7b15ea23ec478855116a223ac3938c55076a148424981b70cea19dc46488c5123e00a40398c05001a2c040938c0d0582005462f819514f2006453d83f90e22005a00ccb7b14d223ac28a80b315de1924341873c802f000c0658b3b14d223ac00983f9057227d4340859904a221a42e7887701e2192a00ac005001223dc3608c55000e29a41678b3b030223f406588b10f621d041f5815b0002262c5bd8af507da301436c850f11f623c40068003192a111c14f84a51a4233ec47580110fda339425188810ab609846878d1108260b8420b81651309003647d829f022a08dc09a84e501a1002647d8009000e000c006805c8013000400a80090ace0a52004c00d001223b425488eb0db61cdc0db8198802b23ac004800d11da12a436d8837036e0662004c00d11e200040048a7700fa22a403e8a9c801b001c065800511fa23ac25481d8800f23ec4758005002e23f447b87b10d0a22dc00382610fda2202003c0170952001447e88f7002a003447685f1000e1b7437c87b1142a23ac56985670cce1c54000829f0946129400c88f9087a0f2c4788685116e14c449c840b080e10241d0808d0fda1abc3fc8a0b04a20b1c06d8116801b001447e801711ee1ec450a88eb00020a7c00c88f9087a0f2c00a88f10d0a22dc298810305a6006c00e87ed1102282c00682610bae00e453b802c803b23dc45b88eb0a621ec400083af132e1d743ac87e70fd213e200dc005002e)) (q (ReplayFast.packedGroup 3 0x32c47588fd000a002447b87b111621c9c00688ed0b7e1b6c2f8800110862114413800b0496136c2db81f7082a1fac1348881109e2702000c00918aa001c5348b3b11fa032c47b88b1000a1ec43a0800d04e62d0c47588ed0be21c9c36d8041180a2d445ac88fb11e215441da8493036e247c0008c5f000623b447d88f7000e2cec534804901b2049c606819514f212a45bd40039832000c46d835d09522b9c5bd89328003002447b88fd000a1ec400380cb11620ed400788eb001223dc47e80050f6219d400086770052325462a800714d20b3c59d8181019622c43a083eb02b600341398b430fc20fb447685f10e4e) (ReplayFast.packedGroup 0 0x2129c47d4001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400044000000000080080000000000008000080088000000020000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400044000000000080080000000000008000080088000000020000090000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400044000000000080080000000000008000080088000000020000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 87, 91, 103, 123, 175, 187, 230, 234, 250] 0x400044000000000080080000000000008000080088000000020000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
