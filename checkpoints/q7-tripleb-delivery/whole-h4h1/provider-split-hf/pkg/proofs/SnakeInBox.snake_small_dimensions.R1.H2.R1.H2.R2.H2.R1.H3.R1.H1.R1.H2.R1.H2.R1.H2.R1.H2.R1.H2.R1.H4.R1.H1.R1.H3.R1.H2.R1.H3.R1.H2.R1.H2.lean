import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642a849) (leaf 0xb4561234))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x20220438841) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431823) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1aa2644a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec5582b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4888f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3384f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde13c1780f)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762744d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1dc33857) (leaf 0x13583a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2dc59837)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623c45883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2402803004003004)) (.fork (leaf 0x16629451883) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xea19431845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee1cc33863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfe17c2b81f) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16224447889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1941a825)) (.fork (leaf 0x15e2b45588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c678c7)) (leaf 0x1822c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2d452895)) (.fork (leaf 0xf617c2d81b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ca38c52865)) (.fork (leaf 0x15224444809) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x6604c)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x115195) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2b45288d) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e27c4780f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a453889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744d81d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43a859) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x17e2ec578ab)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6388f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c631461883)) (.fork (leaf 0xea1a432845) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13625449883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc31833) (leaf 0x131832))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1722d41c835)) (.fork (leaf 0x1762bc558a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021f43a83d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3cc728e3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62ec598a3)) (.fork (leaf 0xba16c2581b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14624c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61b43584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b45288d) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1541a815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17626c4581b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23646a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21742d81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11620c05803)) (.fork (leaf 0x1c62cc51883) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca19431825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e638c69873)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc4782f) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842f851) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16228448889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d234464889)) (.fork (leaf 0xe21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4d81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x104a07) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea39462865)) (.fork (leaf 0x1922a444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x72064)) (.fork (leaf 0x1822844f821) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31823) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ea1d439865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2d81f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1a233c48851)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3b47586b)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca1d436865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d89d)) (.fork (leaf 0xce19431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16626c49883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61ec39833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xda19426845)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d63346584b)) (.fork (leaf 0xf21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e470881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb255d2b8)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf61742d853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e63ac71863)) (.fork (leaf 0x14622c41803) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61b435863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619431823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xba16c2684b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d638c5586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc35867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19626c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16629c51883) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xca18c22825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc588af) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762cc5589b)) (.fork (leaf 0x10aa13) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16224446889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233448851)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde19c17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4d88f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1da3ac668cb)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2d44a835)) (.fork (leaf 0xf616c2981b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3b472865)) (.fork (leaf 0x15226444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ec35863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x6a054)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0x133836))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2f45688d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822e45a839)) (.fork (leaf 0xbe16c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0x1de1bc3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e434859) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c4784f)) (.fork (leaf 0x10316d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c631c61883)) (.fork (leaf 0xd219422825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10c145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22844c889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1de33c5788f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1e23bc758af)) (.fork (leaf 0x13625c49883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5588b) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21a433849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4781f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb155b2b4)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16a2cc52895)) (.fork (leaf 0xf617c2d853) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da39471865)) (.fork (leaf 0x18628c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x5b036)) (.fork (leaf 0x14227c4e891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61ac33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbe15c0f817)) (.fork (leaf 0x15229c52889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c23827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x10d19b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742d855) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023045f8b1)) (.fork (leaf 0xda1a432825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644a889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc39867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842c851) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3946686d)) (.fork (leaf 0x1a22c448889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762b45582b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f81f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021f43d86d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2e45b837)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x14e29451883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda19431825) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c69857)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd219c32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f22e45a839)) (.fork (leaf 0xbe15c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c434851) (leaf 0x130830))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da394668c5)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba1542681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0x10f18d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b432825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc31833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x20238460881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043e841) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb355f2bc)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc59833)) (.fork (leaf 0xf617c2e85b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12622c41803) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619431843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de33c5786f)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d857) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e27c4888f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1161a5) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16e2cc53837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15623c45883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be344678cb)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629451883) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca1d432863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e27c4b817) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d432835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023c440871)) (.fork (leaf 0x17e2c45788f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1be17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a224447889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e234466891)) (.fork (leaf 0xf61d439863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c6785f)) (.fork (leaf 0xf61cc3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1a233c668cb)) (leaf 0x1e22c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xb614c2581b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19224444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x6704e)) (.fork (leaf 0x1c22844f899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61cc33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2644b893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2f4568a5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f22e45b839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x120810))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622a452889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43a839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1de3ac578ab)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2681d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744888d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de37c6784f)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1d434865) (leaf 0x12689c))) (.fork (.fork (leaf 0x105145) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16625449883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e635469853)) (.fork (leaf 0x1e61ec39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21e434867) (leaf 0x129822))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb0d5a2b2)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe16c2984b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d2394718a5)) (.fork (leaf 0x18624c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x5702e)) (.fork (leaf 0x14227c4e899) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2c45688d) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822e45b839)) (.fork (leaf 0xc217c2b81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e23c4580f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc53827) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1622bc568ab)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xba16c2a84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43284d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1a432845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0x134838))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f821) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da394668ad)) (.fork (leaf 0x1a228448889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x10ea1b)) (.fork (leaf 0x17e2844f88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x116a2b)) (.fork (leaf 0x1021f43d875) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11e23445883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x79072)) (.fork (leaf 0x1c22844f821) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea1b432863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc2a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11018f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c436869) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ba354668c5)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1b432845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e2744d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a626c49883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61cc31853) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1942a845)) (.fork (leaf 0x1d62bc5588b) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e460881)) (.fork (leaf 0x17e27c4781f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d639471863)) (.fork (leaf 0x2022043f841) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb2d5e2ba)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62dc59893)) (.fork (leaf 0xf61742d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x18622c41803) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da374668cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x4f01e)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1131ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3746a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2d81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e27c4788b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17627c4d88b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a899)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1962ac45883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3446784f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629c51883) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca19431845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1942a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c45782f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842f859) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a224446889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be2844f89b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10317b) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1de3ac678cb)) (leaf 0x1822c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea2f45a835)) (.fork (leaf 0xf616c2581b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da39462865)) (.fork (leaf 0x19226444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6d05a)) (.fork (leaf 0x14227c48821) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1b23542c855)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c61847)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e434839) (leaf 0x13683c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x10616d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1a432825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10813f) (leaf 0x1e23bc678af)) (.fork (leaf 0x16625c49883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a433829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc7c881)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb1d5c2b6)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2e45a835)) (.fork (leaf 0xbe16c2981b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea39471865)) (.fork (leaf 0x13224444809) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x12b826))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5d03a)) (.fork (leaf 0x14227c4e821) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x10e195) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2c45688d) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2d857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622a453889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1aa33462845)) (.fork (leaf 0xde19c31827) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11419b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x106a0b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1da3ac568ab)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0xba16c2a81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2744688b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c4784f)) (.fork (leaf 0x1da1b43284d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19631461883)) (.fork (leaf 0x1ca1b434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc39857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842c821) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3945686d)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62b45588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21a433849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f81f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021f43d85d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da3ac728e3)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19623445883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x15629451883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1b432863) (leaf 0x12589a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21d432835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224447889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233464851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b232463889)) (.fork (leaf 0xe21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19e2444788b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b452825) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde19c27847)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d633c6584b)) (.fork (leaf 0xf61bc3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043c841) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11a804)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26d41684513822a045c167450f8b7e027c11744cf8b7e1602258c93d162512b658a899104f62652255c37706e60b2a24ac341068e0b3a242cfb91f910e561ca8e0e88e30e54706446f872a382a236c3951c1111ae1ca8e0686170c2c69444698616349a233c30b1a4911961858d2288bf0c2c690430d861a346a22dc30d1a31115e1868d1688930c3468a443b861a344a187c30f19fd10d61878cfc88630c3c67d442d861e33e2213c30f19ed10460058cee881f0e5c64c440d872e325a204c3971929101e1cb8c928807065c63b437b86f6319a1ffc37b18c90e1e1c38c5887330e1c62b431598920e6418a8c3a87fb0e6461b43f996021d021f3cb010d190ab657f82ac87c710d458b42a98552234c58c43d195921a2c40c43cf8142117408343cb92e62c5c2288418878f2c2c3e18bb50f810f0e1c182ca876f2c4c2a083b5858e0cca1d6c7c70e6e1e7a03bc07705950e5670180011c0906d60da8b0a86db2c4c021833b00b6042a1b3c107005a0432192ca0114060b32189cb110632015c190430f99e60b5c67a430d9a1e34440b8430b9a3a0b6c68f410199be33745ae8cb281f303e4664400b80163364664830b00160d5c1cb8cd90202322464c8cab00160e5c0cb8cd90202336c65f8cc11966329c64b83ad190d0c2e64e8b5b193d04066648c7f169e3202005c3b502020e5c64d8357191a0e5463e837b18da0c3c1868313064a0d9c185800b1f8e3f145fe400b8016302a185c30b18310d9e1b38c22864b0c94618431386263102186c30d18a10c3e1b68c5e82030e5c1ab819706f60e1c6578cb1193a327c64c8c89191631fc63c8c6718b2040418a830f187230ec61a8c290336309a080cc49188604021dac39706ae065c6618cc519660e846558c9919160eb663b8c6f168e31c21d0ccb3193a2d5c64f4399873230941698c2687330c3c6144397991e0b646484357832e0e5463d4197872e0e641ab8315061e312c6268c45187230ec61a8c29032e309a1ccc38718b50e5e1bd8c68872b0e541c3836d18b90e561bd8c6a870f314c0018c5486f7318416a8c6286db0c341ab8c4e861b0c4c1868c3e86270c941898c2e864b0d9c1928c2086cf0d9c1b68fc51f862fea1b6c00b18110d9e1858c1686af0c3418a8c3c861b0c4c1868c2c86270c941898c1e864b0c941ab8fc31f822fe21abc00b180d0c961858c14862b0c341878c2a861b0c4c1868c1c86270c4c18a8fc11f7e2fda18ac00b18090c4e1858c12861f0c3460d830f06263ef47dd8bf28627002c600430f8616303a186c30d061e3efc7de8bf4861f002c601430d98220c2e5818c0c80172bfc5ff400980122ea4005430780122e9c00542e780122e9400542e180122e8c00542dd80122e6c005400780122dd40054005800a2cdc00342db800a2cd400342d9800a2ccc0034003800a2cc4003400180022cbc00142d780022cb400142d580022cac00142d380022ca400142d1960a2c0459142cf96062bfc59042cd96022c1458f42cb95fe2c0c58e42b795e6002a15acaf100150ac6574800a855f2b94005429995c6002a14aca9300150a46548800a851f2a3c005428d951a002a145ca8b00150a264f8800a850b27b4005428391d6001a140c8e9000d09fe473800684fb2394003427b91c6001a13cc8e1000d09de46f800684eb2374003425d9176000a12cc8b70005095645a800284a722c4001424f915e000a114c8ad001508863ad8006843b1d6400342078eae001a100c755000d07fe3a9800683f71d3c00341f98e52000a0fbc727000507d6390800283e71c7400141f18d6e001a0f6c6b5000d07ae358800683d31abc00341e78cfa000a0f2c67b0005074e339800283a319c400141c18cda001a0d6c667000d069e3328006834b189400141a18c46000a0cdc61d0005065e30d8002832b001c30c80048327001c30b80048317001c30a80048313001c3098004830f001c3088004830b001c30780048307000c30680008303000c305800082ff000c304800082fb000c303800082f7000c302800082f3000c301800082ef0024300800a82eb00242ff800a82e700242fe800a82df00242fd800a82b717d400441598bde00220abc5ed001105562f58008828f175c00441458ba200220a1c55d001105062378008827f11ac004413d88d2002209dc2dd000904e616d8004826f0b64002413585ae0012099c2d5000903fe169800481f70b4400240db859e001206cc2cd0009035e165800481ab0a4400040bd850a002205dc283001102e613f8008816f09f400440b584f60022059c18b000902c60c48004815f061c00240ad830a0012055c183000902a60c08004814f05fc00240a382f6001203bc145000101d60a0800080e704dc0004071817a0012036c0bb000901ae05c800480d302dc002406781660012032c0b10009018e057800480c302b4002405f8156001202ec06d0009016e035800480b301a4002405780ce001202ac0650009011e0318004807f0184002402f80be0012016c05d000900ae02d8004805300bc0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1d6e4b4896d0a97152c58d470796320a8427184c68c5303cc59c80ee8b172c6415285950985104655a89691629103611e8236880723dc318891688031d9c3b782cc84e72c3c13988a316150e862c58b1a872f054c3514359880226dc58a433986722c4a1abc77d0efe0b32187c5510e0d0c36169862886171dec3b982cc82a7054c5844197962223bc52c891e81f3042c5a6811081ef29644fd871081a739dc1ac8e7880171d6c3b6830b061a0dec686830f081a100c005819706ae0e5c6778cdd19e232741d080f7193a33740698c6e81ef31dc64580f9193a337463f80f681f332646438c97195a32fc07c8cd48807100c6538411020232ea206c4110202103465f8cd7001633c23b6c74b1a6d1d6e69c8d48886b1d2c69a437b886a1d6c2048cd706f61034660475b99da10246688cc919d6337c5af8cdc88130dec65e8cbb07420e1e18a8ca286f70c542018ca8862b10243ad876d06f60e1c3ac83148edb1d3463a475b814a32123accc4300a231123abcdf5000e37da3aace2f000a38c23a9ce3d0ea638f471f82f1162d1d4e58887531c7a2c5c17e8e3e8ea72c4c4798e3e8ea33bf42318efa8c3f2c2430f8b191eba29bc7af461f9eba14bc7af45998b323e242ce8f868b332c6430f8f890b323e1a30fc61f16351d3e7d483071f55103e7d880091f6510362018cad081e02941ab8c88880710343a7874d08051d3e0528c868e9b31bc0468c708e9734ac58787811a591d0671182c91c41029663f80a519011cfe463891e8e5f273c4e68b268e530004174829b05251c9e5278be714911c964a882d08e471af431686288e433d042768f4283832c2c3de81fb03820b4238fcb1914422f7c511471d931e2c520fdcb0b0d3e07ec3de436986d20d7c16746af8b8e1abc38dc6ad01320b3a357c1650d5d1c667638ec907d6272458a471796362abc5f58ab687870dfc1e1471580be018c107471380e201a4107471194922f4c52845998b321c362ce8b188b0f161c58d47099626125416780430bb1036e1ea80db07b51c1e16384d08e0b27dc4fc82cc8e071e6c584470191de2c5c2198b108dff2c4c22e86f980960cca2cecac70b3a2c6a379c70d05a1148e588823d047e090c167835b0a462c92378c1d503ae0b2a373cb1106420c4c58c84cb098604e437346eb8a2600dc07646e7815a0b3a372c0d9059d1b8e5928267047a08d236ec0ef11022c22368c513059e00dc07a46c982d608ba291cb110a460d7419046bb83ae01e235cc23f03aa052c10a405391f623f4166405180a6014458546b789c6139416744978932125c16546b592be259416846b393222c52358ca1d16311abe11f82368d5b08bc11a80a70d57090416746a994c2296c5328b19054a0c62353c9c513960b42352ca5911ea2922351c20f1686084a297c52f14c62c4234fc7b916151a661638b128d2f0afc271865589b62d9426a405380a619545894695857e0fd41eb424d9b5609346d6468d8fd21f9c593467d961e1d9440488688ceb2c3c44086748c3f3e1c7c4861f15962c5205bc541016d17a658788810bd119ee587889b100221b233cc88110d119de47a8a01149119d6587875f0d7e227c4354337866e2c4a339cd631aed19c66d582451b5902de163833e816b02d405b820a8cdb266458a461388a22c5a0dfcad70c2506e658581bf16ca06e2335c601123119a63b286678e661caa332cf7105c23dca1f5cec707d63b22331c2d1118e2662330c36f0b09197e56b8adb0c0119765a5810a883b2c5c20e8b910831196e74d8eae8cb31d8c53e88ef1495195e78382dd1e11194e53e8a528c973e4c3254651962e0e0420c42e785ce3e72325c2e71f350e961d28b148b17162c5b685808c872c24440864a85570aac321464b8ed607fa321c8d1163107fe584879b03fe1e6231fc76b149d18f635d867e8837106c58b463b8b3607642c3463388fa2c62315c59b0b0d0e961d18b7b0749189e53e8a4a8c4b1f243e68b268a430b8429046239e82139c7a145218a42137c29c855e8c432c243d187ab0f35187e7c385a91f1118764a08bb5127d186e588891717c62452173cf9705ce3e6230ccb950841185e53088ef0ed6292a30ac80b10120b32302c9770c09184e56d8b268c23201c40282cc8c1f2e4c20d460d8ec62c3c440889f0d7e21aa305c76b149d18260f282cc8bd31d7c2f446078ec6294a302c975059906fe0df8b0a8c07106458b4601928a251c59345ff883a2c5a2fecb090f322f2c3cb45fb898e2dec26445ed963607642f645f7962e27444ec8b1506ea106a123cdab048e36b22fac36b084117c64668ac3143917be587876b10dd14a62948b148bdb165c2c445eb89ae2e0426c45e9900221ba2f3ca610ec629f42f2c8ef14951766589833b16fe0cda19dc33b1625175e4008b1a8bab0b9c2ec415382a61cfc58c45d1961222043b585d08ba7161458d45d1961218dc53087988b5f2c6426184cb015a138c16745a5961605b42a181b48b432c2431a87cb0f41164616b87f90e621caa2bec16d09a115ee58d87f915922ac22bac7e10fce14622b7c3e907ca0b3a0dcc1b9161515a6444888d164d15865648acd073d15764a4894305a1156e58886351292246a2acc4770b19155e243854b8b7a160228cc9b10a3114d658b8433083614ce1c5838d059514a625689950a33)) (q (ReplayFast.packedGroup 6 0x35ba21acccd08750c5621a8315194910d66508cb8881f3e8420743fd9f423e92063c0c71ab1002e063800b1ab50dee1fe8d42818f247c21a846908b6031c1bd8d0a923f0ff46a3491d87fa3512207cfa3081d0b9e7ca82e68b333e142cc491b9f061662419cf81106524667bf88328c3f3d6c30f49179eb2187a391cf570e451d467aa87228dcb3d4c37244719df211c2237cef708dd195e77a86570ea23c0232bc6571e191ee673287558e82393a233ce1f08cd119670e846488af386c22b47539c2e11223a0c46b0ea61d5470a87411c491d563aa8e328ea71d4c72043959bca0e52216cde30859101e6f084068eaf37741ff446b922a11ac3ab8ddb0f7237aa3abc7571bf124566e2890f9b5e24366cc89099b061d666ba874f9ac21d2e6a7845f884e34f221dcce30731109e3a6874b08be10ec6828ce1084d1d2e3a58d2e8e9b332c332cca11969029661a80a4890b30cc052440f890a103c3a78fae881f103c7db4485890a19943a78fac8ccb103c7da461f8cca3dbc30f8f648ccb19947bc47238e463db430f8f628e4719947bb46e58dca3dac30f8f608dcb19947ba447188e21d4478244718cae3c42237c46f0ea23c0a237c6571e1d11b623687511dfd11b632b8f0a88cf119c23687411c5911b63aa8e3a88cf1d4c724446588ca119c3a08e2a88cf1d5471c44658ea6391a22bc45708ca1d0471444658eaa38da22bc7531c89112622484570e82389a22bc7551c6911263a98e42872b0e5422487b91be511263ab8e00885b11c421687b91be110b63ab8dfe880f11bc20387b91bdd101e3ab8dfc87ff11b41ff87b91bd90ffe3ab8dfa87fb0ff423380c71a12115a1fec74b1a650e661cc8465089210b468343998e9634c2052c407014a1d341ff839907fa1d62190cef107c63bba149c00116220c8418986e505251aee2008053059a192439144118b2e16ac2d3841082cf0b5404d86ba82930b5c0c781670291241e7638ec90e321eca401c42f10051a062178b151586200a33fc2d50d0219fa3c8cb17070a11443c2407985aa01fc03c45e594c21792265cac516322b345648791099524162dd87a892071c9c52785531625240616a80c1013601e247fc2d30e451a6653f8a7d0d32136a333c2d70ccd23e616a86ba91d70b744df89f28c7b0b54040837100f1108658b89e3018a1082004c00915e917e616a863c875b0eb458445578aae2c6a2a3c3db17020f72229c5470012114c2f085f887b3018403683d88b130f7c5a683d88b0b2c6c2c48b950b09197632e810e8bf717ec58c461d8c3a2c4a435c86b161d02fe16c80be8f7b1ef458547c38f862c2a2c0c58116351efe3df8b0a8f831f0458547a18f422c221cfc39f162922f600088bc91d30b8454a48e7943e2c62472c937162517ce18385f28847108c58b48e388422c5a20fc41f162d21b64368b0e90d321a458748e1932e2c5246fc99316292376000829291b3265458a466f800619ba469c2dd13e5234648f8b109177247458848b992822c4a45bc93f162522d649d8b128987130c58c48b385ae05221cec39d16290e8e1d18b14874f0e9c58a447385ba11ca458c2d500f10c6618c8b1080630b4c01841bb83762c2a18bc31716210b7e00282de915f132c58c44c7898e2c62262c4c5163113262648b18831b0b6c0c6455f85c2157a0dbc1b7161501be001806e8e570b5c3954287800e0a1a19ac335162522b61908b10863f0c7c588431b86362c42455ca211631229e5118b188f3b1e74584479f8f3e2c223ccc7991611228e5128b18912f245c588488f860e2bba442c91b16210cf619e8b1286670ccc5894871956e2c6a437caaf163521864378b0e90b3286c58c485395722c6a428cab51635213e5588b1a8b07160c58d484d85aa19fa31cc871161d13be4358b0e89d3219c5874431801217e2204c4e909de2c921c3cb1914d61674358403980722c4431c8b08818f10c40638ce719be337408e40cd819a2c5a063c84d0812031c1c38cb91942101c052874d07fe0e643ac83fd18662cec61a484d881232cc65b8387018f32740638c9e85ff2c3c4348bd110d90bde17b82ff0595212e2e3816d061d212606880cf0595211e21c85fe908b1fac28c483f84d60124083483d9aba1f3c6af43a986d615bc1d445f18be22c6241dc481059520e64df89c7164d20de02d82ce906b293c5f28a468eb31d6462345998b323e32419c5991f1510262048cd28e9b1d3463940a5814a320a291c241047e2c4416782a10a460c823bcc2ed05e20b8c3bc8a4690630284135822e905b2c5446689d31321209648c8b1090473d9c2a98f68903f08445b08214901f153429d8b2490072c54219843916221fee46689988ff339dc1a48e788fef36ac4238dac8fd33b1c4db8ec88fcf0d9c16747e196220c6407f831a8f772c5c255842f08411906585889f0c821f0a3dccde904e6379a3dbcdb91b7636ac6d68d9f16e6365a3dace77129639e23d9c9c1164d106658b841916aa108a3d8cb1b147a2ac218ec31d16211eb656f82c309b51eae44f88668f530b1c26d47a382da13623cdcb110f2f0c8459c831c8f230a9458a478f94b61c9a39fc55d0e7e0b420dec1bd16151e261b5841e8f0b107c5c284188e132c4c17184550e111e0653e8053148d1de653e8b128edb2c6415285a709851d9e4d989af164d) (ReplayFast.packedGroup 6 0x15542a18a5087cb0afc1f285889683337c08e8cdc967707440cd82cc96730b1c22683de952b2a5458b4b3796362b744284b3595ba17241ef4b33976e19b201ec033007a00c234dc5430a3d17e634d85f8966329f45854a6d94da2762531cb1114c620924ecc52f1631275614e89d484f3209413c889693ab0b0c46e443f93aa276421f8b1093ab275458a4b2f8d1a19ba049c6b70bd501ee049807a965b2c5c17c8b2b889a1062594cb0b0f8e1d1c1e34ab59622157455a4b2382e20f1a45dc8bb11a10d3e1a782ce964316f42c643ad96121f1c39b83ad175e1e82004cad900112c7e3e382d0963b22fc45e4b0d9e6a3d12583cd5d039a357a1ccc16309ca17aa18ac83d1a9a11aa080c31502020e6225bc4b709b1121601c863701d50296242803901492c1674087e59caa39aa1eccd5d0fca357a1e8c88b07a1011e07780eb07b2011c1674b0381de011c07543a5962a021c1f483a487f73b1c1fd8ec8949b2c4c4a48a4c9603171c16383d517320f8257fc5cb0b7a214257ec4d516fe136257dcf251e692be6050810695ef29845844251810a094440f4af59aba1f746af4af39b023622578c5970b192bbe4a48a548e5b10043964aed94022b92353cec70d4e3b220f4c1f103d2236253cc12d059d002653c800895d729845244ae98cda07ac3594ae7858a1342572c8c111792b8e2aa8b0a95c30bec17a82ca95bf025405f48b5962622d45f084b08cb3298432c4acf9aba1f546af4acd808206da565ce110556384a563ceef08823bc2560ce110552384a53fc4e114fd2ade4668a268e5b1cb43954ab585a21cfc46388bb975e22ea0cbcb11119a065a559c685059904c666f8cdd025604c41674ab18e560b322afc2c50ca9072e0e5855e955f3afc76a407b80f622c2553ce11054e384a54ac42f0835069e3cc81a70f3d2a4e52b8a5f164d2a462008a48951f29ac2ad4a4d949a2c4a546cbc50e052a2e7948f391e912a2622a841886b30d641674a879ece15547b44a7f89be2c92421c84305a1299e58b841f1712106a3b0c75d0ec20b32532cd891b3d29365268be114c92956588863514a92996589864514fa12c252aca61110b20945ed8884949b2c4c3228a7d116928ee31882cc946f137c29e84d884031ac410088a294632c4452c88cd035b225c0d688d08cc72c5429485190d12198a516c51905a2231c4704a2b8b36160a510cb110c6e29ac44b49578d3a21321c3cb19119a1cf41c3470d910228822d5c5ab0e1925562e3816d1061254e4ab8953164d217658a8ad31059215606480cb05950a9e15482a716291c96392885710b62552392c85510b6217442b8725164d25564aa82d0945308cc5b18234944b032406589a494470b343b8830c8e77078c0f08994851f1cec51a8858851b0a341478a4a94431d7c4394a1f962a0a8c1f283a6943b202c5048a050c2918ee58d85bf0c75286e2748bcd10d928660ef81dd132918be317830c942308fc0b082388ee31dd43b882cc941f1144062842484eb2c2c53b87cd0f79070647288b504ea0702504c7690eca0b32502c631061927ee23d84790595124e5028493163527ce1198695047e0b3a4f8c9f50b760e824f7c169116516a61c180c90b5127b63bb8a7d148d27ae18d8b79063d27a612080990465279e3b2866684fb229c13e86b093cb230c45e49e38ed621ca39fc73f16211a4e16586f1029119fe349867e891b123423a84871632276e562884e8b4b2c2c4e485a4847308dc5a882388b3b166c2ce884e93af1dac52d8a5290770bb4065899688ff11fc41d49c984ca09b459249bb858a237231dc63b163526e60f181e1059526ae13984e8934b124424782ca9347022c1cf48f98ed6298439345a9813e01fc47c459d8b3a16a458c478f8ed61e3a4cccb1b158627d44274997806a064401844418882274c58a499586020c0c165499381162c524c8c9fd13fe0b324c7c9fd119f236c45e42a98552233c588498b9daa3b5c1f58ebb1d3a3a9a4afcb0f0ebe21ec430434992be0d24588497d8b8e05ac268497b810e03ba4b9cf231e6d11b678b8ef308d924567668ede921f3a8c75e490d9d463ada484ce7d1d2522367288e668eaf394473647538eae1d4a3dccdb11b8d1d666d88dcc8eab1b8c6cd474f9b0a366a3a6cd851b411a463488d768e8334fc6ab4427884e3542235cd3f1aa111261ff87b91cfd0ffe1ff87551cd10ffe3a083ff089211ac70c47418e82394a1ffc74d07fe24546ef474d8e96243c6e4474b8dd624346d946eb8dc624246ce46e38dc61d646c346e38d221d3c6bc458f96da164c2c786e28d23117c3a58d6488bf109c22f8d52884f10ec2138d408d1f007400d80c50dd519a65878775113e1b1c433466585ae27fc4048668860f223418389cf14e22b44577461f93d61a422e7ca89150d10d6575868e8567173c1594315862a10d21ccc315199a0e643a68ce488770c5421d8665199d166630f8598922f245c2cc491b8c3e246a4b2c9171235258e79f8f4e92c33cf47a7495d9e7e3d324adcf3d1e99254678e8f2e929b3c74796494b9dd611c24a0cec51db524fe7618eda927b3b1476c493b9d863b6249cce9b1d6124de7398e88926739d474449319cea3a2a493c4671cb90e566e98394924b37541ca49239b5236f248fcda71b7911a66d48dbe88b735fc6c8400b8016))) (q (q (ReplayFast.packedGroup 6 0x1a7a63bc4df115d1fbe3f78b1a966f27d456188528c5b00e431680f08fdf25a456487ef166d31d631b8039063131ce4b48b1a98e31cd439546bd8c8e1af2637c7cb0f7d2b46025810e8edf2b4444742fd96122c6417e8be70ede1c12636c2fd163131ae22a8424944323345104b3d821a2cf4087494d86422532634c10d167e044202fc05f00c60842633c0850c512f76768865797ba3b8c32b4bd7961e008400c84ef10d209cc5eb86ad0129319662d84e898c7008400c86ab012a28a2630cd5d039e357a62fc06900e20842033c06700d6084258fc7cb163d317644d8872908b35746af83d91089316e3ff87fd05992e1e10e82d095bf008400f80190d562b7a098c021003e04c24b1cf1f1e4a3cec4b1896505ce2d5c3258919170e1d42628c06718a131662778bd710d1235e46a88d707ad0d8e38288c511790d4e73c8e7706a60d8c5c6cb130f6a2c4248ace77171a39e2236c91508d9315e587875f1132218262acb0f09de21a41398bd70469314e0278b0a98a301ac1074c4f826e1c4c1674c4d88562c525e0cb0f09d22f0443048f389ca059457e42fd8e7a296c35842f185fa0bc458988f3162104a653f8129025e1ada625c137059d2f8e6cf8db491172c2431b888a9703150c26b8b8116a5085e2d3808b042d2a2e6598be2849b1d442e18a8a848f09341238b2495bf144c56f46ab847e1aaa624c375188f166c2c64c4589a203ec26c4c4394ea29ec3b34c41963616f40ec8584987f00d418c4c3d8232046c204851296fb2c4c19c8b7d066d30ee24489ba987318b418646c98b8e1b2242bcdab10ae36b2291c5230a4e2c4261bc09d116130d606080c3059530ce2e18f28986305ac57e4c2f8a8613425a9c54309b104260838b53021127be0c789ee985b054c42c42a990022b7455d42a7854e0aa45884c2b961e282433c4c2582fa05e46128b0e978f2f1c58c45238a462c42614c0a107b5309e021865c8a4727ac01b8522984b21ec504886898471fd45648aba978f239c5e388a29843000c1fa82ce983f05a42684c1d806e2dc23cbc133026e1e5a60dcac515752e665878b9910c220045a5c237169608ca60ccb0b03762cf40de4c1794c2294a60ac2630419303613988991819304e21e839e9823015401581ba981f00dc1674c0998122c3a606c0a1045d302e13581b4981322644af4c0782160184083460998060d9c06d82ce84b3069412c8608980b39845898e811d061ed4726888c86f31ddc585427f962e10bc1bc8a66835b23440d6827f05a1300e08a809702193006075806701d92ffe22e8bfd81420f52379c70b0de515865628561054a2c625fdc20d015608425fccb11053e22b25fbc17109a92fd608c811b16492fce0af88b297d304ec1674be796121cf452d87988c7b027c31e4be580d6019c1054be388762d025f0c59716412f7e58b84ab15291da636387690c9228125ccc273113208da599cb1501162e642d38b8f073d2b0616d82d0950f2c5c2fa8b8b0f11252e1538b10924f0aa45ae88bc922f2c5459988de8c731afc31c48239046245a190c321129511b6560832108d91b9641186e48caf0c8432b491d950e24723a9caa70ea5115e553845688cb2a9c23243ff954e249a1bdca8706f5031e54380c6814b2a1c55380a507fd1d5654380a50ea91bae54380a50dd511260528a87154e11247494427814a2a1c213474b814a2a1c3a58dc68d232a1c052869088bf2a1c052845e88772a1c052843a82032a1c05281008dc72a1c05286e31b41116e005845a92cb208c4b245999046166248dc82312351c8e41187228ea3208c3a84951958225424a6cac1129911be190846e88e30c84776847097bb2b0478c45c395823c6a155c6c10d860b32154c2a905562c52137c5c30a7e116413785e108612f6e36086c306492f4e0b588b28a17142c2978a4a97a30b2c1e182c507a92f365878669113e1ddc16686c509d12f2e58c82cf0d6e0a8c26247ab8f562c3a5e2cb19059e1adc15084c4977f05b411b48c1962a0b345db88c10d651af635e877b0c5d216e3388db890af216c42b82d0977b2dec2398b249777237c5ed88d8976f25bc4b882cc976b03140864bb196121e845e38702975b10cc01a80ea97572c4401a89ea975336ac12d8dac974f20042f74ba587de0fdc5924ba396220d1c01b831e97370ba417782ca97332c5404585a707392e5e58d880115ba21ba3c4cb17085e1e223c2c785162d1c3e66f870f19b92e4e2e3816d0461219e0a9873d042919ee5878801161e19ec44d8bcd10cd2e46585889f0f852b1e4c88ac705992e1e7a58f311e69222e445879897070294543845f0ce61a4441e8d4c96f70d0c1a28b2496ef125415e833c96eb022c04686b296e303b45a180f096df0214120821496db2c3c27788610d8e18525b2c7f91cd6392c72a45f5962e10bc2fa4b5f85ce24643258b5696bb23b447882cc952329845484b5b962e0bb45a7c4330c1f183c2ff4acb94b22942563cb1915862314358400b950e34e45a7800a95833c4c2498f14950f34040a98d029047208c5898f69150e2cc2553cac1162a2a9c5658b1086430c845638b1096af3e9c2074b4f86f6031a516ca2d16292d36030805f01dd2d1e41e8d3a968b0b1c51ac54109a128ce51a8a3305a115562aa85431495287e1d28a1f059d0a3e1478b188b13) (ReplayFast.packedGroup 6 0x5ac60648e782a6239c5f78c2c9ae300ac19f4d6f94b61dac5244d6d941a134a6b5c5c719d935965cf8c9d1a721a423acc759080d358e0b8869e9ac31ddc5254d5b99a229226accb1b158a32020dcca5913ea292202cc02d00b206e26abc06d00b6312a6a9ce61122a398a6a8cf8f0b923e423dbcda50f6d301e35b8c07088e116453f4d4f858e113419e4d4982e2172457e425b94c218fa12bc25b04ae0b3a5cfcd7103b635ca42dcd971b46216a0f3c1e703a6237a45ac17b1626193445a48af96362e7c2c044c7915e2d842634d478d56207a6a2c44116212e3e79a8ed1171d350e58b84331a65350644f8b6c95e316fc578424d9daa093269fcc331e7130fe21e8c3e9a7b22345a8c7b90ea50f761ee8b5107bd09266d582491b5934de58b88e31716107a68bc43d1a2d34d658b8455018a17fa699cb1708aa31ee06288e288bf32746648b4108bd22d663d88b49a6316fc4184c4d993225a462688e2993f053c0a44a8b976e2c5221dcc9d08762a2a64ecc9d019a327a697cd8b1b3e2e1a696c94b1cdd0936237824c9a57031420f4d298bc62c5a693c8f511ee0b32692c2cb1a47027c1ea4af188fa178c1c08af09a432c6452c88a2973f2e7c2c3470f8fe21fcc166443b887604043878cc89a3f023404588de983f26941638c1e9a3b1df43954d1b831e06442994d19885217fa092c12506c211ca68bcb15054a2cca68acb1905421c1c5b088ae95830fd44e28ac09a272c6416782a30b5d2ff62e38bfc97ff0b1c2e38bfe85ff2c3c43e82fe86d339dc1b48e7892a302844a84d11880e36d46e54bbb9cee2eec73c40af815e0b3a5c7c6571e4925461ea8b8f07ad162e58c84770b150e9e2b783e507b6025c1674069873e01a41d3440792a2101a3a9c9510ea510b64a8842c924b2544492439592a20e52052c951014911264a8844895832b041674d0f8eee227c3de4d0d94fa0c2c5294d0b81a201240184d09858e241405484d09a0f05b426e4d0587be01941ea4d038b7617244384c7193f231c203cc1df0712027403c4b579632054427284c893173a9c7608941129a256c4b282e716ae192c48c87511e923ce4619846f1daa262c579c7e91d6526166dc87b70fee2bca4c0c9f90f1d1cfe588855d0e7e18d444241eb83d626144c081ac9a03169c1064a0d89ea13dc167452f8a5e283424984c298df2c2c3228c6e8fd735743f58d5e83f72c2c327889f03f5256673b89591cf12e1e3388db48dab069c5c3879e8da71b543698bb0869f164c2f940d39cee39e4069834e8a8b1f0c3e080510a8a0cca5d7c7a1175e1e7a516c189032628b267fc87711062c9a67ec6450f961ef267dcceb072d33e600282d099ef019c6334cf5810a03d2679ca350a8233c605484da99df08fc1094adf810a2b7a465cb151362232a3aec17b02fe1d743998749199508d6035823499db05b46174ceb848608f45924ce98aa632e2673c09518d1339611f81651695338e2a08902967f2c4c19e8b3f0671338643a889310c1337e7928b0c8d6b39dc35a8e7899bb2c4c2a8804f0665336e08a8c6699b3154c2818a4e99af15445894cd58aa232e2669cc9910dd33462978b1914b62c22667c0a108a20f524a8cdd904c6375a063c951018e2da46aa40c7818e35aa5b4cd5d1abe35345b48d4a999b3a3c64c8e8c8c5f1b0c3174ccb93222ac2663c5e306ea2a52662c1d509162f4a661cb0f19831ddc5e04cbf96d6082a2cec59d0b4e32f64fa8b1885730ae446e4cbb961221ec5f34cb98b7a15f265bc6c50d8e0b3265acb13009e11541994cb193ea185455d4caf82d6135262fc2cf0d56022402fc06718be017c05f4bcf94a22f3c5234cad88a20d9a655c30f0aa20b1c654cb9d09a5329e0168059036d329646c89df19470f8c58849e391361afc4f148738d7e21ca650c65719373b4476987e91d662432303ca7d0c0d1ce658487c70e721e7a64cc385162d232e465891691ff05f447f4b4984262d2410a48ff880223fa5b9cac3154d248e44d84e888d3248c2348dab1b5a368c6cb8b72992f2c6456286b095c716ac5618c40802f004400b83c3058211341ea4aa79636213c5ec88528fcf1b1436383248b87033443444718786114406d87e686430c842e1445788e2170a203c40708ad25460638d6c8b87170c4a844678b863caa232c465154e119c72f4a8388ca396a4a5c4651cb1249e1f58b150d4e1f6c3eb89068aa7154c5898a8315c50d8e0c08362917b060c5008053124e252c45e4ac7958e2c624f8c49313e1275617a837313a9268e58a85a7134518e6587889f0c71172e56e85cb177d2e9e5d38b0e992b29f458982c70aa61342649cb17089a0b8c4714aed91ea2bb24cbc5270a5e2c243b58726931f25d44c742f385e6265a201c40316211e8e2de87a28d7b23dc35e47978f2e2c425ddc94f06d2256456049ef891627ba4efcbbb162900264ef8008910b2214588472988f20dfc16287289437286c5874c9181b204e42694c8f8fe21cc43b2872a93d727ac58843e7811a0f9a156c2a705591d0648e8740991b02540864c8b86d62ce263bcb190a5e31da296c52d0a562c92644cb19158609f2643cac910a1321656e88509907122424582ca99031fd44274c7f95862c6a386c89910021c3263ec8cd162111be773846e98f7014c589457b9636280c2bd4c798c9e)) (q (ReplayFast.packedGroup 6 0x2f545874d0f9a322c5a4b3cdc51629233e4b388ce987f30fc58848b582f222d2578c1d915e1331e6638b1699b3343c58548ff82f223fa1f4c3e90b8e0dac2268099058e0f821b1c17d06c522f60c088bc8c33186458b48e79c6e2c3a420c841162d03064738b1880f3030403c4aed99a233624eac47913a91da647887688f7325bc57643f982a60fe23a9c7b90ea5391e32b890f1da1309e1ab8d2714952ed65fa8bb4902f045c6134815902e20544ef4e4580fe2402721c7350cc5389e0a986629bfb0dd42178a6682cf020c0b341e183c2078c5cd408f870237f203ec08f00f91d2e3a587528c330b8c2198d4309f72e5469a443f89f63d0211bc22f00c608da1f1c3e30c3210fa70ecb1707022362697cb1706ea389a516ce1d1a5d285e0b88c0c942b285c50a891686b70d6c35546639632296446686b0865b198c516432b86560cb40834e418ce61d323dcc7550ce21ee271fc9b713bd38f6601860901f20b3c04e803b059538ee2268b009c7321845e188689af73a0c6bd4e378d7e226c4364e3585c62caa719c27310c138c62898b3c9a6316ec1c08ccf058a11440508d3103c2078c424883f17a138be44c8bc09c5b2c6c1928c809c57124c23b8c809c3b38746da414582aa05145924df983e2266a1efcdf907bd38a658b836b1c4f10ac4714b4f969e2c5a712c2bf059d388e03883d69c4316ac2ca86b2924732dc4914e1f95922c6a70ec7f71b2d386670c87528e4b36ac3928dac98f7114463d435384d6041a123c3530ea6091c3dc4d2b814209ac08448d988a234aa409c81110262362233c4671e71386e06684510f09386669e87b8980b39345888b131cc61fe46ce4b9f9cee39e44ac8b9e922b35ec48a8c049c2f171c58988f31bab028422885c716260b1c00b8d231092012c17d8dd50cb938567358df69c2723bc1788b2b1625384606684e89c1f2c642cf84e1098938363388db49c1715e42b2820c99af167c5fa4acb8aa627d441a8acb0eee23bc66b4de388a2378a57ccb1b0b762be2704c12d0251381e50086110bf20c92206c325061620d2132c2650819373e6e7842c9c0b3d045068f4290db1fb443e886c9c0707644aa4e01934a31026ffc46712c5335e66b8b0a9bfb11444714dfb86ae1c145274df99a0a01746254d679ace35da5f7ca4b17de291a692c7050616293a691c3c31a492fe61a08bf896e72c6c4fa8b728cc3166c33043898712348a6fbce811af537d6042820a9be709ac1e74b4f85c62d3a1adc35b19d537c623586729bdf022c1d44ded85e237a26f5c1dd03be0b2a6f4cb1707022caa6f3c0c900f52cae5958b1685e30bc458b4de586820b7a6f1c09d07a937865b5823089f713ec7a14ddf90022f0261bc849186d37763398d8a8a5f14bc52540db81b61aaa69ec6730e9d2b067638ec907f62b02419c6e50c9720cc32549099a7a24225ddc88d177624226edce571cd52b064e58ac09bb339ac75d8dd79d0235ec75347dd95861f72690c8cd1a41375619d8d5707ad330658788991981374e79a8ea71e4a372e75d8bdc880f372c2034dcd8ce6362c6cf407d80fa22c26e4c3df1a0a2fa26e3c0a1107d2c162d18b2485830b0446e44fd960a35ea27dc4fb09fa0b3a594cb0b11322ca2307c60f162d37164668ac315d1370e7a081f91e8536fe12f8dbd84c22e92606c273113230345b580a1046136ee58b80c516b536de4fa89d699fb33f45854db3812e2cf2179c04901860bca186ccb7059a19241864a79824e29e26d8c76b182d19fe362867e9b5f0284084485d806a00c20f5c43314b22b4c42e88030d0a349c0f54b758b562dd26d4ccb717ab227c3d58bd509dd369e33f82cc97731fe472546639772198a2f9c4370be5368621b8b249b3b22344844d9b936a277a6cccb1108660c6268cc4431a31320658d8ac919013656289865c9b27349c529424b9b56092c6d64d91864a1c5a6c3cb0f1002315a6c2cb0f0ed61fd44344a1194221c6a6c1c14f1165048604b812107de02fa4a9ce7712a639e26bfc3810866283a60bc8ef182d278e40089e28d770b4c35d4d7d8e921caa263c4c71631133e1c084ce9aa3076c4344ccd8d6623141554b059cc62c4c5888e4d0ff22c1221fc43f0bfd233e46288ce96bf1c8c5af4c9d87f60b3c1facec707ea3b22610ca5911de294a5d9cec71d920fec61086a68bf31a0c2fc47dd919a1aca3eac7d50fba0b422e6c5cd0b7a214a12bcdab04ae36b257cc381074128ae58d83751455290e2288af891830b64168418d82ca0632256ca43109d07a625681e905a122e64e888c0908700cc42144b1962612c45d988b8973f253c16849199232192a4c5cd511315258e6a8896297072e7c64e8b82921333344844939999a24e232dcccd0cb51d5664e8b9f0ea91bae64e8b9f0dd5109e64e84268e9732745cf874a8d2332745cf8690820332740804673973e19ca371cb9f193a1b8a22dcb9f08b5002e5cf800b1afe364a173cd5105cd192e6a8864a9af7333474b4d79973e35f26bbcb9f1af535d66668e98991b16ac2cb884e8ca71ddc52c89f511de194a09ec13d16492d6658989e10c922392421c03b00611bce35f86f30dc1210620d8b59084511264208842823f099c08f8c8c814b2e7c6668c9d014a24246a9844896bf354448d8b5e83f3283416c8a3283eb07d40fc86b09ae7) (ReplayFast.packedGroup 6 0x2152795c2c5091235aa717c2c517f91dc63b88e2e9e532c5c64c80c508663c6a793c5e30e2d0eb6584875f07593c8e52d8a48998b16a46628994956716a44ca47358e6a2aca770c36b11b111fe2d4847e9b6704546d9474b9b2e1d2a1a9c09b06a5342e16589951a153b3e6648b41084d39f63628a1a88ff11fc7704b079c9639f2458c49308ee198a041c0831161087e6ae8d5f161220f45858b071d9d086e10f821b020d02a605980a904613c76400886e8837106c58b426986ea334a091c6b714fe0104134812302153c6e58b84511a6d38366598cc916823742339c43b123a35546b3846b0ce638346c086eb0ce21d6278cc019003600743844bb18c6a2ec2018c03105f22c5a78bcb1114d631f278ac2bd066900c6018847510953c4e35b82bd09b53c465048e949e1f1134022804d07863722786c15109ca1312781cb1b15863c0a785c3251b613c263b482cc8a4b20ec02f440f8a4a1774130840e9e0f05441054f058c6e1c0a781c991109d3c060a786a29dff3014486407d859637ac61a807c866f013c719810a81b30cdc06c833290a70af426e466b962223bc33545cb9636213c42981db0b953bf602682ca9df7226c40088729df310cc42a8c929417076c6154a079e86281c50541c78c2a213a018cb170062212c2458489038d2d365a68c6700da0f5a160c37f05810aee1a082ba9def196c49d4ef583b621a20b0c6ab02c13bce13884308063212c28a803086a31aac1a88cea80632c6458888cd10962c5c595837f091600c20ccc8830331106e42a841a9de321ec39e879e9ddf1a2422442bb85760cf230dc37b062a359c21d861b1aa932fe1318cbe94173d0c6e18a0b034d1e763e5879c92ff25fc4c188ba8d1b26cc3464a2196222744510469382a61a4a510ca2116213bb615e82ce9dd71afc6594ee9834e07e236ac6d5114d3b9e58c8a6b0e7a17c2772c18f0785186e6a68675196500c6226885516562d3c307838307862c4421c8e97009a00c453083b70072186a02fc6ab00be0b3a64fc1d5193d3b8e04280be9dc30b2c3788c9e838f16a40e382ca9dbf220476c4873910221ca76dcb1914d61ccc4ff85f0990b2c6c4008c8496a705b45a94ed9855621a2767c1c5059d223e022833683532c6452d89f50d6106664e7888e80df06640d4806e9d9713cc2768b248d1b26bc28c86350d19321e58d87f5190d32fe65f8c14957f21544714135826a035c765488f957e223a59bcb3716353b36056820a9d9705b426b4ec59c66041a761c8810d7e21aa586cf310c462c3274bc1911d2d02c605480b1183122ee45d8b109d7b1dac3cf472b8e56279c0a984c89d7321ec43047e38fc61d9a0b0c16104753ade69c83149a1316ec68446ad809e09ac3564eb591222182758c11b08e53abe0b18b528d1b1a343814ead962e0be45444eab98b6248a02fc08500bd174e0ec85bf0ba53a96131888101d53a8e2de816d045d2efe2de8bbe9d4321ec387886897c736245f18406862b1d046b383151ad13a6e58c81510d4602cc26448058b762012673c11519cd3a660b184e515f920ee11f883a8d5b11746d7409181221ab25bec045068e2df274bc18f059520ee0a886a2838f013441d41c38386071c1674e958fea21ec5e14db5818a09ac05084510c112f0e4348bc310c110b66da842c9d27124c52341f383e61ac272cc94b1cb121b635f886c9cff10ec73f4e9183ca066c3824e8f92e225bc1ab8e8e888710a42218d3688bf32cc22f4e8f9552291a746ce8512713a2e74e890c9d132d443fb8dd09d072c6c23b85bb0ba53a063da8e4c9cff1d046b3452f8a5e291a63ecc7d112d0b0617a82c09cfb2c4c73087b51b39210621988409cf70bb46bf441f962e10a4223841e9ceb10a453f4e73830a1a9a35ec46b020210ec66486bd196539b62198c929cd32c4c73187f91c291f6e28c87db0ecd399e2288a869ccb2944525877b0649376622880c51a6d17ce72a8dd8881f168c2f942e785ce103a72fc097021d366e72f8b0e8a6b0bcc29a47d387021f4a635c1d9189130a6569866c95d3193431747d388a21f4a336c6891b3506b657481ad0cd92ac60628c6a92032a0c73741e383c62402103c20705a128ae3b88ab08fa716fc61444498fda112440c43898b7e0e223e8c7d10fa62c9a315ca2b174218aa2c1cba10b05233e4fb88ce9cbf040421d8cc9196618e643e86389cbb2e6c20d4e5b820211aa72cce6f1ca73a146bb4e5186ea10ac420458187021602315c3750c5516062dd85809943243c6504e0d9b0236243a68e0c9c9f236c3dc4e499d823b5271bc0410d6d38d6228884981422cf241fc849107d386e3ab8df71af61ed4731888c988311dc2cb8c4085ff1fd45ed82fe840716f40ec8c4104062d2a6e8cd810dd62d443384d75823e29fa60fc59b18810d6e675836106b5278e01080950d5924966ae87d51abd194658b844d0ca10f8e1f18b16900b004c0078c1e8ebb22044f14465830620143ae43ff924a11921cac39508c90ff61ca83fe85cf0b9c1fe49399aea24e26bccd751d5935de6ba8eaa818f031c6bc442d9ba210b26b4cd691aed37be2178dee8a8b0f1c2a24dfd8702386a491c923161d36a66d48b0e8dbb098c36e4dc59bfa2c5a047c08f162d346671a8b1691b3236458b47dd8fba2c52330c661163521b64368b0e97ab)))) (q (q (q (ReplayFast.packedGroup 6 0x3b6458740af815e058c1674f03963625bc7814f79963625a47814f778606210a7bacac514e13dce1928b1a9ee311d42a183990d2e348428981f7808203e20f9c1f703e531262438c48928329ac4a04f6f819a2c5c217860e9bc32c5c17c865099bb2c4c22e82c719b9331e6638b16812711d40494c1996321cf452d827c96ef2ddc1674ae596ba2b924acc0c516e108be6f0822e9283306458c432f86620cbc08348cf87d63b42126c941129a256c74e8b15131625946fb82e712b22464353824c8b0f23ec46745839636160c2c34f6b858e11741f04f57961228243cc4f1b864a2baa691c5c71a453c36131886a8bab2c6c24385e315f1113e2f0844e89f3090c27c444f889e10c227cc4f90ba93be601e82ca9be32c6c5db8c80876f0b1c4be412982520eda6d2c43b1be102262d3808897072e0c5844a6d858e3daa385cb1916ae2de461446878d7e1a1c4e8870b0dc318dc44086e08823165c2088b1a94470b343238a228ecb031c69c837a8a632c4453685308d970334365468d8d1a2c220f5c1eb16291cae3b2872a98d723bc6d2420384062c6a5f0c1d917c128b62438c6a837f0d5c0df420f82fe083a348c6911459342e74b8d0a9c7b1a4471e47718ee22c3a76fcef9162d3b0e76f8b0e8e8b060c3a24e959eae2c5a44acb0f112a39f205cc2f90171391664c8f1a85770aec5894c9f9d2a2c3a614cf0d1631174e2e98b1a8887110c58b4ae99d862c3a3bac77515d118e631c8b0e96fb2df4589462b8c562c6a336c66d162916062c08b1a983f30a458a42ff85fe2c3a55ccc1f16352a162a98a8494e32c6c4388bed109d0df655c8b1a83c70df40f1419994e20662240c481193d316662c8b0e97872f0c58741d783ae3912620cc4116350d661ac8ec6862b0c545844e51962e178c1768e509edb008c00f821e9ed7171c1eb44dd93d21adc16782bf09b93da645887a28afb154c2e3857c9ecf00e40754f6584d632b211dc5c70d2d036e06d823a87bb15bc1ee4f63857e1352670cce1161d3d8615f81650a253c765308ea18ec6292a06ac9f51e7901de06a802900ed356619e803f066532b60508cac8c5f27d46ac46219e3a2c6a1d1cb0f0ed63a820e3c553149d06f60e38b1a815f06f401780ae86172c2458788810c6e298418588090c2a0aac317862110d504ce58a808b073e0e8c5fd813300bd35066a08b0e9ebf29f460b4b5f9e8a3dec5af4b6789b62d9c26b4cc7932a331a7aec8a10011382658c89f514dd28161ab82cd1a4e32dc50247459612100453087448cdf25243374c6b9e6616f463543599d920fec1ac4c759612220463a87989bbf2c5415289a282530be458941278252382409386b692f700e45b8488b9bbe2c3a3a2c73111151cb608a897a81032c542178081073d083e3a2872c81130224107462f91ee0d5c3174f5b962a166c1ba839e90db21b4587426583b20992675c1d919d6084a0dac07100ca08ea017c1bd005e06d27acc0cd11c53d5e2178d32990b321458d4f5594b62c22609cb15054a022c6094bad90aa2eb41654f5393ea35ba75bceb7161132166428bf1172d3d3e4c88b1a83c702040f143b7962611341db4f4d934a0af466a4aeb8ed62baa7a3cec1128225344ad896505ce24643a88f491e7230cc2378f3f87d63b52537c5ab0b3621c24ecca6f13b13cf652c87109be3352c5858b091a7220f46f84cf199e2134279bc76b161130c62de8c3087670ecc763444b8236112c0864f338bc62c5a789cf13059d3cbe1638cf29e4f1aac16786a301462d2a769cb19059e0a842d74eaf961e1fd44af4e5f806e045c0764e3d945a101a6d2c32514c2181a690c2cf0d6e3aba61aced30cad306e3fa8c1a877709ac673435d87762cf21adcc350596012407c423f847e09041ad835d06ca0b3a686cb1319ca0b3c24a82bd167d32f61a58cea994705b4135823a992f01444724c198e7a325a5f5c1151cbd01a603486e693bb01b403083da930b362442d8da513091f3e3e781c51615274e028864f076d19ae4e98ca28b63171c1f0452187862ff2258c6b7031b0b3c355818c861b2c4c163844d19ba027457040079632001c4b7897106ae2c5c1868b1913ea001c3c78b08861b2c4c16380b9196906fe029830c833f11340cec2c71a0902f66908b1881730bc417181b91621001e58b845117d62c5c28a85e1171617744b7897106ae25a464c8801018a34dc2198b111e6e001c00e8021057e32f42f5865502d2340c2d88a0313ea0c944918b1905a63ccc165809d0a8e2cf409b8bf50a4206740cf8108800f05b428a8beb162e32644b7897106ae20040628d3708662c447978b130e0210e422185e10bba2e0479e8a7f000e3cfc4918a031e4e340c05c8c2f14ba28e4164865f096102e65f58b1712d214544008d03185e0b141648f2715b62b5c5c085dd0bc232644b7897106ae03142218f2f162634dc21c84330e022c4479b8f3d14fe001c28d8d0d14a629cc58481990cbe06fc3358631176e0b5c60c80b9017a06d44ee8e3c9e7f36cc09149dd80a2277445b4f3d96222c5c64c8801018a110c5f585e10bba2c644fa819714b2233479388a31d96001c58481990cbd3cde5f5816307322e0458c84f713ea3482799c297187532f66e486b7197a340a797c031161128b621d891d1aaa359c6c586e3145a19ca796c48b0912) (ReplayFast.packedGroup 6 0x8826f9c04f1be53e861c08db480770b3c289803b0cb91b9e1788701011d15f65888b19161215f44ff8cf701da1b9c01b82a10a4930563c98b089023054c0468811182918f658b844d0bea18f45704f9f84e6286a674c03116292cc66748b30839b2c2c0e688b2959b1dac64f48b3961609ac5664499963625a456e837c82bb052c0ae849911653e7658b844d150d3e6e01c87989f330e04148421782a21aac10b48cf9d3e2c5448788ce9cd32c3c35f867a922b39a448a8df6835b08040d64d01811634027cbc03f00b619724eec09713ba2cf27cac06d14d935ee5008726911b37dc6bd8d5311192ac62198ab09bbf2c5421e8dde9f272c2c0278551170d00ce01982ca9f2315441da4e8385863352410c72714920bc41da471b83b609cc410871a900f2c6c2cb8e828bf3201c2fc4c37859235aa00ac015002630da7c7c16509ca13527c6cc8316893e2e56e861110dd3e26587877310121eaa7c3c1db019a1eaa5e4ccfd179231ba7c2cb0902fa05e453586311ead00be5858543005d24d62a98051126a0ed27c1c0cd09d13e06228810c97e70bc447149c19d8e2704764436f86de2fca7bacb1b12d2321a7b8ce63162624c449b8bb912953c5e17882e31e7a2c42788cae11ab1174e2cb85d29e0b0e0446c434d869a32f21dacb13089a0ed235dca010d753b8621986dc8d770c9450186ba9a6b10cc1718d349d7b27d43934cf5822a33d23c1c78d0f06292273acb0b1a9620f46ad4e6f930a373a71bc87b1611369625c84bf1b31317e27184e50a26114407c8c031c6d152e4dc854a8a7314e429f8b24910f36943a7487990f2221c59342138b562b145618b150d56317c05182129c4f0bc466885090e2138566ac82ce81f7372426d402f96161e8c65c80fb005d37e63b58b089bc30af42718b66926710bc20d4931926224cc6a98e6e844f0894113810688d710ec2354837962e0dd441b4dd98bb6177c5924db9809e11540844ccf8702333a605c51309d60afc32a4b87961605b46054a5185e229645288a7d162e0bec5894407970e101a420c841162d2a2617888ef16262a2458b4da3962e265420c4d5b9aaa359a46ecb17173610cc20d42eb85d623726abc5a71075053623d814c906f2b8474a439d9aae144c07f839c81db03b43f088369a2f13ac59e4cef8aa6150c585875f0f79332e6ec8b1693af10dc73a482796a62d9c26a8171104d099e1338bb4904f154c2a089d716251efe3de88270f7d323e68a86aa900b15444024c799b4636e2632cd591b91314e5308f04988f1c1479147df962639843da8e148fb335746af87d90fbe2c9a455c8ab163130f653e89d691831fac46043dd86d60f7260dc44d05752fd602882f1058e11342a8892f066521c640088708c17296c305463f94b618fa05ecb19158602f25f9c5bb188d22ae0a98c2d17e222aa5e9c153054e1ac2267c36b07020e145b98b14863f133c58d40af854e0c7a017c16d005e2efc7518063015d28c624985051ab5223e58984950aa2223c5bb4215842208542d58e268ab30d042ac4a2f9a4e03523acc7550ce21d62513cf75163527fe0a88cee90e71dac43949d798f22c2a0a6c14d17e5266e293869a92ef2a4c31f495799a2149c527488992ee255a3f1ca03064a18144ab412b8b56165453840878256021c07445758aea1f8a211c44d084513c60a78bd289d730f427584f117e91e7e1668b5d0ee919e6587876b0cf10b0615382c08ec31d846be46898e7a3d5a2fec16509b109261248b5084972c3c3b58c9e8493092c124457d9e222c3a2b4c2ed162d156614f831e890b171c5e843078a72137c5b342b59a2e2c52158c2cf0d2e0afc58c84db158627d450680bc8533227c13983ce852316ec2ac428b94fa2c2c162857c85132264632428182a617f2114cb1908ee29fc26442219dc22c5a10ec21d0fea2c3a10ecb11043a23bc58988cd158a1cf44fa8a270cc61824587887b190236140668221161e18244fa8c810aa6139c7158904844318fc7998de0843b2c444668ac50e7a27d45138609056a0874587887b0ed6306c6db85ef05320a2c39782290f3d08765628609162215a415a88cd0e7a27d45138a3118fa22ec140821d04420b443448df8843b2334562873d13ea289c140860905621a24168821d011a0a44183828910062c5a183c48504c63af45874291919a2b1439e89f5144e0a0430482b10d120b445178a33060e0a445938889161e17bc64089d71126154c7b48b0a856b27d455d82b513ae2c3a2b4cb0f10f61dac2e142b18522266c40c82b1051215a2304c609161d1ebe0b485ea8c13182452d89f51ade1e3c31f8b1313fe21ec3fa85ef04e621ec3fa896f12e21004647817b074617bc5e180cd0f5e314c1e74c8f859a096461249ff8c1227d46b787f512de25c4200873d191e332c12c8c248c132c5c4b789710e7a2b1458787f510f628242e188691c8a10e47948b1114d618244ff899104b2215a304c97112de2c3c5048bc31e522c444b48b1708a221841398c031932340c2f88f711616028430481651819215e3188f168493215c0018249059d3ae6587876b113601aa545c1d90d4501ae3f68eb880c30184035823091830f64460821e909b02340458a8b10993176585854f02da329a600c80118b920de600883713d53dd64fa8f749eff2c5c2288e289db3)) (q (ReplayFast.packedGroup 6 0x63c0ae46fd85f23c5a37dc7771f0d1bce5e48b0a8ddb0b8c55844f183aa13c2371cbf9162118fe4fa863e89f3167c27c464392822c6231bc1811e0518be0668442841f060c10745f988ee2f822fbc62f16351446178851082cf317458740cf819e059a2b4cacd161d00561c180148a6b25c42fc440181a23dda1cfc0cd1e190e3e0bf8744862b23c43ba425d88663c12129c253196610ec48e80c71b8209745848d3910f60c542b487ed0ed62f0a12ecdc1087624740638cc916823adc2008569072a1fb46e7872b073e2e0c6048d3a84ab33245a086e284a70a2c58d8255019a1afc3608b17199218640808b1304a6060c16b87f104ba14d4584898118822c6212ec91d018e3704585877114a5094e12a828b163618645898b170db61b0436b850f1c9a0aac5ae825305162c6c2878e4d071e09745758b0884a720a458d8b0915d6124c4fb8253163216f471081d90b0914d658b82ed0bc614d212acdc105162c6c2878e4d04aa17dc6648101123a031c2b487ed0cf22c222fbcdc111ce1d942b4c401143109564368b090cf21fcc43e891f0fe22c5c062863710fa1bec37e86ed0c322c4c3b48b5d0e1e298412a85690bc639442fb86e11629095647c8255116e1744321894312222034379491f8ed613ba436ccc902023ada414c5e31cf50e3e219838f05da178c50746e18d161b82344c6c3184916467758cc8883f2c2443d8688873f35346648b411ac90a2e145841f073e280c5228a011a9a1d9458787f51b822c247618acd1966332421d8b411d6e359448f439f96120e7c3b58b0e873f2c3c584841f1a9a1d943fa887b18563adc2008c011b8231742f78acd072a33246e78b4110da35944158829196616443618e6d162e2c54134808b14de0e7a615c101159a3322600c76508021cac1ff8dc11b9d0a2e5848765051632cc21d8eb708023004587841f1a9a0a2c6598b411aca2b346644c018e560ffc6e08dce95531f9c600428b85161fd4587428b96120a2c3b58b0e85170a2c5874a9188a234aa145cacd0a1e393420f87651992040475b840115221d9466481011d6e2c2c436828b14c219dc5018ec2851723e45758b1716260bc421980c50c320a2a548c3ff1b82373a20fcb0f1b821fd4584875f10f6366c48e80c70bde226420f83951b9e3adc4364a53883e3adc50c48fd88d223f250cc39510da373a4ffc8ef13d9247e395840111ff373c1ca48fd9cde0e52436cd8f10b5143e3b2850e9093365c338891e8a1f002c2878d8d08d237041fe457d91fa15f23e9cc3d16151e56080891c8e57363c6c587b68c9327d43c7457d8c9223fa287cd81161e37041fe8401083e3adc080843b199232cc44d886c8a1334d458b44cd9b2e19c463c428b8516350a24bc16d195511c6150879a883f365c0058671123d10060058d8f08d10a2e669816d162e172464984cf19562c62138c7651b02002c6c6846884732c541ba8dde842f11d46f041bf842e0b3a0a0c5ab0b2e0df205dc031161100be58b802f161e2c245548d4516263ccc3c78b1911f22c444cb897112de282439385db0bbe15942b585730af22ab44b48c99037e09c416b8239161602ec11c8b0b05ae2c645888b0f04c6220443d89ff08663e8406285a9173615f205dc5c3178602843e984511b8e09ac42489dd194611c405d8141015608a2138c1bf12de25c44b48b17155a2aa45848d45005e2c3c5898f330f1e2c64504856b0ae61e04029892316163a3c2a983991f4108e662b87930ec106fe4b7897112d22c5c5568aa9161235140178b0f16263ccc3c78b1911f22c444cb8a090bb6177c2b2856b0ae615e41458b0f037e05c439584cd199d06fe16b8b11161e28240df8c2b1782033435f870b13d209cc13841bf96322c443948b0f0866215411c82730bde098c43d8cf713fe16a47698b9b037d08e658884330e52143c11c8b9b059608fc5d5428b8f022c2c4aa4271995a3b4a0dfc03701d900be6a28b13162e00bc17888ef162235fa017c02f16122aa458b897112de03143c883cb16222a4476d8a190b2e3e62017cd4516262c245548aad162e25c44b78c99176e1004029802f018a114446c841f07961e4421c8437162218c45308a91090e31f430385110806142458c8b0b054e09c46d98123098d00be2008b0f00a60b4c5e18669124606fc65b8b0b0f2a16a40ec8f9f1492294c24b828b1d2e00ba3a5c6eb0e9535165848aa912d225c44b78c991a8a2c4458b844d0b722a442008a6105e237b44778d27106a15cc2b58edb0aa63ec458b82d70ad615cc2dc84011d323c3a7d8cb0b0d32325468484cd18c93c3e48282c71e1e20826a2cb1719322cb40624b07960e2c42288c5530a22292a62ec87b1b0901860938b0b04da05b462e80610d6d059e1bb8166975f2ebc58446298c523514077435388aa0d4a7d7c899111534be58b82e31a5d3eb60ec883a9f572c5c21982ed0bfd3ea66938aea9d132bac588474b9d121d2a2bbc8e30aee17fa609cc1316210a4e14d829286a7013c1a9456185e223bc74a8b12873f2c5421e8561073e0a9c1528c6c9cdb2edc6114b2d9cda2c5a2dccb1707023ccc596427184e216e42ef843098a302cc351471598a21c5459e4fa785e223bc7bf8b109f4b2c5c22887889bfb37f458b4fa38cd6387264dc90f193518ce79985ab158618cc2c64221885e) (ReplayFast.packedGroup 6 0x217c5b689750b9a2c24524824f05e22c5c21980551dba03340ed8f510d560cd47bd80fd00723e6c3818153072e037c31185a709723c840488b4e81bf3dec5888b130ff23604659881f018e13346e78e4d1cc634b43388d97087636246cf8d1109fa250422d884907fe247c7468b1716323c7c45183671c0a037c1308b6e81bf10cc7a08e051b861c842798b6f0f96097c06f8b0b14520ce42e54367996610ec6c48d9f1a2213f45898b111dba2c5c60084b881fb03344328b17162210cc3f38a4905e21c9c52780fd16e10d263a78b50867309b403289c9088a2ef207ec553162e0ed407e4335962e11342bb42878b562c4443287e70e4e1fd4527855310be292417886c7162e0154066880b1012076c1438f9b072e2f8435542878b562c4c58b8b1108662dc414383410d561a8c1cb8335158e05442894335962e300458a4287962e2c4421989eb16322b0c6008b1480ab2c5c0668287066a01545858b17063a2c4c2f38b08866b2c4401b843316e2045a18ec80b1012349c066805d0fce2bac584430786722e2419a428780aa2c2c58b8865101620245ed86c30f020a1c6938f1b16110a1e78c8b1080ab01545898b17019a202c404805d0d8e0a1c01b8b11060e2c22143c865019a2c5c02a8b1300ba1b1c3f3828716220d1c21982e306362bb45be43079a4e3c6a143c80b1012349c78d8b0880bb115440b4055962e0334404805502da09ac405880900a621945008a470aa635ec668897511b622f40be8b05162e00ac4598b0900ba2bac18e8317170a2c4202accb704d632b2015c055005606da13ccf2316310866355845519ca2e64167851302d6025410c82ca82b32c245758b0e823f3a744c38e9e81a302841b340bf80960f3a04fcb11068211c2041c09f06e2020a036c2c708ea2f2403686b70a8202fc58782c708ea2f2403686b70b8e2d140b884971616150444f8b1705f211343bb87d31ab102fe22e8043017e0be458b40bf867e3e5c0628b1680af015c6b8406d810a171c24b8b0b162e02fc068806d0ba9034658b826f089a0be404c8475058e0c1c08f8b17089a150423a83b7078603440258bea823f16c4062811f0c06238c0ac8ba48433034456840bf8eee2c3a036cb17089a0be42e384971616274c04c82d908ea2d140b882c717920c1c03681db044608642298b0f113e2e4437d869f147228fc5e18bc104c6103c09380bf0c5203cc6338ba500720a1c13c87d480db2c3c58b844d05f2171c24b8b0b13a611d45a28171113e1a7c51f8a3d14720b1c2a087d3067a0ccc5c88b6b01320b6400c83b7042e2dec6a386ab04c60e7c62a8d410d7e00044b785a916120b2c58f8025117e2c741a488d700da03c4335843311a12dee58b8ac90fea16e46408a711932067a5a3cddd168e1d025b5cb1507d22c5a1b1c2c906c52da62198b16960b0c944f6498b82fe06044058ec28a47148c11f8b109063090435b8c8e8f5b167c58241f7822e07da3cdcb1908ea131a37cc0a112aa2dac5c944bf85e20b8c74444bb86d62c541c0838502da12ec2e38b731332076c41844bb9632171c655446383b609cc274413b82761be221dc43b1ace35a45b4846a88432c5c2318421172a17fa104cb0f0eee2f52102c205041203aa1b0c05d007e0d844e481b689733a7458a8f311315128e2d48b9a893f16a45cd43138fda3022154c76b161102464fa8b1105c610cc048849f097237e425e84bb0d462e8c5768de10d55024658882e30866024441d831305421304351824105521aaa189c09116220b8c21983131b321e6c58483410a4a1aac13183970ed6296c7cd43438f9e12c2154c49502ab00dc4f5409196220b8c21985ab02aa12fc0a08b610b3e128c2598da505520c4c3cd85c9006a0d041a18afd11e605ac24a8b6f04be203c5bd87ad02b602441654c2b96a2087c69e4c259c82344433849a3885e268a60dcd390201300622682e31c512fe669c874e838b0b3c0e28bae822709ac05080c502252f8658982e318352afe55f8b16943f2c541b58a1e858712241618a34979315045b34ab794d62ada30dc1010c3633225c1cb1515a6237a4d9c04f0d3d215e42b8b108fb726cc3e887da883f2c24535841e8cc32c6c2dd866085ef0b1c22e82f686ab3bc4584435186a20d543554b779b9e3dc21a8ccbd06a12b9641c8b1e959b23c442d46f9881204e475842f796260bdc37c82ca95633c7c74f8b151ca6367449e88cf129a3b0479f865708de37fa541c46b1a79107e318841e899313245bc84c494df334452d84c894a7365c3388d9f085929163bb84e8917322e458a41018202359c6b48b691cb5288e3ca8d551ad239d469d8e5a94332c2469c883d1cfd266e318870491fb116c47e48ff904223c4234885b11fd252e7438d7692873a1c6bc49399d0e24e24a0ce851af124c6541893092672a0c738491f929624c248ec94b1ce11d963b28d8c92231d946c7400b8eca002a063c0c71b1923c60638d8e9043031c005474d97061d323a7cb830e9d1d065c18d8a887710ec3a0481f88762472080c1010e8107ae21781ea8eb3240c4104215903e0852348c6910eb121360bc884c91cf2ddc589486d9f162c6a2a5c54b163520364998b168eeb11d44cd47718bc63122035c06b161d1d160c18ae485130a24587472b996e288a344c689161d063e3bb8fae82bb))) (q (q (ReplayFast.packedGroup 6 0x1e045858954810720040ed8335014a2c44404880b10ca02445898053019a076c0418781160a29f44fa82d31cca2c6458b8cd10e52037a19acb0b12a90a8e15282ef187d02960488b131002076c4aa8b0b0bce2c22048c001004d01566008b16804f0b1c2e3845d12a1000643280cd1016202458b809117b60aac00080a516222c2402a8027014a2c4458b8055161203343248c011625009e1518b190856033c02987810e4e265c523855301be0bbc01386a88547300458940df96320b2c4fd814f0ed9009e5858049004e2e1a02ac801012202945848b1110120aac4ba8bdb00aa2c5c43280cd03b62c541518a5b0c923c8c56188c512062c4c17888cb0b8e245c22a8d0d136a037c63183e3066a2c2a151c8010fea360404886bf199237040528b150fd234e4584880917b63b74432880b03b60a8c3c0895516150a8e58c86231e421e5406384cd08b621246e783ff1c9a247c74e865b1e6219c46cb81011b12367c6888e5512662c447a88b131cc613f43fc8e6b12863a9c49e83711d8225347bd8ed512b611bc6198f391e921d442cc82e70c961b945868f250cae3b444878c051c060a8a19ac6b3163e1b4a151cb511616352c143c83d1cb634f2127c8cf0cad068e0508f6a81bf268459b40a5901202444058d2717b62bac58440919b821fd440086711b2e3604659809101be36246cf8d11014a2d44584880b1012349c3fa8d811002365c57587e719922d0469c874e81bf34e421d40a581be20043fa8d811966207c06384cd08b621246e08dcf07fe0294725891f101620240488d2710ca06e47908b1900aa3b7458b81a31ef62aac57b8a488347008421f80231ea2395449987571c3624e44a184b90b4e0a8c6f740df90021fd46c08cb3103e031c266845b109237046e783ff014a392c48f880b10120244693886503723c8458c80551dba19c46cb81db1ea2037c21f82cf043e355c41d8e9d0b2e196c7bd824f1b12367c6888e55066a037c3fa880b10120244693886503722c6402a82cf02a2076c41d85ab0b2e355c58a896909621aac65982871a9a352c0d185cb1a721f9c22f4335926638640ac42879d9e11ac3f38aeb1a75093e69c843a82b31d5c70d894b1d4e0a1a06fc05510021fd43558d811966207c06384cd08b621246e08dcf07fe0294725891f101620240488d2710ca06e47908b191dba217c3388d9703b63d440988b091a7205645308f1b08762aac50087e7033636247bd8cc91eae367c311874f02a634445a880891cae386c74e89330eae250c32d84b8814b202c40480911a4e21940dc8b1910021fd46c08cb3103e031c266845b109237046e783ff00aa3b7442f86711b2e3d4405285ab16c2169c2cb8b151d3a3dec4b48b091a722bac5308f1b0876124c50087e71496066c6c48cc90aa61c0c7ab81ff1b3e2d043a783f91a222d443a189311cae187c32d8933049e2c643118e9d1e42008c0108de106d239847298e6b01bd093e12782d915be0f9c71f424f86860b3a06fc9150971029604880550fea076c40588091a4e21940dc8b191076217c5848aeb14c23c6c2498a0103363d5c0a9839704822f12048c0df1682332440087f51b0232cc40f80c7099a116c4248dc11b9e0ffc726891f16223b7443286711b2e202c40481db1ea2093c31180911e420d7c5848d3908761d3c6c48b511b3e344472a89330eae24e448a894312aa3d445858d4b0f0220f455580a51ef60cd21b8c6231b2e3d4425c8df71cd639546888d9f1b1225541b3cd4b14450d7e3118b411b0232cc40f80c7099a116c4248dcf07fe393448f8b111dba19c46cb8b131cc61fe430c8d2d1d1a3dec69c8b1116261fe421d874f1b122d446cf8c051a2213f44a083359d520a1a048cb11162e03343fa81db13ea0cd458982e308aa14246268090866b1e3c584424f81be20043fa805510ca217c066880b10122c644fa824f0f1e2c22127cb191b0232cc40f80c7099a116c4248dc11b9e0ffc726891f1622365c5898e630ff234b47468f5516222c4c30c8f7b162e0b8c22a8c4d1a861fe47318b1913ea3c7c5a08cc91c9a32cc76e86711b023d4452481a5059a1b2c12786cd086a34e421d874f1b122d446cf8c051a2213f44a08ea9050e3d0c7028dc305b20fec56f81a707ce2ac44db83911426237a143cf311e8e12e206fc8010fea370402a886510be218c066880b10122db43f380df03b6365c58b8edd1b0232cc40f80c7099a373c5888e4d08b621241ff891f050e33442198671161234e452d843b16323c846c48d9f1a223954499835f1ef616f423b859710623a6c545814f09460cd40298781148e2c2c2a9816d09b90cd619a8b1286bf39343388d81196610ec6c48d9f1a223954311897516223d441af8b110866022c2d382a51aae0ea21afce9d0cb60dc473b8e791aa61fe41af8e6b1626252c3c0894f09723534460836712290dc674e8e4d196610ec6c48d9f1a2239543118b111ea2394c25c84fd1bee014c3c088db0eae39ac58e8d4d16a2398423582e3013e0ce21b3c46b1c310ce64608d3c850f2c2452d82b5163103f6729894b1aa639aa06fc7e710ca293c2a9872716222c5c5f08b1110ca1f9c3938b130ff2370440087f51b0232cc40f80c7099a373c7268e631a5a19c46cb8d39087636246cf8d1109fa250422d884907fe247c746828710c6) (ReplayFast.packedGroup 6 0x1fd456485cb0ed6206c5e0487587020e1455348659cae39ac48a48638b2e1c2a42fcb190b2e2d5a420c8751d690e9e1b58451074d1e463c88b090ed6327a3eac2bf09c6134a3c8c051162e2a42182c30505bd1dc62aa8493073109166d682451b551d3e011802101a51bb60c2818702b106560c9819502b110d600c801b01a50a461398ba6837329ac0dc427f962a14641c341b9956e17c4273847516a506867298e8101f9065e0cb8b17018a0a4425d86ed16223ab458d85f713ea2964544827f037210d458a81a1176d065e5898b17052203147d281971629190e58d87f5144d065e0628b1b0bee27d464c896f12e20d5c46c879108722c440cb8929184118ae67c821e852307641488b11162e10cc70e45898e9e367a148c291162d160e7c2870508931a141c389b108910e1e342896b13bd0a4652c85bb07021f541c38477052222bc25989f50b121e8a1c3c38713ea160c46686431611160e1c387d50b762c544fa8b090ee235ba1c3c3810b02160c249862b162a0e1c58446d596322c243b58a5b0e7a306436a47f79f222c4a3eac8ef17ea2c4a3b6c88d1d4d1d5e3fa8b1a849b395475f8e6b0499142e6cb850a8e9f34e43a0474396220b8c1a381548e731c843fb842c8e43377452947079bee250a381c0cd10d11b9652c870514911b4e74c8f128d9b115469746c18f1e260433c89f7055516de2db84591de51566480855881fb395407e450b9bba142a35acddd1c81125e2e384968d670be425f46138142184c43446a9900a2b8234ac5691635195e06686c30d8237f43c88e2c81fb24cc07e464b94e6295c52546418ff2396211bc89b046d184e06686131d8918a67008b1a836b06d456f461f8032278a2e9c5d316350aee47682ba8c0b124c2828cd10e4d02ee05d8b0a86f3154c2a083788b9b2c6435b879a884f352c5858367084e2d1a2e5c717005e2aea2d8cb0b0f9619022d6cd970ce238622ccce5b0acf227c66445599ca62d944a545218ce22f8a285cd9f09fb19c4688435f86be195a11ac095046913ce2db85ad164913762288dae89af2c245358739163e2ec416842178a82085a25cc7e91d663aea258cb571a25128e2b7836b07c1030e43d8cbe8077030c01d44718a86024a229c4770d2d1116010801f0032098c43d805e85ef2c4c2a082f6886b1df452443798aa20de4523442b9caa24721fcc051136508d611a8c6887cf053434b82ce87c7114471843cf93462c521b8c37116110eb63af8b2886e321ec1d64149801e26e40a443699cae1d5a1afcc9b119d0d262698ba109ad0d162ac8b10816702cc766434393b62c6a19ac5431a0d0c76010802316260b8c22a888e85730b2c25582b88577230c4c74219962e0bb4420419d8b7606720adcb1b0c0a32120acc6b5173e2c443fc8b1281a7034c1b48b8c814b03245ef40918aca159c20c408396220b3c24a8154802f13940524001901620240488b111a4e00043f38aeb16110006400809100022c4443285c71016202469381b91632076c672808316260b1c15d800101222c44432815b161620040418b1317fe117416380a10b8e202c4048d2703722c6442f81db09260c941698b170a420c7400b838302d6056410c42bb906a154c58b8dd508f625f20acc4e309a9020e3fa88010ce237046cb8d8102b633241b38d891b3e34443b284cd1b9e02447258e551266020c74e845b10920ff448f865b1622219440588091a4e06e458c8b0b0c463c847a887810bce2aac5ed8d3b1ef632cc76e815916820d220adc80103b62552048cb17100200042e38083162a024458c8ac313ea2194405880903b6056c35f82ab12de2314050895519ca114448b8b0b0d2a1e046ea870902d627a20adc091163227d443280cd0866056c01b8b71005a1d6452d8b0882b7020c74e88010fea36046598dc101222c644fa886510c6217c0ed8809101600040ad8b6d0d4a10cc75980cd103e031c266845b1092373c1ff8e4d123e196c76e85c7163227d478f86711b2e3d444aa8ce508a22c2c64e87810ef224ec5898e630aee25343fc8d2d1ef6394c75f8ed508de30cc4b186571da23aec75384fd1a22367c6c481a5887639d469d415b8b52171c4fa80a112aa114458587810ef228bc5898f1914da005c10c879715da0aea048c00110ca0334400880b03b60244249832513ea2f6c16981a50b8e2c5c050895519ca16a4219845117a22c2c0a7816b09e232545a5850b0e0e20c42898c1c8123202c404809105e2349c0298b171626056c1a3815482b7200400085c710162024048805316262c5c22682590106219406681db02b61afc6f980a119ca2c2c6ea847b02d627a464a8b4b13e6293c4ab8a151061056e400800110162024048805316262c5c76e8d2705e2020c6e08865019a1fd40ed8b2d169e0e047bd8b130ff23a747268e631b0232cc40f80c7099a373c6968e530c46171c22d884907fa24dc32d8f51092e2c2c6a5815b12062c2469c8a19107a296c2358d891e42309427e84b882b710cc58982c70b8e11345f0833d066a1abc1a28099169a056c6df8a6c82ab10cc0aa409181222194523855300022c5c58982c71002171c0ed844d05c62f846ac833d0d5e0d1419a801f013227a4536816b1baa033435f8b69169e056c6df8b4c866b356447386b7014b0594269409190ca2004405880903b6)) (q (ReplayFast.packedGroup 6 0x18645888449036e1a9455b8dfb0d961e3c14a8a850b9e1b3a0e2c493040506de5698b0914b621ec39e876b034e160a014cb17011e190c0dc8029144a212a014cb15162e023c060864306ea10bc0dc8b0914b61dac1aa873d10f600a43f98221089a238a014c16d06ea10bc2a888611c7209cc3d38353077601740278f931a661b340db802916223d340e2422196120b8c25f8b111f0a1c120e7cb17011e030432182210bbe176c1ba81b91612296c3b58355197621ec3f680c51d7201ac1898c5904e6066c22a804f066e046c08c84eb1d2a176c2a882f505f612fc249870505aa0b2c0b481b715fa073c2794221962e023c321837503722c2443d8dc5019a36140658a251d06152a0dcc0c116122c4c0dc84930f1d06e6589822116262c240608981011e06e42c38ad30ed632ec39e887b0fda21a44308b3b103a2062110c16d161203043248b170405081e21c843310ad06e60608b091626192458b8ab91629065e5888e4b096d030658b80c1011e178c321414d859235aa0a4cbaf034e081a060c0c10c86023a060cb090e4a29ac11088cd0e7a2b4c060849308fa1ac2060c19716121cf443d87251f0a29ac11088cd00622c4c5698b17011e150c7b4814d0ed6069c3cc803903720dd44b6838d0716346c60f8d0b0d3628cc0a484af018106e65848a6b10f61cf40d38f85011e07640dc414d8e7a2b4c2a18f690b7a05b453588cd05e21cec18183010ab61d6c0dc83750a66307c0a48a33029a30b20dcc73d15a6150c7b485bd14d623342ab858d037212cc4c8828f145a09fa0cbc72504422c2439e8ad31162023c58b80c504422c240188b1308660bb4210872514d61cf443d85430ed632e43cc81970592244c48588b68e4b36ec5884221962e088458a419383263bba348ce550fbe3a9a1d0c9a51d060b2a12ac7f118e1087612a8b14811f2c5c10e8b150442023c28a808f074217742a185c704da2c245a98569089f09ac05080c50e490876584808f07421fd410e847516321824246421d843a1a44227421d87422c242278b1114d60872392c45109d60432227c08f0b8e2d4c58483a1163203142b4871884db09b4227471984d6317a19ac4750b8e0afc27183348df3002c42446e58e322704560863512922cba360ce4b16222c4c73087b51cb11a461d0808f1e521fd441489988d130b3c15f80fa8caf32cc767433986722d4225bce550fbd0e8658d8657011e12dc24385bb0741195e0478b1b0bc62c5a230c4611de518ee3cf8cb28c57178c58b46278c9e1f121c2c26b0df1036e3928b50811f2c2404780db16362c5c22688050aa20b1c1c48cb9092e2b84249848f16321e3c1c243d987b21fac3154613858e348a2f6c9f70d490f4638c89c107a112de1c08b16811f023c5888b091626036c2f688ef0ed621ec25b876917861fcc3728b1918822c5a25bcb13163623e42498a6111de1dac2aa87a3014212dc0668613162d17b606d8b1b162e0e0431d80db16362c240478b170b7e189c58c84770bd918ee31d8b148c4f2c6c588873d15a622c457c46138bbe176c2288d16811f036c58d8b090c262c6404781d912a9184e06d8c41162d151e3bb8a7d17dd12de6a88c5912a912a60508451107d112e3bb86268493092458343e3886609321e8c7d1124d081658c859710be3b4a047cb130fda1b045898b1714b61cf43b5887b163616ec06284331f361e3c249808f05d20bbc1028deb0b090b6e13981f7059d06867308b131202068206dcb09162e036c16d887b0ed61134584849710961544163816d0b8e2c6424984d3158a02e439e8a5b1ab23ba44534385858e154419983891df90b6e06d849716321924584425587020e144cc424d98f62c5a0d9cb17018a023a06dc0db16121dac64f414d895212da0a2c9fb15cd036e0a28b09162e1144050836b1c5e1dac3fa887b0c26171c020816d04d6012437880da828b2c4c58a8b090ed6051464f824c828b2c240d98b090ed621ec3fa814d162e170c64c8b130c922c642e38db508a2206c12a8b090ed621ec3fa814d162e170c13580a11f0204645898c9908a2151c22586491632171c6da816d0f0a0b6c2498a370732153c0a2870a85b72c4c0a68b1719322c243b5887b0fea170c228881b152201242e38db50c922c645e78553073216a44fd4255962229843b888f8849b1e4412a8971049a23e4588826b0c922c643b5872707a21be212ac2550ed61fd443d82db1406280476c42db962e192458c876b02da1c9c64083d11a610956588868911f109363b58bdb0cad06ce3b58c9e829b2c243b58c9f16262c243248b19162a38ac11d876b10f61fd4050814d14c223bc2aa8b170732170c1f1414d9966207c6648c1b11e22d040508b131612192458c8b151c5608ec3118f210ed621ec74e8f311cc21fd47a88eb3162239341458d3908be1d043db8b170e52170c54883e308a2012416d8f6d073206cc0d58d4d04aa1ce4696891f0cb63b7412684330aee26e40a6849e849b3dec643824d10f620ac5d3424d9b2e1a440d0824c90371c045f947af889a17d23aec47b0f5d1a263b587f514062804761465794060c940298c3880b3010402c80f887a32c5c3fa881b07a21cc40a98ac90b962b6c56b875d08a221d4681876b0d12059c4208bb71be2033432b8a931c5632344ee85df0bb60b740918a6e9037) (ReplayFast.packedGroup 6 0x161a0c6c01b003e0632009cb17001a004a31ccf4b0c7112de7a484b689533d2425448cb9e9218e2462cf2512e5230e72b893290673d4441944af9ea212ba25fcf51097d208e7a8882289e33a3427848bf927213c232dc65b09e122f6746893a8f6f24e449e406b80d61eda45bcddd0f6d22364468942915f223475448a79bee3aa23e7c26310d11d863b08b1a85fb0bf458c408f853e023a3bec7cf161d09e624382788a9f1df45874307860e2c4a210c00f0841107e2a7841e82f305f40bc488f87fe1562333cdcf11fa15621abcb0f06ae3b6229ece2509450d9633382cc839714f41b281ca9117059460642bb85763c22429c0530c0d1f364298752884f171c0d14407884e101a3e4c7c90f9a2b92055c2c7089a348a054c165015202ac1184471803e006c0b1847090ff2c2c0b180b10bd50d0e58d89f50c120d0a02cc0591615121621084510142121243ecd591a121a22437ceb307d62aba3a4ce691991178e31185e28ccf1d2433348579636215c43748659b8638143768ba91211217e58487330ba10e3e584875f0fea21f417f8cc3071e298412583e70f4a364a392cf3100da1c9242dc0a10b8e328a24ccb1b1586126242bcbf110a1214e3a7819511811fee58a8ac30ff51c962338f1f0e4921361638d5890970fa474e484990ea067a420c50b0fc9101e6cf8406907f188c78f477f8efe23dc5244661892627d4330483187d639221d0c04d07411c764ce871c904b006401089e916c628422a4c76b14be1c9a136c54904d9170602a8e6088c3150c2f085c108c1208649588248efb20243be88688fdb0bc430142db903e36040638d39087626146c48b090fda10b41ec813105b514ae2e389e88397137c29581ca8f9f226c445418d80461f3c0c6404d9626154402682fb0769207658c85270b99206e35b8853059d1fce6c08d3905b6344433847ef9d7610d46eb47ed9b0239043a847eb83b619e2309c44d0e52184a30fcbd70c3e000471940b780860d1c05b430b961e0c2c58447df84c608523edc553195232523e8c4d3173a13423e2c5530d321bfc4fd47a788f632ba3c8c3f309f11e1664c896917fd1dc64508893120d1dbe13983f88e9b352c3a68b0a86171d8c1f3888114c2092c33b830b0cf22f0436187a5081909166c083fb07ea091461547618a6a36423adc8ef0a8d1d4621686708e9b2c2469c883d15051d165ae8920832f065c75347418e520b2a297c7410a5d022612080888da73d243694741829e2e6a39dcbdd186a0fec5dd890c834b207c0d2472396362b7439147399222216a39bcae1089a238a392cf491e4a3cd43694145828a0b2a391c96910a11c662378df71a7e3a9c7a48ebb171e1b4e2a58b5e8da33a7436042a385462c42367c4511b651b3671383168d9733245a082da832f21940cb40ab815617ea034cb150e4e04ac03446a589660b9a34dc029161d1a465b88c67181d1a3669c843a8c733d443a846379e921c8a2f1cf1f15f50bf65848c6d13360bf22e7cb1111de2bba13cc49308ee09e2212c43317361092034ca5b14c22764034425d84ba39322adcb090ab629a43b345c596362b547ba405d818a01722dbc49308ee2e5a265c5270995161e23e82e68b073aec3768dd68aeb34e4080455b96121a3439b8575175d13ee79284fa8ab3398458989371d02247a2abcb111c961a422a5cc3312b913ee6198f3a89e73b0476b44f19d7e24fa264cebf1dad11a641084688017002c234445b88b611a225fcf7b12c912de7bd891a89673dec48c44af9efa2592254cf7d123511f67be8918889f17246b6419390622c62051cb1909ca13240518afc830b06140c940a5935e1f6a009c013014911260bf884c84db17141364421802212a21f1c3e3162d0e1e1c38b14883f177c2db43518ec63d7a0bcc179083d0d361a6835082ab055458843e793162c3a1d6c17f03061d821c5c1810e890d4e1d68b0a866f132458c431386262c3a0aec1dd02b9063e0c78b0e85b701ac3a642b988f613c214ac17d0c6d07162ac81a080d710ec3a04029805201ac58d87f5038a2c2212ec6591a99092e6298b08811f2e6c15c4029870a023c03587ef162a2c5c1b5808f00d61fbc1258b110052377c58c424b811e01ac3f78b15162e0dac0358b17011e1fbc58a842f199601ac58d808f0fde2c5c58a836b0ac20314217802916322c2443d876b14c22bac1488555092607dc1cc85a7143d08de31c8cb280d701ac584411388a2044a035cb1700522c64035824b1881073e43f8a5d0edd06ae58888ef039e0b420d3c04101f101ae58b825d034e2c2458b825d172a16f40148b1908ee1dac11b8b11018a11445488f6507c601ac6d9849f03c206ac1f3425d846e2c4412e8b16851f01fc368423784d62c5c0628029163211dc2de823700ba339c110423780522c6423b8b0914c22c4c477876b0aaa1e8c58b80c50e3108862a886d2839f157452a406b962e03142288db30b760e64035845305b5071643d876b178506e627d8d32836f09cc11b41a78bbe176c06285bd08a225542278dc70ae2157c4dc40c18cb624f2014cb17018205b401489f5038900a6047864300522b4c0dc855116121cf40d38f690cc6139c55b41a796221862060c08f0182190c0148ad303722c2452d876b06aa21ec39e81a719763ae40e78c5900d60c4c0cd86d9113a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0e06f8b0f02ce02a458d8c990bee2c6458b874316221fd4246834303162c221a1c54112521adc2658afe83172c3c3fa80df00522c2c3bb887b0e06182a0b3cb17070202a206fc0a91612037c2b48b1707022c6a06fcb0f0052352c69c837b16162c2441e8d5b122239840548b1104a639346e08cc91682396c45b8dcf123e34b43aa877116361fd464c834319020c4c58c8f2105fe365c27e8b171dba32cc3f28753111a1a944a6818b161e1dc458d8b09015232643aa8c81162e124c3fa834316322b2442885c902ce033443d85ef04e62c4429380df0ee21d5458d8ac90152326458787f5095a2c240148b0b162e059c066887b0bde09cc4288b1314fa290c4d389a9192d037e7598cad0e8e037a0c5c95108de0dac48a84b881bf2c3c3b88b1b0fea1d5458483431e4200a458580a91932320476e8d391682352c1898d97107a33246e082ff19661d4c7308e4d06f6356c4888e5b116e373c69684fd0fca22345888253123e1a944a68b171632188c7988aaf08de34fc3698afb03160dcc1bb82a301bd1dc60548381162d1d560548b1506d62c5a305cb0f00522c2c7578c9f0c151d1e7638c9d07563e3a1d2c46f03c321bc0c340a9962e031405440db9dee2422054cb1716221d1c58780291b821ef40f08b1b161215a46648b0b062613f47268d4b1a720dec41e8d5b0e72373c2158b1104a6247c3fa83a506862c643118b4110f617bc45082731b2e3c847988777162e10cc76e8b131cc229f43f2824d08a2300c178877914963a4c32582ff19a2297c3b88cb301521d543e68e9d01b60304420474785c6350a101c0c11c922534237895b1a7e12bc465874683c31ef4587802916162c4430c8b1314fa1ddc58b8b090626257417881e1093e3a4c0b587e3040525765888b17086609323f1cb0f10f600a458585bd0fea35cc2f747bd962e2c442198cca8e8f11f4173460b84e6339a0c3c7e51d66061a1d2c3a516222c5c1718d428b2b1ddc3d543a5874a2c6c2ca8747074a2c24587802916162c4c58c8b1714fa2c54305849315711d1e1d28b1b16222c5472843a5962e2c4c5888b15087a2c3c0148b0b0e8e0e943de877714fa1f8c178877914963a4c2a38a01140633446d480c5161202a605084510b8e3abc1898273015232b429e47e3962210f41264595962a165460947bd962210f4176824c8e8f2c3c5898b1516321d1c588843d19951d1e3248b0881f7171c7c780fa805b00b419f45f58bea2c5237ccddb0b071db45dc8dd689931f9c3f1412b9a961be41fe89370991020677b8e530b0501a658a812b16221de421989970f020a8c16b84ab010227ec0344581892627d42c0432d962a2574196464587a21d1c3de86450d4d005e47980170926071a4b2c2f10e02183a49dc115127520fe15c8ab28c7312cc465883f0c7117f627285fc92c72a3c588495d939a1f62124c24915e62f72124cbdd186a3b1c76483f5121a27141244955959e0cb23f7cef701fa160e4a68aaf12a9061e2c181870fdd13261b38e5b1d661ce46e78d2d1ca6196c2648957929a255623789508e7705c43ed44c99d662abc26483fb07ea3aec10f873a92a33cc4311854a908325347248840918b394c462494f941a252e57e8bc912930594776494393423aca143cb091a720a1a4a0cce30dfd08ce0b28232927f0bc404f47d782e21f4a27ecd970fae13f23f7ceb31d3a2c5455784c90fde2b0249eccc916821d5249dc6b708ea024c7b08b6692732fdc1e3492796160fec5d986a7124e006c32283c719de05c404945839d3a03f43f28e9d162a2abc26485830d4d24ce58486350f962a343ce492b9cb6240a462c8a51bae2312494c8f31e2524763118f3101fa03044a6854b08de39246eb85c711e6034a462c83111891e763ce8b08923704e470a49198a722d9a3d4c5410f511e7631a879c848f1c1c123888c86970d2c758476f97d61dbc601432d95ea0cb449248c19d660fac6e547d786ce352c5858b091a7220f472d8dcc89e711bc25cce49097213ca0cac937123e1d3c0ca88c10e4113ee27d87d6806700cc685469380a636da19cc6930351095e3a7819504ae0ce241fc83f15f5062e74e81971d76062a31bccdf0c6d245674e819680171d9400549139222002a485c8351c9906360a8801f00361adc0c641618046006c0ec826b0b7e02840b049038d6a13f212bc74f086a095a12ece611626065c6eb8dd104ba1f922f9c46f1205062e74e818a848b398c7598e4d0ce2365c68885f31d662f7461a82451dfd23662378aaf0992091446c4423962e0e042114909955e2312481c4570bc523b67308b131bb6233a462c94d108311bc2a547d7918a188c36947cd9b2e1c1c3e688ce81b72c4c6eb81971cf2065406d476d86d21db239dc8411bad1a963db8af3117d152e69f854b0d49062e3eb818b0e75237e3ec89c71249065e73081968d4b12fc46586a48faf3a7458a8bdd1ce61cee730873b1625108e58b82e3084507ee53e81fa814b14643eb80a491b30da43b68eba91af1f946fb8dd2919f1c1c740888c915f229c74088ae8b0f1c1c6eb88cf1062161a468cdd71d021db2452c3eb0f6d002645280088b1315d42c443658e0a0d92467c3eb01811d4635a875086cb316c1b24587929a11bc2c345e388ce258425782e708fa232c2f186388b0f34fc2a584a91196) (ReplayFast.packedGroup 6 0x2c3c44c8bd900362c2450d80c5030e024c23280a7162e0974217836b1995029e58a8295075a09641034093830e2c241898bd918ae098c58b80c5003e006c12e8b1908ea1adc0a8828701160dac2fd8a950b4e13fc10580a701250a1e0878b14840f081c72241879b823db45848d390c360dec47883131b0226146e78bd906862b6c56b8b0f18ae21dc4a988fd04c61d7c58b80c511322f0400f801b1dba09740238add1d663cc42e48b111c9a247c0c38b1704ba2f640628b110866011c1438b11162e03147bf4287962a39144cc418796323c8440e862308e20ad41d982a51a96061c7308e9d06ee3bdc6968e531206253414387e50e310f1e58b82c71f3a15047968cf0875b2edc14a4343961e220c62b410f961e29f46d88aa1021d0cc612e8b17161e36ec5888653163220fa188c9bd137e2492170c1a506860d9a14ac10f161109d6042811501dd043e56d8295139a2b5c4e7825d161e22640238bd90b92315c50d875f10ee33fc31280cd0cbe29dc53488e9133229dc1708441162e2c6423a840f09ce0f1c18882750f82043c53b87c102e217ac2288330821f0144327817117ee17ac2288ccb0a7e2fac1e082cf021e335c5ab431188ea2e0469081710c4e1b3a14ac25d161e22645ec8b0918ae286c44188770cbe0a5418886690d8a31aa188cb0f18ae226450d80cd162e0eb418888ef11750ece2198475058e1ea42268b4d0d6d0eb6587888104c61d7c44c85c9054e231c1d983ad05b21b3c1a981aa875b2c6423a86b70b9a140c4778a6309b61e2c15f83ac8767336c40e4311963211d444082630a4e10cc66d881d05420c441678ea516ea2d5a14ac0cd162e011c5ec846514d6233414a8451150e1f740e88b3b0e890d76062842f01dd0b965a08cc90fe638f40148d4a835f045c763818703ee06bc61783b306b902de07e82e50342392c22e80b6878f0afc34b84e312710eb623a80931a422c8a12ecb0f17b222643bb886109d2097454b8b0f13da23ec3bb872707a22c44726850f1dba063c659881f078e36040638bd9113213a4066886114fa37040238add1d662b6c56b8b091432192443b89770f26261458c8f21075a373c15a8923123e27046648b411f4e1fcc212425d84ba2a840f287270f0230546be425d87a22c44726850f162e10cc76e818f1966207c1e38d81018e2c3c5ec88990eee218413184e91b82011c56e85c9154e124c3f389f519922c647908b410d1e0ad42ba89851b9e247c5848d390fe6220c43b825d1d3a167438583a684bb2b6c56b8953107a360440f80c70aea26146e7804715ba3acc2e480fd0cb625344a8846f155e12e40c38c9d1d320972212ce9d0fdd0f462f38b08878f0c4c58442e5834203f41728e4a86ef11ac72d834399662ba4664433189fe140442342ff8e96065c036418787a2061c4834287955e0f441e3882e80b7235c3694047962e011c1438b1300b610cc02382f10365016e4778b10808f0a1c5898aa305fe011c4f68b0e808f016c58b8b0b161e0cc417f8b1115322a8c43a828716260d0c58782ff050e2c4c023847716321924584404780b601a458b8b0b161e226c6e08d811a9a1d9419882ff162210cc54c8add154621d4726850f050e39845898aa51d663cc456d8ad717b217245848e69179e1dac3c785490bde3b74659855314e61c9c58c8f2104c61e0c43b868d19a2188c6468ddf08a60e646af8953120e261469c89371b9e11ac6968903117a1f944a6870712b62abc2378d3f1196208c17388331e8a2bec5ee8ebb1bae3a7404582a3008d0d0e367807908a20d0c584878f00ce07dc13543438ae612442124331962e031217fcb1700b62c4441440679632265c102405b80b6031458b405b80b62c22023cb0301de0b3c0238067058a37aa02dc05b161e0a1c5898aa30f1e3ccc17f8b15119a2d6c1988b0f162a06641438b1315b62b5c5ec8945128e197c67f88910ed62182198c8bb1f450bfe5878aa300b60a1c589878f090e3ccc1b781df03ba331a02dcb0f050e2c4c551805b11f22c2202dcb1716322bc2016c05b005902b60568c50850f2c3c5848add0b722a645518b1710ea113414382c70b921dac35980c516562cb42b98b1114c223e40e3887c85331a6c1898b0a850f2a645518add0b92212458b4253833e2c5a014c029161d08de5848d3906f639d45858b0f0ebe20f46a58dc109fa142c664823708d5062e5848baf0c4a270c3e44187878e29dc322412b9bb604aa0b3c1c51aa6394a095c7071772223206fcd4b050e2c2a054c18708dd01a658b8b0f00522c2c0b38b1b0eee02a464c806906d62c542bd8c81140236a40628cc90bee2c647158e9d01be01b42e387431dba3c843fa8b110ff239346e08b091a7221ec18985ef0c1604ac14c89290662398a034c34301be2c3c0b380a9163632642fb8b19162e1d0c58882e31dba3c841298e4d0052352c5858dc1161234e441e85690626062c30d8cc91b2e13f435b87391682373c48f806919023dd471587e905fe1724659892911e61d4c5bf808306d20a846f2891d07223a72034cb0f005237040b38b1b161215a46648b0b062613f47268d4b1a7220f430d87391b9e10ac5888253123e2d046cb83431dba2c5c0548c990bee2c643118f210fea3cc406f87f90eee2c5474f82a5118a1f941b48e630ea632cc17f83e700d1)) (q (ReplayFast.packedGroup 6 0x2b243894225818a001c5898add089a04dc1638bd917fa009c43a837f021e2c542d58ac9163220ec3788225017d02c65898b0b0aa2058c65a8cf109a601dc058421d96260b1c3e2420f826e001c58986fd17b2043c06282c70dfe07dc2a98835165a2c420fbc763161104de0038b13058e172424989f516323e3c2e48bd915ba001c2498a0314022c5c0fb8b0b179a2c3c3bb889900620334589844d026e144c1078a0317b228042e48add000e124c4fa8b19162e07dc0b58b0b179a385a107cc95105e0fe432e42078706378a0fbcb13089a0b1c187804d02d20f0c1ea830c835f018c71141ad8f5e2c5a0d5cb1308ba0db460182ce826f001c58985c903562c2c09b81af000e2c4c16381ad026e06ac58584930b921ea426d85531e3a2c220d7cb11035e15045f08b16835f124c4fa8b1909c6345434c8b0919a23a82018cb0f113200c20d6c4e313ea2c6209bcb1715ba124c0038b13058e172422681ad026e04e41eb8afd045906b617881ab1616124c0038b13058e172419e85d90aa601444fa8a411632138c5fb869f11322c3a0d5c4930b921a5c4fa8b188323230422b818788ce258425f863905cd048e58b845080af3c8458c8d2d1d66015a049c439085e024c58a410f86d6087205bcbdb0e1902a658a829d079d016e23a84710d2e016a053cc3511823a2a04ec3011875024e58c8b11119a06b202dc03d059d01666c08795018e0d9c4c28d4b16162c2469c883d1cb61d42003c0071611015e3f28707117e25341d2895080672edc4cc402d8856059c32d894d11b22542003cb17161e2f643b58007178220aa003c05b00b22d04664802d161600a46c08dc10eca2c3c003805711fa26146e786491e422c640238add1d6632cc3f98931012600cc74e865b014e0bc4380824d1dba12ec4a68e610139029e049802d161600a46c08dc10eca2c3c003805711fa26146e78059168232cc66487f312622b7475980331d3a196c58a86491e422c643b5804715b62b5c5ec864b1dba25344a8846f155e270467f882b0bdd02760548950806700b45858b0f000e01643248b190065024e6e0802d161600a46c08765161e001c02b89851b9e01645a08cb319921fcc02d842b0c922c640b38e9d0065016e7268e4b11de10cc587800717b21dac0628649163200b458585c90c2e2bac2a98493140628041cc86971d86248c3678513059e00dc4ac4033961e2f640628add0d9e1724045842f06d6169c1f28033059e054441585ef018501660168b0b005236046e08d4d0eca2c3c003805711fa26146e78bd90ed603143248f211632011c56e8eb315b62b5c44d88730cf62f0c76e8cb30fce21dc441872711f2254c52b878d1622393469c8d5f056a247c2358907120610ac45e894d12a211bc5578e530e0e3a742e087e480af1a3460d8749196500f618181910079001e22880c5150e001a019c1f71606098c148400788a203140168b0f15b62b5c5ec8b1500ae2e2c3b58033000e19ec5e188e307c61b1436386e90dee1f9c43b888308721c04588805914c23c2c32f8bb714e6083c67f88eb0e7d001e0168b0b0a862b7402b851b0a2a21fc2e48047161e2c54003876b006617745c58461018a110c02d40079632001c5b940339616150c28d851510fe03142e4838306fe10142678b190d2e024c28980c51616150c5ec877d178625641318275059e00cc0b48c1081271b3c167837f070611440628543022e00cc59e81690782134202dc6970a26114406286cf167a048c344809d0abe1d7477c4057962a031402b83cb005a2c2c0238bd913322c6402d84330eea0bcc7728a0e80b700b45858057162a03141e5804717b2266458c847108ea172434b851312ca11444238e3500b32c445878769161e2c440cc876b008e2b6c56b8bd90cf62f0c36286e90dee1f9c43b8f0b154e197c539897f11a633fa02bcb15161e011c56d8ad717b20bc41768b110332015c44d87690bde19ec43b86c50dd21bdc32f8f0b14e633fc39788d3117625e44c187b080af03140168b0b0d9e2c541768b110a86172428b851d10fe0ac402c826a805b097458b802d17161474198402d962e00b45888433161e015c066860f0126097444c8bd9161217a462b82630a0e2c5c2198ccb04ea397c26785cd059e0a8458c4057961e22645ec8031948a2c3a016cb0f11322f64522825d014e2c647908b41019a00b47b78b5b16122f641a18b0f0ebe20f47258e9d162a033412e84750c461ed476e88991b82011c56e8eb31e622b6c2e4818f06a217bc087831319661f9c43b8d81103e33240d780c70aea23f44c28d390fe6373c49880b71dee2abc4a6846f1a7e1b4c57d8bdd1d76375c3f282ff1cc200c46a5402d96122c3c066825d014e2c6423a86231e421ed45a08edd162e22646e0804715ba3acc7988adb17b217243af8343062617a462b8d811966098c43b881f018e00b458786c50d8e31aa016ccc908a215d45438985162a3a746e7802d04ba2c3c0668b1708a22a1c58a8bd90686315c43b865f0bc22c642078adb087210cc2148a7d11de36c4283810f14c222ec4428aa1152e280c5008019054e231c3c58b3b0f36329409184e706a623a441c81aa805b391414a81af005a397c73086670d82392c77b8aaf129a11bc3f98d3f00b500b6163854100ae00b45b840a78ca62c3a049cb1704ba) (ReplayFast.packedGroup 6 0x2bb441a893e86db10cc348431d80420074033831c8443027406284770b2e3eb42de805d0cba045478982210aa62bdc6b08b0a8673045408b8ed2858b2b0c4fa85ca83af0e340eb42b38c36352c5858dc1161e01cc4818cc9113e0dda04ec09d162d0ab65878801113213a204ec09d1e660be46f4425782d6099c120881a8433095c32e415d95561eaa04ecb17018a02745888f3316b50276589809d16162c5c5878af10ca62c6206bc1d71b45027658980d7162e0e0404e815d162e0e04799821882bb2c444778b170b523a5c0ec85bd090e3ccc1b78b15070218cc5788b19005e2c4452c82ad1622121c79981d906de2c545788b19119a0e0c15f85a90b7a0e043198a59071600bc1b68b0f132a33141d28b0905ae05740a9896306ca17c45198769196e2aac6d342ad93e2198c049815313de106a06bc4871e6607641b78b15054e16f458b8af1070216a431980d716b6032c5848f2b090e0ce206bc1d90b7a121c799836f162a2c5c1c0863315e22c64153854316220e0c06b82c5055a0acc52c853707161e8c58b8af10a863ccc24385a903b20e0c1628e970b7a0e042c6859309da0e9c2d484871e6607641b78b1515e20e0c1628e970b7a0e043198cc51612054c0d443a78a62147a1d2c543090e1e8a1c5cb19070227c445143838b7a121c676436d93fa30dc1c54365818a144c71a43518c2a2c6a133c1d51e0105de08b8c1c82eb05dc0ba8266868b35d435b434396261504426433b90aa2c0a068c273113e0342198c5c711150c460ed880119c90c361318cf4807b032c01e4307999215d207dcb13058e11341db8f1101f50c0e20688f71e39005603f80148603352c35e8b0a85ff2c4458987b51cc2392c7598d2d117a13c41f586d08563083c584429d86220a744e187d8853f124c35b8f62853b0c4446f4295835a2c4a149cb11068a0a7c1a086cc84f70a0c13d885885232c4421982cb173600d43f04287962e183c6878da084d315446f0409f93b2298404f8b1084bb1cdc58b425781b2144a129c83d161506ee6c081ba845b0d940bd8224844f2b0c39989e71db62adc45884e71a910896693820f94761caa105c2f105c628820fbc02f0ff506ee6eb82570df1027e171809e835f0ba4241829283571a1c659416990ee135a0afcb19015a054419b413b90c62c6209cc5bd19c904de2048447027504a658d80070c41040e0818b1a820b26143334103800e21c205acb1b15861a4c6db880b12e212b2018cb0f162e02d458588991002001c082808b012e040c0628bfb025202d45858801162e031401887e7035a1acc584412988aa1ae4067822715c2012c3dd4105816a2c2c1898b08808f098c02340b5962e200400380b513ea09a474a86b3161102d658b80b51d2a041458c84930aa20e62082c6b31611040e2d38e08816b0dac58b40b39e6e1f3a058c4e51c1202ca003c007162d028e5858b910e76336203bca5b161101d65888e4d0ff2143c49b407382022c2c6a5883d1255011e62b8b0880872cb45884007800e2b7402180470b922c4c163844d00e60f5408283b50aa604a466e8b0b026e01d441a8777161d01d60038b13008601cc6a18b1080e7172456e800716260b1c103813717b201cc03a800f02be3e3443a8077021e16ac5888b1913f6028a03ac00716262b741bf85c9058e081c165804319ba2c2c17b81f70dfe154c02388a9026e2f64527803110c21bd43df878d161101ce56e837f000e010c66e8b0b0b922c4c1638207026e02c40078add06d62c5402380070086337458588a90b922c4c1638207089a04dc5ec88750b562b0c5648b1913f6053c039800f16260b1c103844d0a8204a47c68b3f1ab2041403a8c4f07ad01ce03b8b110e862f1404b807281630b2c17b86ff0aa607dc107883515da2c64588809f086600d4289818f12b1025e13185ef161101de09b800705ae011c0218cdd16162f6403b88f5179901de57b871080e706bc6fa40438b922b740038b13058e081c09b82f105f20b8c588807300861c445308b0880e72c4c57082fb058e02c40af86fd163213944fd8afc808f172456e8007162604dc112825d008e0bc41718b1100861c445308b0880872c4c163820715c22c2c2a8804f097605a42698043061e01dc0dd4043962611346e483df00860c1a023c25d044a03140038b13089a04dc1638cdd1616011c02586ff03ee2fac19d8553092a20d45884047800e2c4c06280970b922b740038b13058e081c03989fb1632113456182871ab22b0c112800716261134163804717b20a1c08780b515ba17244cc8c9904a502d659f8c4b1669025e0d68b1480e72b740038cdd161609741128b13026e172403985530a7615341438097106a1ddc58740978b562c4c1638207018a113458880691e320e9c58a8ac316321ca4165814f178a300c0d78097010a0f5c05a8dbd041501ce11280c5000e2c4c56e844d026e0b1c2e48333167e356426d84d1074e04e46328b1503560b3c1e1810300e601d41eb822d10e90a1e2a98add000e3374585825d044a0314589844d026e0b1c02385c910ea2a9c59a8d05050e20d45768b110f2e1c22143c77b0ee62edc2fa425d844a172456e800716260b1c10380c5089a04dc2a082f902522cfc37f8d5919063e341d384db162a04e463281ab059e0f0c081807300ea0f5c43a822d8b56))) (q (q (ReplayFast.packedGroup 6 0x16f40b6826516121dac32488f9179e09e45248b190aa62cc4668859703961e8c09784e100c2017c18d8317093e0a9c25a8d83041a01bc68f8ea300fa0fc41e4847280fb16f46758dd90862102c590405f86c22c2a001cb1700222aac54f8aad08662c4c171805f00fa022c58a80af01ea000c01b8ba3068e0a9c18d8d1f19a2228c10082830a320b444e585bf07022ce207ac09d00222aac58b8b0f00be2c645848a5b0ed6071c589807d01ea021454f87f503b60e0468c8be10aca1aac16783970d46052c35882c11dbd03d658b84330ae6108a057cb0f1012202c555809d1f522c2203ecb13162e2c3c00887f5009210cc03e8e0b084501f6008805f16322c5c587809d16262aac03e80371eaa2c243b581c7015e2f8435540af962e2c3c3fa81db009210cc1088565084501f6008805f16262c5c1718b0f0fea076c024843300fa0d1c1a086ab04221594211407d82a62c24587880910162aac54f809d1f5202bc0d4405f962e2c4c58780111012202c55587f503b6012404e859710762c243b58fa90e86017c04f81c717c1004603e801100522c2c04e80690cb22c2203ecb130c3100460248b17013a10cc58781250b2e03d4584876b025a220433c85c317b6055430c841f08ee2c4c32488f90e4e265c0af831d025e04ec5ca807d013a2c3c096812501ea2c2433c8bdb0d7e186458989970b2e19243b588810b86055423b815f06722f04139800d001e00441ad407d80fa2c5c587809d025a049407a8b090cf21afc30c8b130c9211dc3b58bc104e622042e18597029e317c19b407d80fa0a6c17481af18ee131c4568f5904a2138409e407d80fa0b2a09dcb17161e04b40928b090b2e1dac44085c302aa3e6203ec07d051d04be2ed834e825b2c5c0968433036504b658b8b0f013a049407a8b0900920bc47a9812d0826105c2fc412d85d20bbc23b813b1bd6165c2198cf70326007458181cb06da01fc097812d1736053c3518337028e37647cc419388ee04ec2cb8433040a2f14184814f01d601fc5cd4155962e10cc2bf81df02a903d609f812508ee027407a807f010a2c2c5848b17161e1ddc2cb80490866186458986490276064c5008a031d86397c5e2814f173606ca0c9cb0b162e2c3c3bb84330ef206ca0aac1dd0af2397209fcb17018903d60cd8b09162e2c3c04e8b0b0eee04942cb8049086611dc09f812508ee066c5848b0b0b2e012458b8433161e15fc1c6820d0422053c42a8533175a00d444086790db203d4140811719a2296c0c9413f827e0bc417182ef0ef23d4c5898deb1402280c09d844b041a3b0c668814f10aa0ce4077413f824a11dc0cd8b0b16122c5c587809d0eee165c024843303b216f42fc820d0422176c2ef8153029e090411f8855157e04fc4fa8a5b0c9212f426081c716260c8c01b8928827f11dc58b8b0f013a1ddc0248433027e0c2c44089eb02aa3e6c6688192827f08f412180ef160604fc296819283372c5c3948125813a2c3c58c86191626192458440798b2a2c3a024cb17013a10cc5878049005e2ab454e8b4304723d6c0598b0916320a9c7a981a90e660962024cb09070601e40a98049162e02740628b0f0c922c642cb825f0ed6098c2198cd116f2265c3028d7b098a2aac5018ec302ee04ec70784e3059e144c1da8959008e0c245858577083e111c2964049962e02740628b0f0c922c642cb825f04c21dac131843308ee162c19b84c3054e0a6c0928b17018a165c12f8261161e1dac1318019076a20040238ba705322f0c5858273180e107c0248a7f1bd6111c38a4125840a05dc1f3819b163211dc26182a70b162c5c0628433161e2f6c36b86db11c20494114841f08b22c2c3bc8576833702cc33e8a9f15561e0448b8b0b024a107c1144125888e0fc40924079813a2c5c58783830c922c642cb876b04c610cc0cd809d162e2c3c1c1864916321dac131843319a20adc04e8cd1162e2c3c3248b190b2e097c130826308660b5c501854f10123474066817103fa027458b8b0f0ed6098c4048bc30c922c642cb8cd108ee04ec19c809704e6280c16b8a5714be08e412f8261008e227444883b316162af420f8b2705ba29fc263829b00f107f60ec85bd093e2d2c2bb81fd088e116411442b7856e202c1f38bc30b8605dc23b8205076a011c3678b0a856f027452b8a5f19a22c5c58783830c922c6411c859704be09843b5826300a611dc09d8325153e2a6c55e809717861e045238273056e2c2c19c841f075a224459382dd045229fc0a784c7053601e2192c09d162e2c3c1c186491632014c11c832502fa280458283b307590c9658b8b0f013a1dac1c18649163211dc09d8cd10b2e098c219832515563b0c2e181771da60e9c58b8b0f0ed6098c5e185c3008e1b3c5854325859a2c5c587809d0ed6192458c84770276014c530806919a208e42cb8b4304c610cc3c08a471616154c0628339063a18b43d083a50715066e3938f9b0f3235ec2498aab14063b0c05985c316e2066c09d8117022a0c945e282d5029e2e6c0d943b5813a0e9c587407980f20d6a1d9c3a5161d0eb61c28b0a874f07642de861e874b001c40085ca87172c2c04e8b0f03b216f40b6861f039a3c9a1c1cb130c310de65068afd1292136a122cb1116261fe47318e4d0ce234443f28dd71b0216b41228c050fd2391a1b7c55306f2) (ReplayFast.packedGroup 6 0x95e4558b1a817b02f458d425180060c7a121c889163508fe5178b1a847318fc58d423588922c6a114c6091635089e00185d484433c6c58d42059eba2c6a0fecd41163507de6358b1a817302e458d419983322c6a0f3cefb1635075e76d8b1a8397393c58d41c3800631020dec003157106d67038b1a83672b2c58d41af80062be20d4cc89163506966c38b1a8347313458d419b8ca62c6a0c9c4651635060e3f38b1a82f72edc58d41698cf62c6a0afcbdb163505763dc8b1a82ab1a0458d414b8cee2c6a0a3c665163504fe3088b1a827b2b5458d413b94022c6a099c975163504be55e8b1a825b2fb458d412592e22c6a07dcad9163503d64058b1a81b325bc58d40d593ea2c6a057cac5163502765018b1a8123202458d408d8cb22c2203ec81f159a13340d280c70052360203cc079101620245178d27163201f416385a915c205ac3ed8f1d161101f603e880b1012349c0008a01011a24d450e8b08811b349c78e8b0880fb349c5758b0880f32c6c037c00318822c6452c82c70b521ddc0ed875b00de1ddc0018c41163217b43ad81db070211440508b0114b20b1c2d480c50b56166c58a88cd03ea079c6938c271e7a03dc2a9858112fa1a642ef8ae104ba0cf421481430b1d01be2c28629092629444a0406782f6060c16b81bd19323b7a02fcb0f0b320dda01dc37f08a20f0c148803a808b2c5c176843305e600be58b83c3049900ae139889f14222c2a008c5a71795000e04e8003162200440228b17013a03140ec802f13ea2c642cb85bd14062804555849300062c4400888ef161e00a40b6826b083e3eb40da8b090ed6179c5308ec30aaa311426c8513059e00ac4598b710386275a022cb0b0cb22c22017c0031622027400888ef161e2bac5844011802200bc58c8597013a076441d8f210006392c58b8dc1008a33243ca8d81018e11a41fe80c51626115402e8e6316222c3c76e8b091a721dac08089851b9e247c696805f1616352c039830b107a11dc3f28f311c1a16f4024862302560d643db894d12b6019c0018b11162e2c3c2de802f163211dc530876b0022165c0ec883b008a075c589805d15c2144412b40678aee10bc21b8429162a3a7437c84b90ca211bc2ef8d3f068a232c57e882302e20b9c4198f4515f62f744878d9d0d321dbc069405f80062c4458b8b0f002200bc58c859703b220ec02280c516261154027855104320bc4110402f962e027402280c51626115402e801103b2000c5888b0f13ea2964584876b0d66071c0488577085e2c5456185bd0766017c58b809d018a115458789f516121acc2bb842f00062c442208b15005e259c0cc81f704b61dac02489b102d2310a02fcb0b0776013c06c8f26808b00440ec8b17161e011458a842f06ea166c0458b0900be098c4408133160604fa022c0451612017e0018b11013a2c3c3b58a610cee2f0c555877f0c290116022857300be2c2c0b685bd061e2c4a022c003162e017c5858b13162202745878b090ed62984033804500de27d43ac406f83b22c5c58c85971f31019e02f8b09161605b458985510b7a00440ec8b0f00ce2c6423b85971076111440d4067813a2c3c5898ded1ea5017e00881d91626000c588809d162e2c3c3bb889f00be20d42a9806f08ee37842cb807904c6149403e80671f3101f60088b1300062c4458b809d085e2754680808b0616053c19d4079813a2c3c430800110d5019e58b85df00ce2a7c55e8b09162e2c3c03c86c5013a19a42ef85db002201bc2cb8003162211dc02f8777106a29d453d85530b7a07645898a6119fe19dc16e82c709b6134426f817119f628aa033c01100de165c0018b11013a2c5c587877700be20d42a98477162637840ec82630a4a019c0178b09061629840cc88770cee1dfc621861513be04fc03c8abb011a20443628211160628ac11e89d71a9101be02f8003162202745878777005e2c4c58c8ac314b217b43bf861519622f341138b0880cf000c588809d162e2c3c3bb88350aa616f45898381089a0b1c2d4819f00ce0e0423b80fa80cf2c6405e80d501723564709857306f1017e58787770fce0572008cb1300062c4404e8b17161e00a43fa8b0b0eee3384008842f08822c540178ac9039e16f402f8bd517861f9c41a8c230aa629ec53a806700062c5c014809d00be2c3c008842f162a2c2c3bb8bd50fce1fd46708b110882073c01788351786310c40a406787022ce403382af0f65019e58982c7089a0e241c0842f162a11044018813163222c407d405f813a000c5888b17161e00a458585bd002211042178b15039e2b2401787f5027e1ddc6708b1300ba012402f8b1700222c4c22a805d0b7a10dc09f849313ea2c64479806704e6339c49482cf0a9a14ec1c081a301420fcc5da406780522c2c7578b0880bf20d42a98c4310062c6423b89290c162c22024c38117fd004658b8b0f00522c2c58987770fea04fc00884550aee02e458c847705f60bd4024805d1372017c587887b1611017e4308273113208d449486b7065630c404d8ae080232c3c0148b0b0fea1ddc0088bc2809315ac2b68a66802338dc587400380922c3c00881db0fea2aac001805f00ce000c587809d0c922c22033cb190b2e1494010847700cd017e04e803700062c5c587801115562024405805313da2c2c4008a9f0fea2ab40ed80490866)) (q (ReplayFast.packedGroup 6 0x524530838682932c5c034802916162c3c1ac8b1303da1574584883d1a722d040ca8b151b82352c28c82d101a209dc71e861d0dde3322052c195162a2c3c125810d014a05f471640a5821a2c4c0348b5d032a2c541258e1f13be2c2412c8b0f033200a4585883d06b234e45a08dc11a96083c1668b17199205e432686311c7a034428c80a50cdd047603489df161e2c2443d802916161d7c1ac8b150b4220640c589cd03d104360348195162a092c70f89df1612096458781990eae21ec0148b0b0ebe05fc0c08b17018a07c40d082731132227c4498237072e1144050810d023a052465980d08343092c5878b090eae21ec2f74149961e0aac1c740d1832a3a746e08029161234e41bd8e75161620f46a58911161e092c02f88b71b9e068473089011dba3c8406282590292244c4478b1500d206643ab887b16822c4c3da8eb31b7611442788e4b129a07843f2846f1bae3aec2f782731132227c6cb8cc90142034426e893d0ea604340288249160e047448686e508da13ea12ccb0f00522c2c450837883e301a40148b0b161e066c5894149962a387c5878757161221ec0148b0b0ebe01a458c838902f223341148a6b0e7a3d3c3428b83103209ec0f881488497089c58b41dd9b8200a4203417580522c2c5678b1500522c2c034832d139e05d20e6c069032a2c5470f8371162615745878029161629f44778a4d116a09fc71641959626065458b80c50321065658480291616196403441919cce2c5a061ce9f162a0fac06040a992b6119c0cd82e71e4218da02fcb091a721d7c02f40899b2e148202ac46b0b22396a008ca650795000e02a8b19056a000a007cb0f0ed602cc4348bad029e030a001cdc100aa2c6458a80a9161600a42d38011001e2c4c5848b111c9629843da88ef1e62188c0b68b0f0ed62bac18b85551dba124c04e800319660a6c44085d104960aac5058153031a02240e68bca80072c3c0078e61015209c41fe8937161600a43388d81063e004402a8f211a722c2474f8b15087626146e78d2d00061f946888a650d96365c0c181688153003c589805516322c2458a85e7162210f41528b32806300a41898b0a8023015458c8b15162e11dc0de400f801e0dcc02a8b1904b22c5c58a800f06e60ecc21781df03ba0972007c0551632003c5858496801f015458c83731bbe2c445848e4b1dba34e41bd8e9f107a19647318dc105d2186c65988f108d20ff400780290d2a0c4c6a58cc905ca117c6cb84cd032a1c845a080fd08561d4c0c8400f80aa2c641b98ddf16222c5458b8b0901520ecc217800f07aa196441e8d390c360dec4788dc11b020d041748b0f1cc629843b1814b0b4e022c76e8f211d3e11542b08d3315d61444249839d01162c6401881a504c600421cec3b50de2030c135804f1aae07f41ce810a87ab2c5c0548b1500aa2c640a782cb019d003e58b837307662c54217800d001e09721b9cb1706d62c52054c05516322c541b980a887672c5c06240558766015458482c1161d015602a8b150ac22c541b58b1687a30b0404880f51a4d015658b80c507a22c4c588805516290f461d98b0905062c3a1d9cb17161e2c2458a83b31626076458a81bd0922289431e41e3876606f40f18b13092220da1d9c78f03b219820c8cf31161e3a7c58a835b1bb620c445283b308de190c0c843b39e422c6474f8b1506c20eca14ac2f111de0a5215bc777056d0f3e139889b177d0f2e6e08d10879328c415e8b66878327ec7c7439d9626144c1ce8f14876b0dec73a8d9714ca031c4c28671085a2c2c41e8d4b1b820acc02f85ad1202059c6ed835b076722944188956875b33245a08672827b13cc4a8412f881e11d448c40ef825e04f442840118b4e2c0c0778be5002103ae2a9816d194d032603f80c901d50e9e69d837a853f045c49d417592aa2c520b9c021003a0a7a0b7c17302de05d20f5c1eb00d10e3e03489d10dc107ee585877703f5073e4e781ce85e701a458d838f161d08de014823685cf0b9c17984b6874b098c36f80ee800723140018586848b01a4122421d94fa08721a4ccf10692158c05643978ab601a2015c89b00550dbe2a0836e812710cc049438d800e1d8217ec2fd00d109fe13f80688717166c2ce8b1a806300c458d438980d23b9c58d4387926601a20c3c1870006178a1c1c38700d10de67578b1a86e319b403443618b06065a095c12b11d90d6e37c819686b30dc4034417982f201a2145c28b16350d3e35f87ea836b040421d8cc9196615f40da4341930a23f45bb41b5836a21b219dc61716110986080843b19920984659433991de29845254325925a2082191ce0d032d0c76003832284c32c3c44d826114122ba2177c95b05de232c173c31d05cd0c8e0c1862084e32c2c0148270863f2c2c0148d810ec90c76259800308f90c6e58d880b0cfd0b161628b1a86230c4458d43178cee2c6a181c30316350ab61568b1a800f001c58d42038006080a05bc0b7163500ce0198b1a861f132458d430b800617ca004c00916350bce00184a885df000c25742bb85762c6a174c30b16350b763c28b1a85833d4c58d42b79d7a2c6a157c0030ba500060008b1a854f2c1458d429b87ce2c6a0c7c18f16350a6635d8b1a851f2aa458d42838c922c6a140c8b9163509967c48b1a84c314d458d425b9af62c6a12cc003100d) (ReplayFast.packedGroup 6 0x1ee06280031622233452d81b905e20162039c381033a1b3c589875b16150166105897b112d011e58b8dc10866002478f8b191a720dec584876b07f600642de8edd00e601645ca843300122c64584876b008e033436286c7188e1c14178878f11c611345894073999204540dd8095018a18640808d81162639844788985010a076412081e30f1e26040828dcf0dba328c74e89f7140e3cc45eb8b0b1a9601cc0e28203055620f4191404796121dac0ec8241008e13bc0628b0904c622042198274808f227c0234059962e0e040d78491144a123c46e81df00f5011e1e78b0a80630624584879d09ae098c43340098012070c58b4009801200c458580d90d9e2c5a018cb090062021c5d482831e42002406c8cc9022a008400f8019107a179c5888e4d00b22c2400185d7000e011c38b80b718cd01666cb8adf1b822c5c76e83651cc234e41bd810111e22c2408e8d81130a11a40018d4b00b2396c4478d2d0d6a0f2c06f87e516a2233c352894d12a211bc25c81970ade3a7208ec02900d2196458540878012021c01880d9022a2c243b58ce7077609cc58585e71622092c63340319a720024664810106f600c46e088ff11e204c45898087196601ac6e78f7100062c2406c8ce704e60eec5858379107a352c1d68e63120238340958ddb0d4a090404282dd012a365c08a876b162e3b740918455012a007c00184b910960472091c46f06422544790899907a2171c0ed800116223b8462a40319a720dec0048cc9020223c40988b13010e32cc035845f1cc60364234811516120fec16c81cd0bae00c47908ba9010a2c5c76e82db07fe3dc46e087f312021b3c01880031616352c41e80471c1a0d740958ddb1d3a03041b0813c810f2c2444080d90ed6339c139808681b3031458b408784922f02004cb17003e00646e080d91d3a048c0c38b1716121dac0f68dc101b23a74217800318e600244f0823114c20ce40cc88ef0ed223e40e58a730442060c1a888950536090c05980ef03aa1d9c4c4898d0c02021a118c01f00322c5c6e080d91d3a10bc04285a716220a941d441238b8e02641b5856f07b6048a043c8d3010e24820eacc73178603bc67f4187962e370406c8e9d07d22c4a06ccb0903da1a5469c837b1b02031c11484cd1b9e2c240f686951b0234e41bd80c708b60e5406c8f71161207b434a8d810ed634e45898187092e08220c3ce631626071424b83fb0182398c58981ed16121a5476e8d811e622c5c69c837b0ed6000c5858d4b1cea227c41e81d51e4231fc0e68d970b8e29941bb85ad06b612e42378321030e09141e881e883ab0fec06081ed1dba188c7988003129a152c06d846f1d6612e463981f306b5036658481ed0d2a360469c837b018e116c1ca80d9046e24c206ccb0903da1dac11480d903aa298418b876911f20d440c1816d0b8e08c20eacb0903da08a40b68241010a2c5c58885c7013216a42958729036e2e4c0ed81d5175a09cc04b40d983da08dc584822905063c8434a8edd1b020fec0018b0b1a9620f42f3805f1c9a16b407e81a101b104f64a6813c846309044d580990461092e13180970493000443541b78ed60d3c0db8ae8846f2c2411486951b021dac69c8209070908a600185d7000e05a40c187168413094c15941f396122c2c41e889f1a961a546c0876b1a720ddc2d6831d055907c65888a61064a17920f6cb17038507a606a81e88057008400c88250a5600ac3eb419d88ba06720f4c2c7089a043c5388d0480e32f34491817d1615018e0318071070216ec163844d07c1073600180d518fe040a0ddc6190119021e01c808683572c643f881f318e1052601481491615069e5d28ade834303f406041819a720dec5848c1b0d1a356c0c08cc8832b1c1c352418b80060d444cc41858fca375c0e28202830306ac1ec417f803a09ac0628513034d05f60ec85bf10490526587877704121b1c362806900062c642f68ad30e0a390c6d441258cb62bcc060411d8376375c767874f1c62352a086ccc91cb6117c0c78d4c81b325343b6813c814f3acc5898b07115e3aec05340a599661834664408d814a0234694811d1632043405280d9011a2c242868b0f0eae00a4585887b12be170c1398b1701420a7c7c0411d962601a40148b0f03362c2a086c029161e1ddc58540fb8b8e209a06ccb0f014a023431580291616227c1bc8b0881af37041fe828b1c95034658a8e1f161e1d5c6e08c731eea1714391837101f605d4285408d80522c2c589808d00d102960148b0b014a01a40468b12814b065458a8dc1161e00a46a58b0b00d22c4c5a08b091a7220f412580a518e6326406c81250452332c58b845116aa1fb406b87310f3e083c6598cc91c7a034206bc195162a092c0528b1718e632646658b55162601a422887ed08822c241148f29024a036470f8b0f0eae21ec0148b0b0ebe0d642d08ab5030a08dc06b80d105ae18ea052c06900522c2c58783591626065458a80a50d1632cc6a58b091a72370441e824b168204340bc8769199238f40e680d0821b065458a80a50d0a2c3c1258e2c81a3034458b40a59612092c12c8195162a01a458781991c3e1d5c0148b0b1626043408e8731014a32cc18a8280814b0434589806916120654587824b0eae2c5470f819904b204743988b5d0e7a277c0528b0f00d200a45858b090ebe)))) (q (q (q (ReplayFast.packedGroup 6 0x242059c757003f007c58b40a58d4a030a008cd811b2e19c400840959626398c04a40a38f962c2204acb111c9a1902043c75f19fa285c637407f86a61a9c4938a810de501c625c88311629010640b86aa803f010400f861880d71bd4051401f803e2c640e1404d9b2e0772014c37b103e1e540528d3a803f01ac1138b0f0b76010422682c70012021c178804d16220e0411380871c260bc4014806b161e16ec020844d058e002400f85510fee01fc0d8804909a5007e588808711ee23d4178806b003e031414a8070809b2c2c2a8804d00de26942d44071961e089c3bb83810082113406288e3051216ec1638a590012000c0388227161e16a43bb8041058e296424989a5038e1bfa038cae300de154c69281d103ca20b2037c4db19e2012200fcb0f044e1ddc588808705e201ac02082c714b216a400f8493134a071c37f401f80d6398c7258dc1005236043b284cd1b9e34b400583fd123e089c5878b1103863c7c3bb808711ea16ec52c8f3100823b740048003037a3a7400f81d90272089c5878b1100d61ddc04388f505e216ec020844d058e0e0452c800900e2012467189f9179a01ba00fcf41120a2bf4671816513f2034c729801f129a0bbc69f846f0972375c3f2808906ce33240378bcc810f01ac1138b0f162216ec020844d058e00242d4808716161ddc07b8bef192a154c34c816502d62b840244087808220141d0407f8aa216ec1638d0902c615c41a4404992360cf2014cb11161e089c0148b0b0eee000c56985bb008211341c088cd14b200242f6807f010e124c23b8491091e289445886fd0efe08040d58abf035a1cd421c81eb0e3a0122043c02916161ddc16385530d323254678817100e209546d4407f961e089c0148b0b0eee000c569838114b2010441a8a4b13f2349c02480a10ac238ec1c1407180ba2fa4213406b844e2c444778b0f0eb62c2c5848b0f0ed60104163827919a9011e3b58b0880832c4c03581d904a2089c1c082af16322c3c2ed85df0b7e002403885471616058442d8c0b047a010416782bf008e1952038c0c50dcd0106020811280d72c4c1138493161e070c58c878f1611016622a8d9480a7008400e826f018a1154025894b09d61972023c1370852102201bc04b0211006e585875f1836159c1704015962e0312007c00318e62c2458b843300120a0c043809501b20e142eb80070b6e10443858337029e01640018c73070a16dc0438b090506175c0038411066e053c3858129013a04ec00782a9162e10cc004800d002a01c40018c73025202742eb800708220aa458b80c50b6e00dc584843305aa01fc00d8ea505920a3c035401b962e000c639899916321d0c589805316220aa4077843301662c5c0018c7313322c643a18b1300a60aa400d80471ee603042a98b5902fd03060b685ea81672c2c53e89ed040a0a9c062813b0c9a22d40bb88e5051a0a1443c835680e300bc0f78ed306123b0c064405980e22e6c02c82ce810f021c04acb0900c308a41c2400f962e1ca45848003055210cc00486590672072c47c85530926025435b8037010e060c3b48f7306a20c3c16a869d046a02cc341800f01d208a42e385a300c102562f5816c810f2c5c06c826b18bd01ee1bd80c71dba370430d89851b9e247c3f78903011208a40864073854a169c15186051851011e0018717148e154c0234071822e010413580f880d72c5c062865500d6045c020826b02160f34088406b8caa2c440048b1708660b3c76982a100b20efc1824063800631cc1bd80c7099a06d44c240598d2e0f1412640478b9205b426c40398ed6006c58b829b053205fa00fc0c115e613c2004c0091632000c01c8c7f01aa07342e38b090ed609041418b1305820bc411c8a5b05b2008400f8019162e07a40ed8001104a24d429580990e362c2c0b88c550f862c7c3c381a88073011c58b8b1100122c64584876b0072052402c8b130b76018c0ec806b00e22c243b580091632011c5888b170072052402c8b1300c617b41c081d900d6379c52d87ff0ffa309c1168a05126a1aa4585407182fa2c2c03c406b810a17b40018071178627e43ef40598072011c5888b090ed6002458c85ed13021da43ad8eab02fa2c2a01cc047162e2c440048b19018a01cc0238b17018a2c440048b1900721d6c3678b0a807334e41bd8cc9020223c408a8edd008e2c44584876b00122c642f68b171b82392c5898e6300b2398c5898b171b82392c69c837b19920404478846907fa031408a8edd16222c243b58009163217b47988a5b1e3e04c4001866b13a206e465982f10d660bd417d806b1496373c7b88039005205e41aa870f16161e944af40399a720dec08088f1026232cc0358dcf000619ac5848a5b07f60b6400c87f3010a2dc46f583a5007207fc5038159030a198474e405980b22c240048b1914b6011c0018b11119a100c58b873d15a601ec45881bc80f72c243b58009163217b400188cd14b60b64014887b17ce0d5456986d507460bf43428b0b0c6a3a443e3852880b336041a0807b018a000c58888cd14b610bc1ba81b90ac2016203dc07b010e32cc44085d110be0aac07381531dea2dba043ce9d1b8234e41bd8cc9020223c46c089851b9e03147988f1f16322c2409883fb0032000c3f981c503421b3c5858d4b107a1d2c375835b0972080c18588651941) (ReplayFast.packedGroup 6 0x277c34280ef05a60b2c1bf82971375008e58b80a10a79004601b8cb319922d0400088991b2e16241838795159a3604008867117f210b40118dc116a1008e76e8b1719921e5418388f108d2000444c8acd07fe24c4139800900ba000c0278b19087e3c8479880c5118606542e38c0d017e0da40b581ff1c95000658b800100120174001804f16321adc0c98047006e025c0168e9d13aa0e2c045835d0232046c01184b119a202e417882fb0a220f2437881be81732c5c02e84b1163211540628e95083a0e441c9815718520b3c6f081ef101d00b658b8edd0ce20004004805d0006013c58c86b71e42064c0238cc90f2a00dc659830711e22d046e08861092e16a42e38b0b1a96195c01680090006013c58c849716160564584402d9b021fcc4c288fd1b9e24c405c849308f600b458b8edd006e32cc1838cc90f2a23c447e89851b9e24c40048003009e2c6424b8b0b0b8e017435b843f1e42064c0238f31092611ec2db8ae11b2e08744438835162239343fc8b51036500b60948ae11d66365c10e890b005902e658b8455014205bc58c84971616171c16385a900ba1adc062869916ce2bf447980dd0a9a14ec0b8816b059e2d841fc869f0f822b8405c81fd16121e3440782871496055c49785af01fe176206ecb1708aa02840b784971616171c163805d0d6e031434c8b6715fa23cc2a6853b02e20b3c1fc80b909ba086c3d682230d45009e4a1808080472c5c74e842f006e03140458f67004e033c0048003009e2c644ea8193008e1154249847b13f638ac0af8ae1175a012c0f4811f1612008c1b781f10431027e58b8455018a017405082c70b8e06b425182fb078101e634c8d628003027c58b8edd016619c41838cc90f2a037c5668d971b02299421688f108d20ffc6e0808912620004004805d0006013c58c843f1e423cc422a849701420b1c2e38d4b037a128c03c81f301a63a7472681b2813f1ab45854037806e09cc1358b0b013e330c00081e71611027e04f806d163102e658b845508520fb41a5409f806e09cc1358b0b16122c5c0628f9d0ebe079c04f80911781027e3618b1502622c5406186d70db6333201bcb17018a00dc58a8f9d0005013e58b8193022603242e381db01b202440de804f0d662c22027cb1700ba0b3c15e8455009e2c5c06481cd00ba1ddc0b48781162234347aa81c6809f2c2c027855102da324419f4037962e064c01b8b19018a37cc05080bf1616027c58b80c5017e0be42a0820109160eda04fc1cd0eee044c05c81db0d92080201bc0a1013e085c58b809f006e124c0628c6901ca03846dc8b0b08aa041c6f0832b064e06644f5409f962e00dc0628c6901c603746dc8b0b161201740d181230fd6351a01bcb17161236e458580c518d2038c06e80e501c2115401b8ce700ba081458b80c518d2046c6dc8b0b08aa00dc0b78ce700ba1adc2d385a30b3e2c54407819302821724003822f02ca0b3c15e812f16ce27ec250849b013e0b543598c8d0e2236640488d26840b081458b8b090ebe11e437881a30a4a0834359809f02a6129424e8c74840b2c243af81a304062c5c22a80c500ba010478382ce84070dbc6f04201962e0314050802f01ca3e020ffc5a90e8107f62da8790836710ac1b48194835f25342378f2103662c620cac0030e0e06546eb894d00e211bc0d7414b9cb611ac0a58cc883ef2c5c217836b199500f601e8b1683e72c243af81b903d907a62d3808b0e5a2c0c0f482ce83df16cc27c41ed961220f46c08dc100be16b20f5c1db143507a63558f06807b00f423f41ab8356398a0a5c14b19650076010801d16320a8440e416791a2230c0b3807083cf2c3c440875f10d5079638380a4835706ac726407d899a01f40638cb30f2a19d4664400f803e003a03dc01f00f5018e00f80628073007c01c41e3803e08a20efc01f03e5073600f81cc8317007c0c541dd803e0c6a086c01f0219035e00f80d68397007c0e5409d803e027209dc01f0275076600f82c48153007c05441d7803e0c72068c01f01a1066e00f819a83ab007c13041d1803e07da0e1c01f056d06f600f83108377007c1814103803e040a0dcc01f055902d600f80b48163007c0588b1a800f007c00340b7803e02da019c01f0065036e00f80da8103007c0404057803e015a016c01f005906d600f87ee8367007c4a841b1803e1a4c58d41af803e152a0d5c01f057506a600f8856834b007c39241a3803e0bca0cec01f0931066600f82e88327007c16e418f803e0e320c4c01f0da5061e00f85c48003007c000415b803e056a0c2c01f0535060e00f818e82ff007c141417d803e09920bdc01f04b505e600f825682ef007c1098b1a817b007c05e4169803e08fa0b1c01f1ef104a600f812882c3007c0fe415f803e29c20aec01f06f9056600f83788173007c05c4155803e06620a7c01f190d052e00f81e68293007c0eb4147803e2cda09fc01f036504f600f81a48273007c0d14137803e064a099c01f030504c600f817a825b007c0b44123803e057a08bc01f02b9044e00f89988223007c0aa410b803e1c5a084c01f0295040600f814681f3007c09f40f7803e0d4207ac01f026503be00f8f7281d3007c70f40e7803e04b206fc01f0bad036600f80f481ab007c63940c9803e0352061c01f18fd02be00f80ae8183007c4274091803e)) (q (ReplayFast.packedGroup 6 0x6c65980890e9a077c3f28247180a0794453894d00e211bc0d28059049d00de0258b0b000a2c64064827d163e2c22010cb1702d61454010800516322c3c06480110052012c58587770002227c37d839f082a21545b7817717a60baa018cb0f0002012c585889f0eee014434f8a39147e001458c80c9002200a412082d900622c3c000804b16161ddc2d88b08806307e405e8b150062001458c804b161605e44648b1f161100c600b86fb073e2d2200bcb17161e001458c8011085e03240258b0b0002227c69b8c99161200bc0808b1f041e23544f24011962e012c58580051632032458786fd0eee000444f844d058e171c00b801114b2066c05e8ce3067a00dc02480671932043c00681db0a2a17742f080fb00de07e416c80051632012c585834d0061019e58b80370092001458c80c900962c2c587877700222964671819b0b8e0b1c22686fd0c06067c28a806e806f2c5c0028b190192012c5858b0f0eee004452c8ce3089a1bf4163819b067a005c05e85c7001217b43bf8a0d0316134c64c816518962ce2008cb17000a2c640648b0f002e030c0818eb31b822c440348d810eca13346e780371d3a01ac596837f021e076c06c80110b8e3b1c1fa8c9d075e1aac119401180ce2c5c587800516322c440358b2d021e076c1bf801708662d3c2d480c90186040c2e382c7089a00040258b0b0a8214542838011076e33cc5a28291161200d435782cf0cea2dc41158f9480cf01b400f806680db3b74726850f123e3cc4587804b16161ddc0028b1901923c7c00487811c0a025406d406b962e031201bcb17002e171c163844d00962c2c0028b1901922c3c37e87770002227c0d683dd1916022c37d839f07362fea00bcb17058e113458a8017000500b674e8b15161e00040258b0b113e001458c8d4b161207b4016802f006d00462a08c830021016658b80d5000a2c642268adf076226dc0888d3680a72c3c025801b1611012658b844d0196150479682c70b8e00447978dc90f5101065878001000a2c640258b0b026e0102014c0b3015e057a00bcb1707ba171c1e3400d962e11343c480051632296406480c3119a012c58581130dfa07d4307882d0126074c6934005961e01b400182c70b8e012c5858001113e00243bb80590d6e005c0068553106a124c04e88f309aa014c16781710c8e00143e080ef0262077458f8b08801b2c5c00b85c7058e01b400480590d6e1e9c024804b16161ddc494849308f220d4055800d05f6087200bc5c7058e01b400480590d6e1e9c58b8edd0096352c0348d810eca2c4439482e30ff210cc0358e6300ea3934024806d16161ddc0048001058e171c3098edf006a2eac64c84951eda23cc00b8cd11b82009c0148319099a356c25380799b9e022402b406b962e01b400480590d6e01240258b0b0eee000444f82c70b8e193c53e87d300a63a4c0b8847908f60bc447787010fa202ac1948baa80b32c2458b874300da012c58587770002227c530810900b20274017822480b32c5c3a1806d14c2012c58586590eee0b1c22686b3038e3562024cb17161201b40258b0b0eee0024000889f058e0124249809d027601640258b0b1612000444f80490c8e00bc077405980a61adc3a1802f1409014e2e38b0b00f21352024cb0900da000400180d500962c2c3bb889f058e171c094804919ca063403581ea80932c5c584806d0d6603142d4804b16161ddc00482c70b8e1134029883513fe154c024821c80a72c5c1638b110e86020c2198c93092a1adc15083b105bd013e5848d3906f639d4585883d1a96240c044846b060232cc07c818e809b169c04581511aae32fc0ed85ee80972c2402581f719d1012e24b8b19070a07345874041961e04b4363815a806f19a40b1402f81b239f2016c09101b20d6c0d5876c804f075c0dc4023962e035408980d90122349c0a38111133e045c1584001962e009c00080c51be62c6458585a90046122c24482f71612124c28a8a5b12ca181a013c00108ea008e000802300da2c62011c5c7005a000403687a9004e2c5c2a083b705f210cc284802f0bba008a013cb11004e2c5400088cd0186064c05d8b090ebe032458b8b0914d61154062805d0182076c5e384f5129e07e402082d900630214018402d80023cbc2e34027962e03147ce800080472c5c062804b00a60162008cb17076e0f0a000cb170012000474e8003009e2c64067809e80032c5c00082730012000c0278b19018a00442d480bf13f500460048003009e2c6400885c711e5004658b800900ba000c0278b190326115416780d304d22c2c008814f0b92008c58b8edd006e32cc1838cc90f2a00040048003009e2c6402e82cf04d22c2c44c8acd01a637846a580111b82373c0c9814f0b9203a4478846901ae01a46cb86571142154c023820302760af4139843f1e423cc40628b41004e0b5404d820703760cbc0c380d106e224c469d8e6302ea24043a98ddb0329009e58b80010012000c0278b1900ba0b3c1348b0b114222646f085531a96011c10180d30d6e3c840c98037196601a40a781cf0b922bf40b58ae1162e3b741838cc90f2a2b346e08dcf000603a4478846901ae01a46cb813b07ea2d040268931005a34ec08e81bb1cc6385c4808027070500b658b8dc1000603a403483f5005a3b740018943053a02043a988c2805b) (ReplayFast.packedGroup 6 0x2c640188481132a370468880d5000e008469c803b03aa186c4f086a111b621144d64027962e005c58780031b8202241368d39005a186c6a68d5d1abe318402281c91622069c0c04021963200c40108017161e000c06f8dc101aa20f43af889912062f0469c802708bd00866a68671162e16a424089951b82344469c803b000a2c3c001801701aa04a424980071b822784350812d00420154422890280772c5c00b84210d9609ac1008cb28063005c5878dc11616352c584801b107a1d7c0448031120500ce0198b0e806f150c58c84750b9a04d4167401f962e2c3c0028b19161200dc00f8b0f000a2c5c01b8b1916121dac2d3800f054a2c2c53e85a900760bc4297403b962e0dac217824c803f2c4432c88f90c2e2c2c249855302da171c0b9839906ca007c0304037962e03140c8403380362c22016cb091a7220f430d4023899a008c18f4003962a000c016819080632c3c5848d39029500b658b80c480570014587875f030a1e7a014cb17161e0014016889f0052066c58c802b162e146c0628b5a80570ae40ff8b0905a600ba014c005161e00ac58c802d113e29f43bb8029162a2c2405a8031000a2c3c58b85150a1a17842ee8b19019200b444f8a7d0eee171c0148b1515d2296c05a809102021ccc0be80971c22043c0b8871f0c5e17ac62284f71d9629e41b64031812238445ad402f805e0742015cb17161e0014016889f0eee171c2d482ed086611d4394852716122ba40628b5b0a1a146c2fe82b903fe0a4401a8bab10ba03b401f8263012e0b3c09e81db005500b60028a7d00522c546dd85070a1a146c28a802d000a2c5c5878dbb0a2a146c28684330142031453e87770b8e066c58c801d057207fc58485fd053e00d42008c17059e3e045b88123061a118c5eb402d805a2c5c587800508660314722811301b202440d88b08805b2c6458b8dbb0bba0284228816f04de10cc66585c70b520bb415c85230bfa00ec0428adf02420fdc1d58a7f025d00a658b843306d6332a011c017099a01f41d380c6804305344d640179b02004e000808c8023000473040059626000658b804b000a2c64064800100ba2c2c587889f00260be45848a5b005e150400b80cd02fa214c0084017962e004c00b8b0f16121504000805d00962c2c44f802f000a2c6452d80c905f2008404888530021008658b80051632030c064800100ba012c5858669018200cc64c81490085005e58b804b161e2c2c3bb800516320324000805d113e005c0668f8302fa036403b8b0910a62c5c00982f9000211341a14017962a3e740094011962e00440004013962e012c5858005163203240008b0f0dfa004c0cd813f0021004e58b804b1616001458c80c9161e1bf43bb800116220d1c7aa8ce30386353a008c44d1099000658b80051632012c5858b0f01921ddc37e80110026001458c8b0f019200440148d8100962c2c3bb8001001a2c22009c0030012073406a81130b8e076c06c80910f0205a4588807719c6113467288e6801b34e410440019dba004c7b680051e3e003474e8011162a1fa40008e4d1b82012c6a58b19161e03240148d810eca06742668dcf0a1e247c0d0894d01fa03540298d9714ca044c04880d9002e38145858b0900be00b452d8853048a01c423781a480273b740028f1f001a3a740088b150fd200047268dc10096352c58c8b0f019200a46c08765033a13346e78b110a1e247c0d0894d01fa0354089809101b21fe400b8e050a823cc458582cf1eaa2c240f688530045003658b8001162210cc00b804b1616001458c80c90dfa171c00685c7078d003616782bd0dc60a4c2838505006a004c51a816b011d000676e8b17000a3c7c0258d4b16322c3c0648011005236043b28b0b03363704584801b0682398c020805f00fa20f439087771a72082448085ad1bb604ac052894d002e38142a08f310002034c1678021162e005c00880051632032406a80bd0b8e253c79685150019008674f802080473b7458b8e6300430d6c038846f1a7e062457d835f1b3a2f847254001961e00040258b0b113e2c2401780170a8200440028b190192059401085c901ce008c05e8149089e349c1b1822480470f1c58a40219612171c2a08011004203544c98b1702ca0b0c587800100962c2c44f802f000a2c64064801100521bf43bb8c9901aa03d458a8161044a098c16b8091101a02c428a8afc80430594587800100962c2c44f802f000a2c640648011005205740d485ab03b602440568d27044a134c1648020802f0b1c2e38016804303d44f24017962e113458b801100962c2c0028b1901922c3c37e8001004200dc0118b170a82012c58580051632032458786fd03360ccc0288a590832326416c801100521ddc000889f02e205ac2a2869f147e00c400b85ff162a030c0494023946a3cb420e85ff00462c5201bcb1700962c2c0028b1901922c3c37e8021002200a4120808505b21ddc000889f16223eac37d839f1e5a2dbc1088a3502a616ac0b885451eaa00da018cb17048202143bb889f01961bec1cf84ab042a2c52010cb171dba001458c8b0f019200440148541009636043b28b0b0dfa1ddc000889f1b823c7c28a85dd0bc228d45e481710fa61514731833d0666050c028869f147200c45888e4d00ea1fe40108139004e365c2668dcf1a5a028c5848dc30cea))) (q (q (ReplayFast.packedGroup 5 0x2e942d2825f004a03ca006c009001a2c240c08553008e171c0b68a6111f226143ea8dc102f6124c6e781050bfa0d94167876903c604cc01c80f701121f3c7cf805701d6392c00a836c8033001453e800d162e2c3c002800b1632120400785a91612121444f8769005d0036002833b161d002e5848b0f002e1d940058dc1003639ba005cdc100022c3c00280111dba005c0058b0b0eee29f40078b19072a156400c80290012185c726801d0c9e33640c680d3001a015a00ec017000200440018b0f1dba00140098b0b14fa003c58c80190052185c726800900160e542ac85c71d663c84043801d0026005c587800319920d9c5a08b0b0fe60224659800701be02dc085401d80ae10d40698ac1066206d40268e9c8033000476e8b0f000a004c00b800b072a156458c86231e622c2c0078f2116220bfc4a6801d000a00447258d2d16221ed4007801f162e00040018017000a2c3c0078b1916162c4432c80c502aa173c3bb8eb303223a743608aaf00321a9c04481fb1992306a00fc7e50e0e078200ec46f0152007400f80050006005c5878b0b14fa1ddc60b813b009d007e6648b4106ce1fcc04481831965007600280111dba000458b8b0b1622003c32c80c51c963acc3f280a7003a000c00b8005161e2c2c53e87771622305c09d809d02aa19642e7883d1a962c6400c86a70b5a07ec0158656803b2f7475d85571d3a064200ccb0f000a000c44c807e801f000c5878017000200440028edd0fd203547908b191b82007c74e8019008e2c2469c837b018e00740078b0b006600c41048659130a04146ed8e4d1b9e06840b381ae803b00140018edd00222c5c00b8b0f1a720dec063846916122c6400c86231e62002400f8e9d1b823c845888e4b0f6a196447c861703960ff45858d4d0926154c03189370302373c696819504760e643f2836503c6022200cc0170022000c76e8001003e3a746e080d51e4200840138765003200cc4c281051b9e0714092894d002200140018edd00022c5c7908b191e62188c0188ddb032e059c2378d3f03122bec6508b07003a0314016403180262c3c5858b09107a34e46a58dc103be07b470680df198100b658b82ed08ea171c5ad851b0a1a0ae42fe81ff059e210a00cc115162e2c3c002800105b200640138b0b163200b403283b1077a0ee41fb83ef0eee29f406280311a6e2784327889f0e020702018cb1708ea103c0b780c504de14e41a28b66805b090404c8ee2804f2c5c58c840f090211d40b685430b5209b419a85c7018a3cac6b58b81028a00f41de83d3024e016c3558ee280432c2458b8b190062120420780270ce22c5c00280030b52) (ReplayFast.packedGroup 3 0x4476e8017161e0064587800500262c5c004821f002a0b3c3558b19001a2c4415485a700e6099c0ff40199d3a002410f80151a720dec0638b19001a2c24726850f001e3acc7908dc10c3604144c28dcf00f62b0437680570112240c0f1810c802b2c5c587801700223b740058d39001a2c2400a800f1c9a143c21a8f65126e078c6e0861b004601e2006c0030002005c0088edd000a2c5c587800b001e2c643da80191a9a0c7c0068005162e2c3c00c88ef0016003c2d48b19081e12041368b090ed629847958471018a15542e3816d066a121423a8e97007a11fc16785eb146e1aac0428099036e13840938ee307de)) (q (ReplayFast.packedGroup 2 0x1e00180291615000e1c28001161e000c00380df03b1000658b8b0f1632003c2d4800b001a2c442198b090b8e05b43948001161e001458b800d16222c6400587290b8e0aa42d4869708f6181414840018002103c240826d0a4e11c4062847516a600f423f8485024e00dc01a8085036e03c2000c0010006) (ReplayFast.packedGroup 0 0x584800300022c3c0bf80048007000c585800716220014587819b0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040000000000000000000000000000800080000004a01000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040000000000000000000000000000800080000004a01000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040000000000000000000000000000800080000004a01000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 44, 53, 55, 58, 87, 103, 218, 230, 235, 250] 0x4000840040000000000000000000000000000800080000004a01000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
