import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c66891)) (.fork (leaf 0x1c61ac33863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1b627c4d88b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac3282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c6a8d3)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd219c32849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e638c69873)) (.fork (leaf 0x102a03) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea15429815) (leaf 0xdc5b124a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x128649276))) (.fork (.fork (leaf 0xba13425845) (leaf 0x11d88a)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11620c05803)) (.fork (leaf 0x16e2644b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xf45e1258)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee19c2b847)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c5786f)) (.fork (leaf 0xee1cc33837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd55a3246)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1de1bc35867) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb5d64234)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7)) (.fork (leaf 0x340580a012223846010) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xecdd2254)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2dc578a7)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba372)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc658523e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xba1540e815)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfbdf03de)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1b432825) (leaf 0x131832))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2744d81d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x140850))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63746d8cb)) (.fork (leaf 0xda1942682d) (leaf 0x138840))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb1d5c2b6)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1298a2)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21e434867) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee35c5b897)) (leaf 0x3403805089e13826048020))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdedb624c)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc2d7e23c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e27c4b817) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf85e925a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1b235c2c857)) (.fork (leaf 0x14227c4d897) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1021e434859) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd8daa248)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c437831) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb9d6c236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7506a)) (.fork (leaf 0x1aa25449815) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf05d9256)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x115623444))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc5d8b3)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe3dc024e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc9d8c240)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762744d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c64851)) (.fork (leaf 0xe61ac31823) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1d432835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x122814)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10e1d9)) (.fork (leaf 0xda1ac2682d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc6d8d3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e27c4888f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe75c738c)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4c821) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdd5b324a)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc0d7a2f2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12d82a)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0xd219c23827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3d479873)) (.fork (leaf 0xee19c2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x124818)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde19c2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x6704e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee5d53a8)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x114621440))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15226444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc7d8830e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12f82e)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xda19426845)) (.fork (leaf 0x17a2844e81d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3945686d)) (.fork (leaf 0xf21dc33857) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe214426849) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11a804)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14224447889) (leaf 0x149862))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeadce252)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c4b857)) (.fork (leaf 0xf61bc3686b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c4f89b)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14622c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c6785f)) (.fork (leaf 0x1e61cc31833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc4581300)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfadee25c)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235462895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x101153) (leaf 0x12589a)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbcd722e2)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf25dd256)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be35c678c7)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1962ac45883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x128820)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc32835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcbd9031e)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xda19416825)) (.fork (leaf 0x1b62744d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c2344678c9)) (.fork (leaf 0xe619c31823) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a472869)) (.fork (leaf 0xf21d42a835) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xced96242)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b43584d) (leaf 0x1378be))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1be36c6b8d3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x19a2744680d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe6dc638a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c4e891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e634c59873)) (.fork (leaf 0x1021f43d875) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdcdb224a)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xbfd782ee)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x14620c11803)) (.fork (leaf 0x16e27c4c897) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf55e3258)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433847) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023c4688b1)) (.fork (leaf 0xfe1dc33857) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd5da4346)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb6d66234)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x4e01c)) (.fork (leaf 0x1a625c49883) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeddd4254)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee35c63857)) (.fork (leaf 0xde1ac2582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17a2ec568ab)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12789e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc758723e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xea1541a815)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfcdf225c)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca19422825) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb2d5e2ba)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e27c4780f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe9dcc252)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c63857)) (.fork (leaf 0x1d21a433829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ba36c4e89b)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe618c29833) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a2340e80d)) (.fork (leaf 0x110197) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf95eb25a)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd219c32863)) (.fork (leaf 0x1be27c4b81f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1021e42c839) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd9dac248)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643484))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbbd702de)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf15db256)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1368bc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394668c5)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x14685c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe45c124e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xcad8e240)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xffdf825e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1d434865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x720dc1a833)) (.fork (leaf 0x1422744d895) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239454869)) (.fork (leaf 0xea1942a835) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd0d9a244)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be3746d89b)) (.fork (leaf 0xe21b42682d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb0d5a2b2)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x15e27c4788b) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe7dc838e)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a433849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1422744c821) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12681c)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11e80c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15222414809)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf75e725a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0xee1bc33827) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd7da8248)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c437869) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb8d6a236)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x72064)) (.fork (leaf 0x1aa2744a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b826)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17e2ec5b8b3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1922a444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x120810)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfedf625e)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe15c27847)) (.fork (leaf 0x1ba2f44e895) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23bc678af)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd45a1246)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f636c698cb)) (.fork (leaf 0xde1ac3384f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb4d62234)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5)) (.fork (leaf 0x16228448889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a824)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf61bc35863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da394568a5)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x11f80e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xde13c1780f)) (.fork (leaf 0x1722644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfb5ef3dc)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b23544a855)) (.fork (leaf 0xe21a433865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c440871)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1f61ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdbdb024a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b846))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xbdd742e6)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12c8a8)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ba36c668cb)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1cc2a835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x121892)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xea1941a825)) (.fork (leaf 0x1b627c4d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1308b0)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c66851)) (.fork (leaf 0xe619c31843) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x620bc1682b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d432835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xce595242)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646a859)) (.fork (leaf 0x1da1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x19a2b44888d) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe6dc6250)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e899) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e638c59873)) (.fork (leaf 0x10a17b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdc5b1360)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61dc39833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xbf57723a)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2644b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf4de2258)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635469853)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2744681d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c4768e9)) (.fork (leaf 0xee1cc2b837) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd5da4246)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb6565234)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x87)) (.fork (leaf 0x12e25449883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xed5d3254)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1622bc568ab)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12781e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x10d1df)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc6d8623e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22e44c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1d432845) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2844e895) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21dc39867) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd1d9c336)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1da1b42682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb255d2b8)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x110a1f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe95cb252)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17a2ec4e89b)) (leaf 0x1101a1))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3b86f) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdf5b724c)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec39833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xba1340e80d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf8dea25a)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1021e434839) (leaf 0x142854))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd95ab248)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c428831) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba56d236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x79072)) (.fork (leaf 0x1aa2744c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf0dda256)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13683c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ba354668c5)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15623445883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc037e)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3a472865)) (.fork (leaf 0xfa1d439855) (leaf 0x13466127c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xca58d240)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1422741081d)) (.fork (leaf 0x1b62744d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234467891)) (.fork (leaf 0xea1a432845) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d42a835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122894)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1101d9)) (.fork (leaf 0x1da1b43584d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc728e3)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe7dc8250)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21c434867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c48821) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683504))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdd5b3364)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc157b2f4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12d8aa)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1bc33847) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb215c2a853)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae15429813) (leaf 0x124898)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x6a054)) (.fork (leaf 0x16a2644a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xeedd63aa)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d439865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc8589310)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfe5f525e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xea1942a845)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x123896)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb4561234)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc60881)) (.fork (leaf 0x14224446889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xeb5cf252)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61b43584b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f636c5d89b)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b924c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc4d82302)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfb5ef25c)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdb5af24a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61d439853) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbd5732e4)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c828)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1a233c668cb)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1288a0)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x121812)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x15a29416825)) (.fork (leaf 0x17627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x130830)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e2344678c9)) (.fork (leaf 0xe61ac31843) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcf597242)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1b43582d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2444788b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe75c7250)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a433849) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de33c5788f)) (.fork (leaf 0x14227c4e821) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021f43d85d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdcdb2362)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61dc39853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc05792f0)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf5de4258)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e635469893)) (.fork (leaf 0xde1a433827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xde1ac2784b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd65a5348)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11b806)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x4f01e)) (.fork (leaf 0x1a626c49883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d5254)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61ac2582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17e2ec578ab)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19224444809) (leaf 0x14585a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023846f8a1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc758730c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e2744d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105e04262))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xba15426845)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3946686d)) (.fork (leaf 0xf21dc39837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be36c6989b)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb355f2bc)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19e2bc4780f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea5cd252)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10210418821) (leaf 0x17e2ec4f89b)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xc3d802fe)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xda1341680d)) (.fork (leaf 0x1422644b889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12e8ac)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xde1ac33863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x12581a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xbc5712e0)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b866))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf1ddc256)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21b435865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3946a8c5)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19626c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe45c1380)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xcb58f240)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x7a0d416825)) (.fork (leaf 0x1762744d81b) (leaf 0x150870))) (.fork (.fork (leaf 0xe619431843) (leaf 0xffdf83ee)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234467891)) (.fork (leaf 0x1ca1a432845) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2744d895) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd159b244)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1b43282d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x129822)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21a433829) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1be35c4f897)) (.fork (leaf 0x14227448821) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12689c)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x11e88c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19222424809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf7de825a)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021e43a859) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd85a9248)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c437851) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x73066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12b8a6)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x11e23445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x120890)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62744d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfedf63ea)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x107607262))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xde19c27847)) (.fork (leaf 0x17a2744a81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3bc678af)) (.fork (leaf 0xee1cc33857) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd4da2246)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac3382f) (leaf 0x139842))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb5563234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x85)) (.fork (leaf 0x1a22c448889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12a8a4)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee35c69857)) (.fork (leaf 0xde1ac3184b) (leaf 0x13583a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3945a8a5)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba24c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11f88e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfbdf025c)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023e440879)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63cc69873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdbdb035e)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xea1cc31853) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x11d80a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f195) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf3de0258)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235464859)) (.fork (leaf 0xda1ac3284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x102145) (leaf 0x1be36c678cb)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2744688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe65c5250)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d439835) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcd593242)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde19c17827)) (.fork (leaf 0x17627c4d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x101dfc260)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15de2bb89aa8bab13e427245d3886a288421b45bf8efe1d522dec835068116ee4d48301143e0bf2180c301135116e637389b28a6f0dec29b45a789c226ca2d2c2b1055a0cea2d1c9a906a2166c3da87f68b4326b420c842101d611041a34575856a15d22cfc95f129116761ce8399068d166e40087fb06a1166631589a48b070fec29084dc8ad321ac2b44579916a22b44df457785ba211c2b4c86f06a1159e2b385690aeb0acc19d4573820604141a34571902e206c1a0456f89ba15b619a8333067515ae3fa89a885bb26ac42182dd108d15a64d28567076e0cec13582e68acf26941db808301a11596198832f067512c640a84b087ab0f542b1c81511491586183830d068d157e71f8e4e89331264655455d893232a22adc499194d156624c8ca48aaf126465143d987b22f1a2a9c3d9178915461ec8bc28a9f0f645e0454d87b22efa1f0c3e1177115261f08bb68a8f0f845da454587c22eca29ac3e117610f961f28b9a8a670f945cc453187ca2e5a297c3e5172914961f28b928a2f002c5c5443b88762cca283c43b1661140e21d8b2e8a0310ec596425d84ba2c42209c413160113c62098afe885310a457943df88522bc21edcae307b60f7c56a44eb87b62b4213ec99d04f909ee13d87af1359136e4508a7f1149130645f88d9114912e61578472896720ac258c8cf113d12be3588a470d5d12b64d4849d05260be2253c3550b5e20842d440fb81f6269a24ccc9f00023282245c9a701ee015407e445d810601ea215c2e700be0bba206cb091616024e2dc809313550f965c7835917210f865d6866f175d0f765ce89fb173d0f665dd836f17790f065bd8b79169a27cc5a7400b9672002c1f1843b16ea0f045918b33168a002c21d825d16ea0f045bb8b5b16ba2d345a78b411662117459043c196ca2d8c58c89eb1635002e245849908762cd41f18b2708562c5c2098b07081a0f641ee83e107ca0f040058e4d1c962a5a005c00b15490f061e08ab287cb0f9455e43e187c22b2a1eec3dd15b50f661ec8aea881b103457c449996922ce2245c43b07c609745af8b61169a2d3c59c8b4516662c9422ecb111612278c58543db87b62afc1a98ac087b70f6c561443b96520d7459543e384ba10ac58a425d887611741f183df07b62b945738adf15a62b545678ac304ba2b0222ec42915e910ee2098b02885710ac214840d15ed10ae2098b0488532bb40018aee88272bec1aa8afc881b0f641f18ae887b30f741ec8ad887bb0f841ee8ac887c30f941f08aba87cb0f942068e4b1c922a52206c00b15450f961e08ab087c70f641ef8ad687b30f741ec8ac687bb0f841ee8ab887c30f841f18e491c8e2a4a1f1c00b15410f861e08aae87bf0f641ed8ac487b30f741ec8ab687bb0f741ef8e471c8a2a421efc00b153d0f761e08aac87b70f6455a83db07ba390c7208a8c87bb002c54d43db87822aa21ecc3d907b639147218a8e87b7002c54e43d995560f064d08aa68017267454c40098012290c00543a780122904005437b801228fc0054377801228f40054371801228cc0054007801228540054005800a273c003436f800a2734003435d800a272c0034003800a272400340018002271c00143598002271400143558002270c00143538002270400143519346267c4dd4347934226744dc4341933e268c4db433b933a26844da4311932e002a17bc97d00150b8e492800a85c3239400542df8f8e001a16ec7c3000d0b6e3df800685b31e6c00142d78f32000a16ac79700050b4e3ca800285a31e4400142cd8f1a002a163c673000d0afe32d80028557195c00142a98bc2001a153c5df000d0a962ec80068547175c00342a18b4a000a14fc5a300050a762cf80068537167400342998b36001a14bc599000d098e2bc800284c315d4001425f8ae6000a12ec56f0005096e003856d0009095e003856b0009095600385690009094e0038567000909460038565000908d60038563000908860018561000107ce001855f000107c6001855d000107ae001855b000107a600185590001077e0018557000107762a980088363153c00441af8a8a00220d2c4b1001106561f28008831f0f640044177855200120bac2a7000905ce152800482e30a8c002416f854200120b6c29f000905ae14e800482d30a6c0024167853200120b2c2970009058e131800082af0984000415584be000209ac25d000104ce12d80008263095c004412f82ea0012096c173000904ae0b8800481d705bc00240e582da0012071c16b000903860b4800481bb059c00240c782ca0012060c163000902e609a8000816f04cc00040b582620002059c12b000102c605c8004815f02dc00240ad816a0012055c0b3000902a60588004814f02bc0024091815a001203cc0ab000901de054800480eb029c002407380f20002038c077000101be03a800080db01cc000406b80e20002033c06d00010196035800080c7019c002406180ca001202fc0610009017602f800480b70174002405980b6001202bc0590009015602b800480530154002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10a2339cd550ce6355a447c75314ce1d5a34ac76d0d29223645b84da91170ae415d833a9107227c53e88a4901726c4238846f131e202a440cbfb0d762ff243cc3f5067503f607e89a68af70d4c3e585910af521de43c8881137d21d603083468fd31fa457044fb89f6384a439c4fb1c21140e2818b6e881b103458647c18f822c72437c03900c60ba2394c219042e0d1c139872905dd21b610289fd041121a60a4812f040d0c3e688830f1a251c8e6248723189521966aa88711aad215e45e867b11421f3c1a042d191420b4437b485585ce05b41744851857a2282426c77f0b121ac2425c6c903920d44421c005068d21066428783190520f662b8c491426312a401cd111006344a41dc87b137d20e64d280d113da033a413c77f0ea1209600083270f65202e15e889e894312844d74807852610e2402c2ef13a60baa400c9b107fe1ffe24f8468877b0ef42de84da88d311c451284688ff726b413b850d08311fde4368869137d1fd64d280d913a603523f8c5cf0c6d180e30189b28a2f053411c819887630ec443889aa8867164c2ca82ff85fe26a21f2c9ad07e211fc20c43e3886626ba1f0c4a90edd0f761a9857a8203208440e834081f7269c07d89e902010f661cd8397137909764518a81113d002e1ee87f107b20f842098bab07ca002c59c825d1682145c1e08b568017145c1e083e316b62dcc0058b8c8fe3060c5ea43dd97ce2f943f883dd17ad1fc62098ba70a92154c299c18317a5104e29987f10a062dcc20983e316b91fc65c4850316da2d8c5b28b8716f627d45bc450388262d6459c842987b62cf2209c3db04ba2d0a1edc5030fe21fd420984290fd20f6a3fac40d161d1fc63e08b1e8fd31fa44d38adf0b2a2b723f4cadd00a62b7a3f1cc91000e324a3ebcccb000a33323eaccd9057a336a2fac5f5134e360c1e88d808beb36041e68d828927378c2498de489f713ec70784ff1c1913ee4d685f51c1e13ec70645f58bea26ca283ce2f074e38c221dce37001238e21f1c25d168e10ec3e083e31645097628387d5081a09723eac7c116411036584840d134a023c585418397922f2c0c189b08f8f32fc4d7829519791f160458087135622dc4d247c38b7a0d043e8889e846331241188c4a8f832c640528b1a8c9f2de45bd864f0c9a0d423dfcd0b1a3a347c6888d131a0a28a467d47bd93560c9c13583688bcb26cc4a78951106a17923ddc35106ba0d1a3dcc3f304de108a3d9c28d057209923d8c7d30bc11ebe3d5884a8f4b13ec49484e68f471c7c38e859a8f43202c1a8444b9b8e112c6e4429d8d560b1c14e83508f3f26ac3cd8a8310911e6e42089aa8f33072c4de42c78d4e0b1c3554797864a0c6c1a347958f0a19b435347939aaa355c1cf888313551e464d9826d04d626b44d58959104e25223c7c9b3128e2a0c4a744b99362127425c44fb89f61e3627f89ac89c7138c4d9478b8efe18da3c4c9a90ac20d1c02385ba8f0f0e240b4838e8edf0a4c217476193520f2c3a6c04d05f113fe4ae84ff13651d264d386390546191632283508e53085410b821b068e0c5c39489bc8e8b07340e7833a8e7f1d9c3b589a50076034a39dc9b1091205fc235462d8c5a269239bc9e5040d1cd60be8733828a06cc0cf472f842e0514104472b8ae60d1c01b80da8e5311e418c82ee8e4f110422183468e4b1024203833a8e1711ec24389bc8e1326a417f830313b60f344d3470793561eb4459881f12b21bda15ec9b10faa0af44d447039356211c53b88488547269c31c82a30c6d1bf64d780dd025e10d237dc56105d11bde42189aa8deb13dc1f884e88ddf23dc4d646d984320d1a366c08d01a11ae643f888506a11ad610189df040d120e24189b08bb3051c2ec46ad857a11ba352c9ad0886051c20e46a3936211c4513846a8bff0ca42ff4597919623544df405380a6165c4d445f18a4617c234cc98b106e227a2dec8370b791a5634186ef0ea514f63b6853c8d231b94371867d8f9a0d0233dc8350f9a2282338c76d0ce117d67068e0f0bea25844d54661893a198233cc77d0dce1d5a33bc9af093a11ba33ac76d0ea519ce43a887306a119c633f877f0bd1184e309864085fb0bf44d446679802305a10ecc49043a312a331c8d711551986149830481ff03fc4d3465d8cfe1d6a32dc9b107f6196624e86528caf212c4d5460587d618122f3c96d0bcd182e45e860a8cab198c32f465388d226c2328cdf706ee37e2308c8bd0c2118ce1f884e68c631f24453439f9aaa0e7c6ab44e1865213822e8c94b14e22542052c0a50ba2269a317cd2f1a8118ae6c683711b1d182670c86088c530fec26e4615945a1392308c7c9114e183e54485e08c1b262c3ab460b93161f24451453d8a7a19fc2df45ef8bde388a304c5ef1c4117de2fb89aa879b237c1e689a88c0f0fac2fd460589ee139a301c4e7141e1372300c6150c7517fe27b84e08bfb13f40e884e28bf726cc29085d48bf3262c45245f786ca286c1b344459b8e11146e445f59c1a143c70745f38ff2291c3fb45f183a213a22f7ce1d06f6387a2f6c49d135d17ae37886ef068117a63aa8a710eb5179e4b989be8bcb1bb437583408bc719b41a045e191ae228a2efc6a714c61aa22eec7fd0ffe26fa154c2a906a1176e3db87ee8bb3107450d841e8bab26cc0e885d48baf26a43f88a7b0fdd)) (q (ReplayFast.packedGroup 6 0x11ba491c9af0a52057c217490f9a6e352a480cd371a8d23fe68a8d2889e313c468048fd99d634023f1cceb1a0d1f563f187d491c3313c6314889989e31a2425c55f187121066128c388fd3309461f454d8a9a305a0c1c18317e51f5e5ed8bf28f8f060c5f647c197b62fb22abc5451082345a2a2c4f10fae340a278c7c109e215142ab8cb48f831f1c67644f18f8213c44878c7a8f831eec4808c648f77194447f8c508ca3157c47e8c3a8abf157c3f48c268abf15343e08c188a9b14d42a68c0280d3006c00e8003134e15cc02380ff05e601a229ac1830a6a2fba22ec3550026159422e418389f6060c5ee402b801e00341a9804d0b4a00aa192c3cd11c10c6e192880910260c6c3dd45418d82070442545258d161dfc3a843d793222222062c3d7018909fe2a0827e87b70f6c491440d87b62da42068651170113ee1ed85250abe2daa249c49309f5245624989149227244c48a49819b8a37524bfcdc31ba925f66e28dd292f7370c6e949779b4636d24b8cda31b6525ae6b8855a92cb354c6b249639aa235924b0cd531ac525766a88d6292af34bc6a149559a6235024a8cd0d1a41253e6878d20929b343c691494b8aa233da24ccc6f093125266388498928f311c62d493d988a316a49acc4718b9249e60f8c308017002c607492580163032491cb690a490f6e49183db167d248e59d8b548877389c21d45539c4a10ea2a4ce271c5514ce7128e2a8827104c5fb44eb88262fd2005c41300162fe2214c4eb17bd104e49185330aa6152421484131751248e2758be2923713ac5f0443b9c5210ea2f7ce1b0bdd13ee70584fa922b382427d48739c0a21ca249cde10925244e6ef84928abb37742ae462b9bb615722adcd7f0ab515666be85588beb35ec31585f51b0d18ae3158d92908333fc3ebc7c719d1154665d85508a9f32e42a74547996e151a3eaccb30a891f1e2ab87d50fae32c43e38cc08faf1f5c66747d58faa337224ccc81093114be63f852e8a0331f428047e398f213c22abc90f0aae1f8c63b8841190d1f8e3f18c94921f3184480cc4d11ff30dc47ecc230fd330543e0cbff0a9b2fac29ac18317b114965bf840c830719440c1854d0a6a2e845be85248307060c5e6465196ce157e59d8b5087bf2b3c1ef4507959a0f7a21dc55f0876141c71a443b887638f22afc55f0ca2141c7194651887638ea249c6511bea124c6f546518ca237fa2aec55d1be6124c6f4455d8ca237f22adc55b0bea362a2adc62b1b2d15662ac85f51b1115663158d948aa315442ac87c7199115663eb8cd68aa31f54672454f8a9e15443e38cc68aa31f5c66a454f8faa338a2a3c5470a9e1f1c662454f8fae334a2a3c7d519c115162a285470f8e330a2a3c7d719a115163ea8cde893312642a28841191d15163f18c9c8a5f15742978841191914be3f18c9a8a03156c2808841191514063f18c9889e315642788841191113c63f18c9689d713ac2a88429174a151a275c18317a11036206854f0a8a14bc5d1440d83062f3a1efc5010f82103427883df09d61fa2200c401135d1b866f684a11bdd199647786650dc209621e8cd771aea0f446ba83b91aed0f4645c89aa879b0f341e889a68adf26cc28f856e907726cc291856e826f0d640c2815b026d16c66aa8d570f2620ea2d4c3550b6216a203dc355010201ea47dc77f0ea1201e4d7851f100d1ece00087b2813f0d5405e809f00f51cde4c587508cab085c0a287370e5d18ce4d984f70c6517fe2ff89b28bb30d6432a43ed935a110c2ec4265800209b41f6826491f30d542d446018c02269a15bc2af056e12cc4d448f79366256c47689488b07160c4d948f58d8207045bd8b790c92191c425811f134911a623489b091e70e3c510839091d71b7425348e980ee02bc1c648e7872627a41c648e5833627dc0ce45f38be626a205dc35d0175139627289b289bb13744d944e789ce26ca217c42f135d0d861b089aa8f3b00043ce47ef91f226b22a5c7ef13510e9e1d3854a81ab03544d246278c4e2692424c8491355211642289aa91bf00041324847908e26aa3fcc7f913511fce3f989a8883310644d643e786b204da1afc35f13550d8e1b189aa86cb0d944d5436986d226aa1b8c37107cd0d9e1b389aa91b30d5403d40cf819e269206cc0d91349034606889a481a7034c4d240d781ae2692468c3530055108621089ac882f105c4d6441d883a26b220dc41b1359107e20f89ac886310c44d74439887226ba21bc437135d10d621a89ae896b0ddc25a465f800601a2238c471136111ae23589b088df11bc4d8446d88da26c212cc3590cbd001e003825885f70bec4d4447388e626c2464c8fb1359231647e89ac918323fc4d648bf874e2652181c30313510be617c89a89137253c4d940098012266244cc9471365225e47a89ac912725444d94891929a26ca31fc949136503e607c89a681ef03dc4d344df89be26ca31dc63b134d18f61aa85a88c7318fc4d346378c6e269a2aac63d134d14c631c89a68a0700242aa4447888e11344de44298a62140c5c18b8516f62de41e088910a062e0c1e08b7916f62e143238b6516d22d4c2148b38912326940858b6316d22d4c2148b388a07140c44888930a062ce42148b55167614043e0840d09e20f7c3f484eb159a275456748938a062d3c5a98b39085122465a68b531672) (ReplayFast.packedGroup 6 0x252e54f894a89d71b8427544298dc210a20c1c3df0dc2060a209c6e1082515163708a9f07be1512278c3df0dc22a7c278484b8dc20f7c42546518dc20f7c328455787be1b8454f85571a512d0e1ef86e10f8d2d061ef86e10f76318a59fc6e107be153229ac6e107be14d227dc6e107be13ea1e0c6e107be0f022afc6e107be157c61f49278016249a489c5071225124e2838492922b141c48a455d8a0e1572315c5070c5525de580897692e32c044b8455987a215622adc3d11ae6156a59ecb011b3d2cee5808da0966f057c1f34b35906e227a599c29107112cc60cc805d033d2cbe1f489ae8e93269c12985890e912cb61e688d711a626a41498388852b0a544d740d581ae274406a4b2b964a05bc1a349c9807608e44e44b299a220c6c6894add916e2b72593cc49045e312a592c3a3075626f2591c9ab011a14341af4b2193661b9c4ba889894f71b9c53d4b1f96f6191c5bc43db935634d41cf83da8cd305343348208963b1b9c33c877d14ca1d4258dcdd11b7236f258ccdc7121a37221adc46b146e11b2184c99f114d09ee184830b1379024e13d835b01261bda58bc08d011e1bda58ac7cf162722cc45049df934a034c4ef80d6962326c4244817d08dd2c3e0a58b0e8d9b269401d83b70d992b162868ac4961f00ec24881a2961b26a41878d1c96170c3c68c4b098bde21cc3048afe960f11544d74b05893a26ba581c3cd11ae0be2492c76d011a2692005c6e1124a002c0dd8be8801713ac0054b01936236642008d9a8dc32e740a68b9e8a0f1b844d843df8a0e00fc1ef4aff9c5a10ea57ec5c90c7911d624e8474946316345184afb91022f5a57cc9af05262bde24e842e95eb00bc2408af382960662578c2a10c6d0f861f089ae8c0b26cc28f8604921b2434485835094e3267c45045f78bee29c41a34aef879a234c1c94aed8b1a0f72575c28b0732239a574cb7b02162de2573c04b009e269c46b89a88f4f1e9c3774ae5809a2b8a4bcc97512f2139a571c02f11a12b864ba852b07252a262e28a8895bf26ac13d8add8b6e1bda524ca490cad2b6e4d386430b8a18ea56cc5c911f1245e48b8483890626b256bc26f118f0a3c46f43b98772231c4d54ad580662342569c6b30cd61ac2568c42f086e0a2c567c12d068d2b36359866b095d1c866958d3f1a9a1c82565c4a10fe511de23b89bc95931acc1a84ac79b9e37442228db71b792b160468aae958736f46e5440d98921cb462543db9a7235246ad43c187b60f042064ac18a0e00f41ef4abf9a322af66778d048d9f2fec3678bfc9577371c4868dc880b7035402d80d08bef26ac044839d0bed06ee5fd81bb17f92ae66aa83af1aad27e61a389c3006a27e250fc9af07c6287c21b4ab79b5636f255acbfb0d922ff2559cc2118512ac6149851f07252abe0a58200955b31243988c4a8d73355435c8d56824304841a34aab8296107a153c657054e1bda554c291085d2a9e04c80ba94f326a43f98a790ad52a965fd86c117f92a4e21f8a92953715cc069472192ca266c4b58d6d12e2156454d471b8e361c82551c593134d04965bd8b79023e04941a347218e4226fa550cd4d1abd01f603e88d8953f32b413c8cae953b127423947b59352166c1a887b50ff12a6e4bd8da1152a2a666d78a979b7e373a1d8c3b1068d2a56489862b0bde21cc29986090aa52a4e21e89bc95231c7c1a84a8f8cde10ba546cc29187927ae4f589b095131c7c38a4a73934e236c4d385cf0b2618da2bec57d07b92046335871d0e2d1a8e4d884810d45203e27e84de901b26ac3d689690ded1e862e5863c8f1b1db453945118a221e323a1c9ab0b6a281a3a0c811101a26fa39ec7650cb909e613d827913551ce639c873d0e82203a39cc7390e821d0c39e87a1137d203e4078350950f122401d82e695070d0452083dc94f7147c295889894ef1d94539c67f0eb927e60cd89f9034129c64d5827507320da2531c8551386066a094c9b30a46180a093c129024e26f252dc68d0ea129664d985230bf9295e3a88a650ead29562e286430c81294e244814b14a606040cc4a538912052c1368a3d033115fe2bf83dc948708f43ab4a418d161a241a04a3f8d1a11aa51ec17f06750a762a587f305b60a72519c6850d060d02518c58107b928b609e815d07cd288609e817907cd286e1748a1905d928564d585af12d2281e4d587ad13311e763d3879c8a5b148c2968898940710041f483fb135a27fe4ad863e93f7024c4d249f58f061d5a4f9c1b713e300e447249ef93ca0d9a27fc4fd09fe18fa4f5c46b140e11ca43cc3f310f11b364d282390d9927a64d6814b092209dc3fd8a35082d279e13588de93c70a4446f46058c0a26ca4eac9b309fa075427145fd8bfa26ca4e9c9b30a4613744e7c1d903ae0cea4e6c9a50472020406849cb84de237a3bcc7790ebe1d5a122c2450ead2726248814b138f065c5018198938b06844e1c1b3036e0d1a4e0c08d06c1143e13b849105cd13fe27f850f135926ee11e8678937308e44dbc13d033126d6018818711a1268e04689aa91df23b4477834093431edc3ce499f91720ee44d5499d917222cc45b89a5091200ec174499b9abe35841cf8d491a6634e24ccc9ab11661bda4cbc67f0eca1d624cac68b0ea1264e11781fe8a3326bc21f8519087126464d280d913c2034a4c1c47f055e))) (q (q (ReplayFast.packedGroup 6 0x373c6b68dbf0ab2244659d8dae82830504373898f111e08f442b877b14ad22fe0518a5c90af05fc5c847738ed2244445f45a9814a2972266c8b313462d9a260c08d0e0d054e13883468283050442b898f097a133426284d309a21b9c0a94457942e0d92229c5b306a1054e0a989ad0286054c4d2817f111e0f9c4d687670ee61db410380dd0902107c5b48457068d054e4d2815306b2114c495899f116e0da44d58b5f098216a2495c77b02fe0d644ca85bd09b62c144d444c18eda24ec5ba895288a705fc496845312b226ac4cf836916be2ddc2d4445389b62c144d4426388a626ba0a9c13d02a5050642b898f097a133426284d309a205045ae813d02a726944a18937128224ac1ac8153135a0f9413c827713562b7445b809311421bdc10082d70b5a08f41a082630ea5054e0bf83e706b223b44d78b9d16ee2e940a9877b079a0d0430688a50c3a22dc26085a913552e761ac83e7166e19bc5d2877b06821c3c05285cd071d2e564d5827513c12666046808f133103de07b89ed01f12d9e4cf88b306c92d7609e817f0282250c4c7877b16ee1d5c11e8b9096b725d44a9414182822ea442b898f097a13342688b5b028226941ac8ba90b7a263c25e84cd09a62ddc373817f16ba2c144d4888d0b5226aa5adc17f134a0d642de8b5b160a26a25adc4db111a267c1b444c18c7a02942e6838f14ba26a444684c106d124ee49d888e960b2c1424482af08dd29761c78a1d071916a60bf848904e20d1c5b4888e82832eac2d48a5d04f2050252eca5d131e2dda0a0c13f02821fba52ec17f04722e423e1c7d10f8d16a63e18bab1752215c4c784bd099a131426984d1027a2ddc4f083590b7a2e740bf88a109b60f9c15e89a914ba19ec2f5834112a625d41c7888f014a08f42d488eb0401297601d848905d60674063856093c326ac1b489e106c51f0e1ac8ba90b7a263c1e68883113e229415e899f150e13342698b5b131e0d645d485bd110609e4452899f113e0af45d58b6714ba2e5423f82730de20d1c3e18ba0972b263c1ac8ba90b7a2eac4a9898f17292d9e0bf803b091221541a3886f033a2d9c09f87ee96b726bc09d8b5a974300dc5d04bab90ae12f426684d309a224bc5d78bab12be25644d681430d6a2eb44c7877b14ad2eb60bf848104720f9c20f8b3101ba2eb25d7c4bd09a2133442b8bab12b226b40a1848108312eb60b88346975726ac1db808d06c919d651986749753263c3738b6e973307ac0ef8b98974f1df43874ba58ef626525d1c99f1141297652e89ac973f028c1c7485790ae26ac40f898f099a2e8c4c78b77173d2e8e4d2888d116e21440bf89a9174612242374ba3893a26ba5d0c6fb13512e7e0bf803b091226e24fdc7670b6e189a047c08f13f52e462448b90973b05fc45b89a5007612244dc4b9b921a000c1a34729943600dc3944b998eca28cc3a94b97914a136c3844b9592761dec52b4a5d8fde29744604b9380060ea41a34b778ef62dda5c8c03b03311bee15786fa96e705742174b71806e277a5b6c16f02e6201242bcb6d08c613342698b7316da122442b8463131e14e429d84bd09a62dc423185390a762e444c7867f0eda1b9c3a94b9180722e0c4724b71934a00dc5b84b738b3a2dcc09c83e6896712cc4678b818fa61f0a5b8cb83171e1b7c3b5888e96db122442b898f0a7214ec25e84cd09a62e042338b6c8f3b23b43ce4b6d97222db45c186df16e12db65b68b7307cd2e4609e8201047a1b9c2a64b8f827a2e3611c8200971722f44504b89876e2a1a5c3c14308311e763e6879c81af269401b83b701ad1a1e343846e970b1b7c3b2888e9707070c0e383d896e31dec3ab876716e21daa5c0c17f08dd2dfe120820096fb1e0c5bbc6e714ad2dd64a285bd0d0a1d4a3d3c9ad068223bc3d34b738b3a054c4d74b71806a269242bc48910ad2d86384888290af263c25e84cd09a62dc44c78b6110ae24940bf8b6890af0d6442b854c96e302344d28b5f0b392dbe3bd899496db04e42ce4b69847a2da25b5c77b132d2da609e8b3090af1bc44a2808d134a215a5b0c98f097a13342698b6116d2119c1a2834b131e12f426684d316d600e4172806316da1dcc492819a96db1b9c2a64b6b96be16725b4c08d13492d9e0a6819c8ed71d943b5819a96c30d141a582ef085605cc1a38b5f011a26925afc6e716bb05fc09c83e701ba223c3b38773040d2d6e0a9817f07cd2d660458364949b33ec4d48d191a36200c67388fc93df034405380d283932fec5fe81c103920d1a3dec3cb0c8b028c1c44643864e09ac4f787bc8aab190c32240e38332038c0cd4531934e14c4526855496af1f2445e88a296ab0804072820496a709c41774b518b2614c25a5c107021226f25a4c13b02a60f9a4f3c3270522279a5a3c177068d29de3bf8a76968b26b423f87fa93ab26cc5a2840913aa1c925a2c9b309fa139427381d30ac927562b289d496470f0427d8ae916c52c061728a2505d92a564d58a9506bd2b064d5808d1646143454aca2b06c1292627e83608f8f235c44f472186de0d42370c9ab149221122a6c98b111d141e3708be9134a2b045a787c70cce2bec2a643d18a0e0f445808d1f1a5a3464390496b8a0e2a5248dc3d112d517d61e885f48fab1b8448d47bb953e1f522a3ca9f0a8d0f7e37083df0f7631a22a7ca9f0a9d) (ReplayFast.packedGroup 6 0x34444098d12990f08746294c859362122451f4b9b960e2e6a539ca730f0a269a641c4f5074d320645987c9114d31fe369877b0e792a764d88a9d140a196a358c6b10d5e014c25082f898fb267c4598a868967262c0f481df0965114e22989aa98f700141a84a7793161b7c53b4b9b84c62e6a63ccbd917c531de04380da98eb26bc57b849d18e7038421c4577935a0f9423f80eb0841114e229857698e31b9c6284bcf810e2f3a370c9ab10d61b8257bcaf7135d31be0818087019d28764c58a1c98d3233c3184c65843608544de49db93520c0c4ed82fe958736ac5614c63935212a402882f898c326940818be292770efc49d4c099366302c44c4a9f98ea08f46394413953e104c5058bf08827104c6044a0b97f62ff45058be88c97349c692832d104626aa324c6490c960d4262ec1cd07fe2cda62dc08d0472080462cca0d03fd31463bd868d0ea12d9e459899f16ce05bc1b04285850a237a627c47f04da0b9a626c7cf0af9203e4d98565101d2a761fd8a9c94eb060457248c5934a0edc01d883888bb250422e47ef935a1fbc53a88c4988f06e40da89bc988b16b431e4be5868e1b640458bdb97b22f6c5f280ba87c326bc1f084a9052628d42184c3f97ae1f5c6028c0703762fa43e04b5f82022d7a0e0c1450382067a61dc5f50b2b356c6ae88651a8a2402029c59500a6269a61cc03f07b930de046820098170cb440f89aa8dc31eac3704971903e25c259dcc490456312a4f2c9ab06ce27941b44a13879a2e724b8c95912e1251e4d984f9176d24d64a389351892312c6208a13186922ae459881f115525de4c7875492e326cc31f8a6f112501764d6841d033e066402e87268ab7156c4bb45478ab625c2280c5010a8d13ae2758c08953f104c6054977967625da2a8cb3b1b61153e2a78a9f0aa233e2490c54f19e91b1e2a78cf28ab335bc2ac46c3873e26ac35c86c70d8616c2255c4ab124226a2568cad1135d2a9e0108aa69397222c19d8879139527064d5850d138128c63bf875a8d031a04518474984a21d22587c239161d2b9605f8ae4965f26c44908b2f08e52fce36e85af0c7928b60bc8a2c9307260c4d849b5856a26d222ec00d08b9231e15c88c688fb012c5f94403880611f24f3c2b307fa279a618c82d0f411e76404879710261c822c0c8350f3915ee2c0857a88a3371c6e4844b08a10fce1f9832704de1eca2e0c6d70b56170431e427d84f209f23ebc7d50fad309e1938394984b22dc4524c23934e026407e4bb98dae2ee260cc95f1121305e4ba8890982b0ff41ff833a981f1b7c31f4c0d93661c9426f4c03829607fa3c6c77b0dce1e32600c3fb135d2ffe4d8857508fe11aa463c3fd118d2fe66b6855897db164c35348f98b5a23e214dc04d01fd0a5e14d82970d612fae1fb83f906752ee62d78ba08ac722dc2b149d9934e03f44ec80fe9237246c4b844cb9786132c4c78beb17da22845dc89b113520af40c0848908de12744d74bf7852626ba5dccbb9027a15b25facce719dd2fce05f817b15c5036601780d886470e2c14989ae863f0c7c19189bc97df14d459f866703762fa25f6c4cf09762ee44fb8bd9133e1f145d488b7065226aa5f5c4cf09762ee44fb8bd91786263c26d899f0f8a2ea445b832913552f9e45b88a497cb01d403c820497c7269404387f497c31f443e98bd0967b356c2facb3d1ad617d2536c75514da1d4a5efc76d17912f765e88750920b24146e44bdb815602c41024bd9814e02b41024a45934a1664522862c95931adc5644bd5893e26ba5e9c99f116e26ac13b835e97a31b943718340979f008400f80190db22a9a088c021003e2dec5bc81250222269458f89a6963736946d58dc11302244c2f78aff0c1221cc58d862a979b2f0c26d88b3177d2f2e11e8bc98eaa29b43a943239a220c8c689431f9a260c7c6884a299a2228a46894bc78cfe1dec3ac4bc390462f0a5e2c25d17870ca44d54bb9899e12ec265898f1772208c5df4bb997721f140548207047a2f0a5dcc4cf0976132c4c78329040208e411e89a5135622dc44688a113520af44478a6d17721d525ddc9b109122eea5e1cbc109b626a445082bd17712f063aa8a6d0ea52efe19489aa977b2e2c33ec7cf0cf92ee64d8848917722eee346846e977312744d74bb79366137c51784e48fe726a446b85930fe52ed63ba87630ead29864d388d70c6d275e0d089d7033d1936085864d13491c4e38a8a610e25035606a89a497670ca44d5882311192ec60b98346975f08040548206964730d43918c3d18a52c364d28b4f16452a6659d8a988f7f1efc5864bad806a06dc0d14add92be2b725d5cadd13552a9e2b98aa68db3085c36c4ba9934a00ec11c80ce886f13f4274416b885e05ac21b4ba5905220b41a04ba1905a173431e447d865e09ac15688c6888f00c41734107820e0424223857288ef11f423b483d98b220f461a8c3c973b26a415784ac97030ca429186f4943b20ac469888285fb26a417f8a1d05f9272e146832713952c4e40f8b1296ef0ff44f14b75881a2ab41a8445188a226f22bdc6810af52da640f8b5f916e22825aec13d0345090612085be960b2e0444f49a385d6285c174472988fe1ca202fc05f00c2033a4a1c1c3038e26f24a0c0bd017e0cea49dc3b51379050609e814090df21544378346925b267c452492b9abe)) (q (ReplayFast.packedGroup 6 0x23826b9c9ad0922308a54bc97b12222a5c4b54d7193662fac4a34acd8ef62b32486cdc7121a37224dac33316ed048611b819a8097012c05f89b48237046c090487390e60cea015c031005535be05180f6847f08fc1df8c82989b161c6264b87935a13e45c34d6d8682172c5f94d6b8efe209c534875489e313c418788fe9847308c4d64d6989de13926b2c8fd11fd354618d89ac988b03dc4d34b0b82860f9a55fc09b021e0e8c05d47419a221d0468946eb8dd609663368258883b10744d647038dca1c0a2d9cbe90b65166646b88a685330a642cc49a199fa26a4673830f157d1c0e2e68c448b672d0c58545698ad216cc38143dd8b220f723d4c7a9134116de2db8d509ac72ae41a38d599aaa0ea46ab4b9383a634aa585c66715f62ce256cccfd135233c46828b0a8dc335546ab8ab917261ae20a8c5ad15b104e60a8813888a71b8422946c18d821b241a84c5d827a31726a9c23d0eda3502696cc491822312a527c5550e92162452786389a5704f41f34bef86ba0d4218dc14b17dd010618d82ea805b00b40204cf789e223fa2aecd5b0ab92eae3d48baa901320241a84cd9902a233c4534c398b2230e2439c56d0f6518264398608984b22dc40a8c249867128c13d4c2591a6229a60fc81511a630925f7c51112b210624fec23d0ea525564fe8cd88c97192c67b895495ff33dc57f4b3993fa2ce45f74b1b99ee2c6a1e8c64b19ee0f42283cb3913fa141a4b5ccf712d523fe32588fe87bf2ce44fe83de92af192c4ab462f8c9618ba0c1cb39030513c659c89fd09e1212e59c89fd1095194659c89fd0ca12d0e59c8b4296832ce44fe8b40967f2ce44fe8b3e8a6b2ce429a43c196720f02333c9fd0ccd157e4fe8b390abd249e4fe8926801727f40058c1f186517be67b85ee8c1333dc3044cdf8c9634aa60ec9fd1839306e4fe8c1a9187192c6964585893a26a2177c58519be0bba2c2c8c30b0a189a6a8c8c31019352e0a584f90845010602088d0942326cc2738a1109bd337e1dc8cde95231c745484d47827e0f9a611c14b09f210622abc247021a308a2a2c9fd0c962ce42a288ff19f2155a584ccf7122a2c226a1c21d186935060a289d71a6f04ac103490d84c60d744864d319366180c0e9856c9a5f09e44024d2998aa30844204d278b3a26aa692c959011a26aa444c8890a01348e46b8c80981f26cc4ad8c0e9a430f34469838a9a2f04fc68ac491033130264488a8b1811343e148838c96a3269c46b8b509a1b1724671478f99fe1e3a683c2a309e5340e3d68cc6827304e41f34d0189220b9267fc9b3103e30623c7c9b3103e1e3c4488511151608040a589ac99f333ec5148cfc99ef26bc70a852b1c2d33d6621883c99e71e0c3ab4c13814a026c31c4c11845e08ac1a349fd98221ba46094421936212244f5441d884227f420e486d8db221b2656cd5b195933b6029859105f933ae01c830d134533a601c86fa99cb24446df4ce38fa21f4c1a04ce193660fc44d985230bfd111e1db844699bb0edc66e4a3d830228f2561c8fd11c323843dd455d8aba17d45614cdf807e189a66ec03705e1336e2ce832906d5336659c81c902222fba66bc4f9040d33564d28089076e0352669c3f109f22aaa43fc3b710fd334659c89a716ca2ba429a4ccf93520f2c02889a9094a0abc17c4137828604da586cb39134e2d8c58f853489f72ce427d8b0c990f30ac61e8c86999b22cc08088a099971b1c6844aab935a120455545fd8a460ca427e85a7147617f2664c6db0dba0d02422c3f1128d08962b0822504f51e6e4d5879b1502211227dc4fb07822c7c5b24cc7935622cc32b4cc58eda1d52340c7cf0d012b06244846c8ddf05340a586ee8227044c18e8370948b016401482ea90ff26ac13b8ac08c5b18b42cc8a45007e08f40cc4721875221fc3904cc3806a015c0cb4cc18b2215fa65fc9a5020a3282322c5290c891ef614985290f7932f61ce809b11e532ee3b3888e99731b7c44747979a221e5c6894cb78a02314c6334cb59a2232ce3ce8d129963267c26d4caf864e0cea656c5f51b5528ae1c48a2b071532ae05683469127224c44c4ca980722e0c4724add87b617d254fc09b068d2a6e56e89aa946b04fc20c4501953e14023ddca9f0f7514be54f852e92932a7c4a44499953e12622a2ca9f0a8913c654f84f08aaf2a7c2ab4417935a14340a58417146a1062535c9a501c62a6a449ca6b1125329e4d583470b3a09c41b347218e420d1a565c49d15950a0e14188de994b0edc4d547f9871e0e341e682950ff1328e4d78293100e038421744f39352235c14e43a789e60e9a650c9a5006a2642332c66d0cc90cb619688231355327e1e68aef01222ec264ec68911f5326e4d883fb08dd1a463e7869096b720ac5ad4c9993620fa464bc48108dd02461c9809107112a6628f852b1135184646b861092ab33bc68587bf129a34b44aa8d3d12ba353448d8d5f12f62fe454c896a8f7f342c3df459f9366207c2cf4c959366262c415889899271d9c3ae4c9183aa0cd4050807a991f26b40a48443083d2bfe69c8d4f12ca246c4bd89130bde2bfc30488730c56373c6df891117f2357c4cd8c8d90ca3512559cc57107a1c8c5594c8b95721ae40018726930f26cc373898712e62242131c263160e0d1a200c401136132262c6857e8da32fec3688bfc9027) (ReplayFast.packedGroup 6 0x331c70284651142262c40b89fb007e381c01f848903ea15d240bc9a5116e22844c582af1352229c46b8b65119e33ec6b38465056a26bc5eb84290826002c6108c2d126a380c5a684fb0fae339c24f8b230a3e2fa400981d3102e2e4c5a484e10f8235c461a84271a66301c4aa8da51882371c6dc8db110822acc297894b1bf5381e0e98e0683eb07545db81fb03e9381e09e8bb703eb07d40cc4dfb8d8e37ea702c9af198e26c439d848908d606042b68b77198e26c4244846b134a1cec0c0849d13520cec0ea8553911a262c2b745338a66154a6ffc6df0ece15326fec6d30ef61d6a6fdcd09129a18bc325892b081a22226fcc9a71a1a298269fc9af13620af46638489146e11ac0c0849d13521cec51f87d30fa215b45918b77131617ac19d88fb134e321c4d2849d111a26a25adc98b12b22d6a591c51f1a6215ba11bc2371321204638c8a5110211afe5918d828c932dec3248b788d7b1af435f89be947336c46c144df9472137a08ac8e1081a2c9c69f8b7b16f2193c08a80051a5937de1e084fb16ca2d3c6fac7671461374e1e087c096eb347460d4ac39ba62b0c6298667000a2dd2216c42d172537ce27e808d040937c62778b4a9ad3144c6b44def8da6324a61dc90f187537b64678c80998f331c4d74db3808e197a6d8cc2118521fa46e94d7b847207ec5c84cc79362263c24e89a9111a26942308c7d09b5292e6a78d5e838b2fec0e28bfc8f77308432888e11a861eea424c8b3198e292c424409981323112130c26117a10c761238007837a001a18bcc65063a0c5a112c225044609ea69fcbd711c21eec5568d3d9b622fea636cdc71736372258dcd391b65255e08f80ce9293154458d8dbf088a373c4c08d7a88bb004c00a845c83e3077c0f8454f9292153a24cc4990a9d252e4a4894a8bdf12644a545498bde1522299c5ef0a65230e4618956983b230c69f4c1b918634f2275c4eb1839104e2098c1c8a5f31b42974c07980e306a6f0c52b135d1ac625786b0993f234c64f4db59bc226ca3fcca5d0ff1205e0e68db48a2b14544d944e189c226ca3d4c8170f51302660489b28bfb17f44d94cc18f9e3302644c68b1911284e46b8a1292e325c44d94aa7803e2a9a321c64313551b5e41086d6805702fc01545b78b6e26aa669c7cf0afd324666989ac990f02f464845d38ba626ba4b5cc8712d537ae01a8105036e011432f458783aa0204100457d8b0e15f26f4c081013d37565bd8b791baa04926f3c239155d37960408b7e974f173c5d34de389f2137a140c28111bd2d0611e875280ff025403f417b82f605e419d47bb96821eea6d9cd5f1a9236ca177c2ef134935f604580ba949f246c6af8d7c8aaf1dec369875085df0bbc17545018aae269a18bc3170db1094e4d38253149d0f7e1ef850093f727ec4d24de189ee15945084be58caa13f45f24d1b96962642557c4f9155d32fe33387e893a332fc2ce419d833e27440ce4c3f987e306a66fcd1b19bd377e3be8dcc93b315cc4ec4ddd8ef61d426e2c72318a50e4e6e2839299070a4c6414ddb8b361fca6ecc0b10715358e5bd811516f12fce3338d6317f922b61e58cb283e307c45af48a9915a232c45441198b922fca08bcb79022e0462694cd0b1a51358e5eb8d629bab001432440f781ee269a6b7cd6f134d1ce662487391895370e5a689a517ae269c5b18b1f167103de051824901ed344601982ea836b1df43a84121836a0482526c5511b7d28a60ba834692ab2d345eb8dc30cce00144aa481399ce26a467e830f1ac920266888d131026202214cc2990c4d142666f8a291499123e6828d18883326b40a5848f0a1210626e9c96b043a314a1d6c4d3097a08021d2cd551aae0e941d689bc9a2b00ec68a4d638cce2ce447a8bfa98d731ac29749f19b3627c46b142639b8e098c6e44dcd8da61d9c3ab4cd78296335a6e5c77b17a21d42599c51f067615b45994dc581222ec60318bb0980b301460d4b75956a2dd26e1cb4d134a2f5c3338b39154a193a5a9c30716a532ce19a8cb29b77026c1d7838a9b6b04f459b4db397f2356c48885f51635138627e84e09b6315045fe4d4b8922352a36bc5af0dad346668c8cde9b5f021c2b04dad9166136a6d4cba305cd368e02f8346862f0c5c6324da183a6075419d4d9f80f202c452e4d9d9166228236bc6d715f9366e6aa8d571ac60eb41d28942996702841c441518dca0542325cd09129a18bc6738d4519de192c6828d551aae0f444428d111a1225343178ce71a8a33bc3258d05157232cc1e8492b9a8a2ca43708d1d12ba230c48d8d3d12f6353449549f7840627dc1024d998cce30aa5f6c77f17d9365e3338840958725ac6298667164e0722390cd551aae2ae439048ff958623fa6caccf11a091c8644287209b2721044704d919a92363e68c8cdf1a712b6656c8cde9b1b26a414383070601362e696800516e936265fd8bfd03920d743604d299a0a0f424b5cc2b1a5124ae495896a9b0f00cc0cc4c678a0230ac6338d29986a2c8c61e8d289b0b25644a94d8398ce140246cc667185630f203fc07f11b12d1e1c98091168d360614683889aff00e418682ea9afb2fe44bd89111b7e373c6bdc62b1611046608c89bc9af30a3446f45158a2a13bc2714c838122158211dc23b190526864d08cde9aef26b427c814b09222fac20c4d759096)))) (q (q (q (ReplayFast.packedGroup 6 0x2dfe62c8b7e9adf05f464c42038432080a6b6c0eb03fd087e10f827a9ad3235c671825c992f05f464b44b199c612c262ec8d3110515c62b88d6c845b061c62e4229845a08a41a34d5187f635a2516c1d31459328e4d7851f19450bce4d38051049231ea04cc9a705e602642b0437182120dc269fcdd70c5524164828dc69a631ba43ad4bdb810e2f6a694c9af0a3e2be2688c05305f933260e885230b4d2b060be8ac08673074c0ea888a84ff09fc19c44858eca33243a9423f890a08fa683c7d711023012585c77d0fe105760c281d302ba2c2a5adc6e711de2d6a61cc217187133460b2816d13b501ee4d28941067601ec0328b550ae61fd2660c04b067531ee4d383cb1add31760c2833a9873052435a4bff8ece1d4a297cc530a5d2fce3968c7b182107ee0fd81e70b4d2dde1e084fb16ca377c5a74b1b9482155a561cbaf068d01064d88041093e26ba530c9b3131633fa250c4a1136128de4d28b4f19a127e600d8019003a27e24b5cd1d118520f647087230f7515ae4d983eb0a3e169a184c7bb10960c22255c80319cd11961e08b650bc10c2639188e085ab06cc4eb426185aa0982020c041135d0b1e11c8b9083830fc45ff4041861225ac5308ac313621b8c57986e9131e208c3bd84ab093a28dc231845908c226a440a8be1107a040412e8bcb06a6164428f8b77079a1a9c35582c70cde0704232833b190e32cc4d28295198230e4020856a95e71a2c0804ac394c2263c3bd8309103a2084520875095472ab45938d3c907b26a43bd89a70b261e546fc883c94c32984184896b1046147c3018a371361298640f830892d70c2440f89b292570b4c2a542b185623442352cda5183635344b1891b1635123e6108c35180e2a34561431b935233f4187848e86130c244d88b931366262c3738975164222442008959135a0c6c24089b08a5725646a8430993622e4c184852b134a26cc35285ed13511a964c6888c8c9708e4579452b93622e4c1848461135e12744d489b3131a31f426d4417936623bc4b84309861226ba1e8caa314c10c264d88b93136612744d48a371c022f5c2148be917e2375c6b3898b111a2d3c27d87c1180e0f444d9898b111a2694373877b12b222442958dad09b6296c122803b091222e463e8b9105ca0af415a82b30f8e227c4d38839061201ac09e833a87a326b46d38481088a1a946dc864b135a120435284451b4e26a44468d671902235c4d38b6507a2105c69943d1934a2ba44d488031b722d3c6eb8bd718be0f42325c64b082e34ca325cc3517ae10a42098c2f18822acc005893519ce252c62f8ce719f626a463586c71a12192c4a68d830c5e25ac4958aa50ccd0f4667d842917d22fc427d87c1180e30d42098c2f18822acc0058935167e25ac297854f12a218bc4d48d451b06248468483d1125634142068aa51aea33c2212c9a716ca10925dbc481029614342114549934e2d8c5f9443b8a9210ea5cfc98b0cc52e6e3b38dfc972700fc4d683f10902308a5a4c8b70b31294637486df09b91aa636486a88cd71dec369866a93fb172431b4117822e2dea4fdc593054515fe2c8857e90e728f4235425384a2094a2accd5b0ab100fe4d8803f093e26ba41ec9a9134e1dfc46b8d06902f0d3c2744811924234223dac03511c91c762b68b33013f076404f43a784860e9a335c66b0e3a20423d4c72510e51c660528a2a8aa717742f944b39352166c3da858b14f100fe01f89ae83eb13d46f8411594a21c6201fc9b1007e12744d48cc71166045464088d7134e321c11c84db131607d2232c17f1a5507d624481f508ca0b2208ac7a9022a00fc4d28b8b131626bc01f89a50b6e0ca44d88cc7146e147c3014115822a26ba212cc3518422fa45eb8b4d09f61f0425989a4822b269401f87a91716262c4d88cc7022a26dc51b81d1093a26a440b8552822b00fc45989a5136212744d487a91716262c6638bd708522fa45f88b4d09f61f04603859916ca25546d88c21186a210408a8a370a3e205c69841159b7222cc45383cd093a26a46348599134e147c3d68b8b131628dc30183290726195c1538425128e36944018cfb17ae10a42098be917e213ec3e08c07185e30846148c43107a002c49a852f0a9e2544699862f1a8a2d947018d671bae317c08a49b782fe3172212cdc71b9210946dd8b9a859315d416489b6822b2f5c214841317d22fc427d87c1180e30bc6108c29188620f42978d83022a24846788d28902f0ad40fa47a9807e26c43e489a9093a26ba2f8c4fd065217c228ac9fd040112ce4aa88410229117e2918b9e872714444ac8bb686130f344c5888d048a038c0cd883900c60e4c145834700ea02ac47941dd847a37f20d2c8cf09661a6447787a9068106560eb85828263038c1a3403f807e331c4d88489047e00ec69f881713f6117c15782b508ca26a44dc88e50aea069404081d50ada321c4d388d70f8e0c244c58ba905ca137428a8131032a07744de49fb807e34fc4d88cc718fa229c4fd89b1093a26ba4fdc9a911ae269c64389af091228dc235873b030215b45bb833a902f00fc01d8d3f1362122445b89fb055e119445389a91372235c40b857493f700fc01d8d3f136212246638da9131607d44d74817990e269a0fac489146e11ac39d8181164500fe4d8803f146e26ba01fc9a5116e34fc4d88dd70912) (ReplayFast.packedGroup 6 0x21bc08c81a50112255c5a841198dbe149464e85bd023226aa22ec68d0aad06966ff89a5007606941388489075e134c22e8a3d0dbe263c4478e39047a38bc0448b60932315cc4c84c7d903e223206ac08901a92d862b983af02820d1c4a08ca0966b28ec4d7849d0dbe263c1578bbb1c6d28d64d78dc51535278e4458dfa93c312941578b10834b06944d489e1146a26ac45b89e3134928d64f081a5135237fc4d289e31bfe26944f0899f09a212f4046836093c70abc63e49e1834a26a426884bd098a134c51a881f105626ac59a89a7079638b40a08dff134a278422e888b13c52cd64c78a35106a1b7c41b86fc953726a44d7829316c128d64c781a51352214451d8489135e12742ab80958d1a11ba03ec09500f926d64d6848106d728d44d641a5931e26d415e836b135637fc4d286df09a212f4262803b19560d640a08b351536267c3bd81a4995737fc4d282bd1356207c3e389a7190e15d20d2c1a5134a207c3e389a70206097412283cd00ea033a59ac9ad027e0f921b5c9b5057a37fc4d284d1097a134c4c783b7166a02241ce836a966b05042ba808306c2207c3e3845d134d26d66ff89a5166a26d45c44b35931e26ac40f8dff134a31f426d4a9b931e26ac40f84da936b263c3e489b50f8e269c6ff89a509a212f44f189e1162508de4d280bf005e26f45a5823693c70ebc2698dff134a117451e86df0a7214ec4c7839d073605044a0833b005e00b42ce888f1c7208f423d8d1a936b37fc4d286df075e134425e84d30a7214ec4c7881f106a20dc4d589e113c629041ce839b134e050422e8941147a0cec017802d0b3a1dec4cb8759047a2644071847b16951176050845c875f0ebc4d782b31369278e46b8b350df9216646588a2875f0ebc13589aa8eeb1d7c3ba87568fef022c1a3808d134a1e02399ca5714861cca3c0c88f047a1db46288d408dfb290447d45ed934a08e401a8838875f12f42698a3b131e278c099813504ce0ebc37e86e7103e1e045dd84db0bda26a23c0c77b0ea11bf624488b7117222cc4ce89a5059e08e437e86e7134a08e43bb8087091221bc3c046fd9292051423186fd040d1e063bd8c7114ae066a3bbc9a504722d544fb8ba900be32aa253c7770f021fda1d7c9e304f209ac13689ad026a04cc00084d1098a263c25388b91166207c54d89a50076122436f8959075e1a3471b44a793c609b44d6895904d604d40998279103e13442628a3b131e195c26d88a513520f3442989af18ea127471a43af8dbe223c71c876b10de38dc52084a70b5e02943cd83af10b20e3271cc6df111e2e1411e80e29c6f1dec3a84e3599061c22119c233040d2d864d489af18ea1274256834700b22d82719c49f1621278e2688a3b002e00542ba89e3135d38c611c86d917b6051435a40e181c22d1a101c4bd09a6050409e808b04052d6e3738b6f16b533066438cc091571f244554de59bca26ca5bec81f16fa26ca508c98f13162842717c23d0ece231217dca2305f5049e0938b4b0a611ece20387b28dab26941db89ee80eb02ac03a838e88af1b5412c43639356115c1b14c43935602c422b80a8956730a46218ab29c5b007c00c809b0b3a0e3a054c0b101520d8a715c3270522239a714c0530b2612b2713c27706d5371614980908abf00ec0cd43df89f61f545f88c051856157c6e283de8c8b0a443224ddd94823772584cdcf0c562c22712c9b31316207c31f4e238dba18f2710c47b08d92e360408b8c9c3f09d44e14e1d934e2d945748b429c3726b41f48727155538664c58dac9c2f26c41f4849f08e12c2648a8b090c12263c2994a2793520bec51383009c2b2f0c40f851f09cd28564d588211429384e3b3850d0116300e11e8c029c2308f40a581989c1f1b9c44c4af584722bd20e0c1c11361350e4d2808d0472231269bcb4f134a269c5b28ae90f7525260a28d37034522266dc8949135d0f7e27d87d517e230143e086671b62308432883df1a862222702c6e914ad37b659d8dd482a30abc0a84de58a42169a64bc1490886106a0a8c151192e0fa44d74d91879612b2622c9b312b2311264bc151094a325a6b8cc3917b52e360a58b8c988b23bc31f4b7d9046207c6644a9f82861ad24c9c8b30cfa228203fc07f0675234640a8dec80ff36844a0807e8ebb02fc4684417810e264a0a8cde51c0a26cc54f8151134e014445b881f09b635c425689ae82a32a7c6f289ad1c0a26cc40f877d0dce054420b86850eb92a7e4d68e051c1e2a7c2008d90953f269c1e584a500a237944d289af05260c14183830d13661b9c4ac881f112237845be8c75153e3112707ce051366379458e451d860e1472706c1d11869382e317895c9c1320544464e078dd21d4a702c4a51c0a28ec588447988f20c2c4024e05894a2b0211fc539047d0896183830d0449203e6d0880e849f093c2814df18efa37c26fdca75067537c63728a569bcb0abc4c784a5158108a63b68de51349089611482248a3b0a1c18143d38a3a0f4c2814b7f847a2dfa6ddcda11bc536a65e88ba69b2326cc4c589708b3f26cc36f898b0b3d2f6e36c8bdb068d04de0e681368ebb1db43ae4c1793661b9c60b4d7582e235d22aecd490ab9048e08e8123068d35d60b284309ae30f342fc4c1993661b7c60c4c598bea36446ad4a4f99de1efc6858c1b129a35344618965149d)) (q (ReplayFast.packedGroup 6 0x5c413c814b075e12f4269898f047a0eb45d7886902820d1c02f89ab02ce0ebc08c802d135a12040a5823d075a324451d8c2302e2134c25e8baf10d20d1c02f89ab103e023c13c898f147a119c231808100ca019c4d288b70dee229449783cd14b608bc049416796621db4114868f134a0cec01a81a300c6015c15a881f0eba26744d38b17125e23ea049c7830915017e11e8925010a28f4598402d8232134425e84d30a7214ec4c78489005a0bdc02f82bd16d226ac04989f706c6059c62183990eda354c654834682cf263c373888e8127021404581410ae9017e02f898f0dce223a02fc4d3097a046402f809305ee00b424484d10a7214ec51d876d1aa6059c244881f007e11ba0b3c9ab06c632a42ce405f81260bdc016805f0912046425e84d30a7214ec51d898f011e059c4d5881f12b231f445b884705ba26a41688d7f04be00b40b389ab116e263c40f88a5079a31f44d4809300be12241d784d1098a0084183814105620cec1aa806516b61e1a12fc25f06de05146a982cf044a1ad414c862c84bf0d1c043825f0eda00fc237425f94da189c447825f0bd50a6614c82a8859f2014177416781260b7c02f848902320ebc26884bd098a134c4c780850116050419d803313460b9c4cf834505c20c1c0b389a911ce20ac26d409385ee00b402f8119075e12f4269898f059e024c4d58085142e022c0a0833b091200cc04586e70f1a1dec4728a43129221ba167c2f7005a122408c84d1097a134c29c853b131e27dc18882cf044a26a463e836318861b9c3c08bb10f1a2392188c31105ee28ec18b86e70072134c25e811913ee00b4268898f18fa26ac62182710f020d1a18bc9a9091211bc24e89ae85c31b9c170830d0fed0b864d484db106a20dc6ee4093903e256445b8092842f085c170431185ee00b402f84891476263c4d189ab18fa19dc4d442f7931e31c2170c219062e0c64190834680f70d1c2b0828913b500b616f83af134a00b408c84bd09a605040438b8e805b00b44d28c870ae900b60168c87147900b64d282df075e250403d89a5007612242698119097a08e44a482df005626a416f811900be350c4d5881f131e269401d8489005a08e426984bd18f20d1c42a899f09b501ee643833a805b04644d2823905be0ebc26884bd09a6006400e814100f625040c082b500590b7e02f848902320ebc25e84d3131e269c16f846308c20b8400c801d0072050417b82e10032017c01c801b134e0b7c23084630912263c188899f10de2c744724311807212241888c7d135212744d74311935633ac4d189a900c61ec426d88e50d2a16f217bc9a505ee269401c801d00360064244899f05d221bc37d877711ca26a4046808111ae26ac19d825d06a61f442f5877f14ad0bde17b881f09b626a424e89ae85ef26ac4d183b7011a1dda170c98f134e0b7c17082f7134e178426d87d1106e251437e42f7935212744d742e1934e0b7c230846300be122408c84bd09a6267c170885505d20c444d382df09120b8417b89a908c6046426884bd09a6263c63e815313762522188c9a50eee08e40438949068d0b8617b89a9134e0b7c23184d1097a263c01d89a518fa054c58e82e085ef269c16f846300be134425e82f70076269445b853d05c2054a17bc99f08c2118c2448119097a131426985390a76215417482e7044a27dc3e28347028a1ad411989a5186622dc29e89ab11ca0d2c096853685c3046425e84d3131e26ec6a042df9476263c16f84891476263c15e86e7045d0b7e37382df09120abc11742df9352235c3e38699106a1bf2155c4890032006c6744153933e26ac2ce836306d21f140a9422f812a23ea101c063144d017e02f8a7d05be20dc2fc83cd05561f244d482bd09a2131451d898f045e26bc02f8a7d05be20dc2fc83cd05561f244d482bd09a2131451d898f05c2134c25e83af0232017c3e489a905560b7c1aa89af057a28f453e88370bf20f343e787cd0bd6080c02f82df106e29f42fc87cf0f9a17ac04788630c79080e4fb82030676013425642e195d628d2117c9a7143a2cd451a42038232134c51d8141040634ac117866f0ef625d438b42df80be263c3e787cd0bd63772155c05f0f9e1f342f587c914fa046426884bd098a134c51d898f13561c1c40f89590f5a023c153865711060b8415589ab103e263c26883af0232017c3e489a911060f3426984bd0e0e023c4fb89590f5a29f432b82bd098a28ec5c78991134e28746cf89af15360a4c1d48aee855726942d68bbd11de254c4278311160a0c9447183d705560b7c0a5851504010b7e441884f05ee0b841e687c913520af43f782df110e0ea451a4515847a1532155c14d05561452582c5eb0df9017e4c78c3709a612f408c898f160a2e2c4d28239011a2d546f984d1110622845d183cd099a2d9c0588b61068e269c02f80350f8e033c4d48055144e0a4c4d74c3793562c4a59ac399050e2bba582c98f128a20dc41a8ddc9323321c4f147b58f6a0d1a4abc239186d0466244811888bb05841248212834b2694071899082332cd44d486df131e06944cf898f08ba04644d38dff0dbe263c447823d134a00ec41c8b8503f22e420d2c4db106a20dc520877b0ea1046659a89a911ae1b7c4c78dff111e32743bf8525134a08f42de84db160a296c3e38883133e0af401d8e390ed6) (ReplayFast.packedGroup 6 0x44455c84891bae38045a78ba91672047c6d88b511b0626a467e8cef061e19dc3df831b12a218fc461837f0d49039e4d280e711de19dc4d484db0c3a2bf2073c9a5013a2ae42de8e010c7e14b44ac89ab1a6a0e74579864701d22d4406f80e715a903a66738c2117ae10a42098c2d169a13ec61f8ab318d61b1c00589350bde35144d48cfd061e34244a88d1d0c5e1a9418d8cef0646360c0748dc31b610dfe4ac8d3486231ba44c581d1039a073c2928c9d0b7a084447d867f0d1a223c11e8ae509121dfc2ba88d3114a0c44469898b11f61224346888f0efe000437e8c310b96023c30e89a517522a1c08587910b2619dc4d443118e8a00cc62d81990f8a079431d88a5183e185c245837f1812219c18889ae8c77269450e8ba9023e2d4431d89a910ce19dc64a43119c521902096c8fb0cfe1224447823d0d1a15d40a58d15033e066459889a500660cec18889a9111a26ac321850d0f7204b42ce4ae5891215d44d6814b1a2a2b940cc89a50eee00cc4d5833b06960c444d4421193161ba447d867f0912223c11e8525193a16f434681cd039e15d44cf84db114a26a41e688d318c626a424481cd039e15d40e88677135216f44c586e90c7e14b44ac89ab04222fda631c9ad15ca11bc24e89ae8cef100433b4bf797ee28aa309c8d31862172c3094c5b80662824437819a95cb122443c814b1b0d1d7611e80330eba189457284db13511d764d289410eba039c3fa443d935e125421e84349887263c52b4c378cfa228a619c2d30f85305e0a180171b4213e45d7487f90fe26aa43ec2a70cae21f41a84c0f935e12741fd880698070ca42ce839497d72fac19d856d17e709b46bc4bdd8ef62f725f7c1011b592ec6010802313520abc2b08289093a276a314c51f0c512b560c082b515a90a9638b82a50e1d2e8e4d388d705452e664d8888b0ca5286e0e886b493df269c2e788d30efa18ea367c6cf17de072243ac9ef10ea286a0a0c14113512a46336877b15220452339c9a5020633521d8c67300060ec21c6c28b07320e325b3c17d058d2d864778c0e88eb1224157847496b7147c1948aea96b30ca431f4b3f8b3617ca07dcbaf1c35011602280fa966b120470b4b23867621e46a34b219366207c6224b1d891200ec42a4b0b936613dc1f58de4960b0e7c6ad4af3813a35f226fc9b309be138a577c29307960e52567c57506d12b163bd865c857f1d5c15f8754958326c424f83fb08e122ae46b88aa87db26b424083ec81ab26942b980d5068d2a6e4c587c714eb32742de452d8a4614b4536c5bd136529a611c8ac4828f051c0d9819c924726bc149892283af075c0ec888a8fdf0a4c3f74a35803e0064605881f1a4e297250ec9a5128231824a4c9ad191e28644a44a179bc626ca504c03301c5192612b825515d219244d34a0587f626ba500c3410b1a2a0a37ac94117fe269229fc02d0de913ae2758bfb082610a45eb8a0917f90cde4d9898b0a7d0bd64d58823066d026617a80988593289416441a3967e068a4f5cdbb1365279659189b28917122c4d549e19c6626c24eec767180527063b68e108a3b14744d449bb9b2226a24d1c49f1add252664b89ac88f30abc23c4945999226ca497cd511365249658589a682bb10140ae457f8d1615fa48cc68915e50eee56089b0874f0eec1d34195832a26ca471c77d1bdd185668189aa89bb26cc30a84dc8ba317444d9409f8662027a03ec0bd00f90ac641b82b08f6727844d84115822a1c5a1fac3330f6504de1fa81368e631cc45f94887839e37a2431c2bb14e9206e4c787508e07206c38143b187623552427cd07187d212604583628ff7007400c81c88fef008c00f81c88fdf14a41c547a5807626e23c5c9ab04e20e644f24781909226aa2edc41f0bb6067a02cc30300b20be23bbc9ad029612443fd47079362194c50284728ddb37843d24659936218fc4d784010cb116862d089aa8d331f544d882df17e22fa42528ac08d2b383c4d9468f9352320c14983028c6f0af4210462d891200ec1db86fb055e038c5c4826b147910d64d78439140210d22bbc2190aed09d61f483470e4e09d45db43b19aae2ae41d84627934e16343c545db96622b3a2d6c9ab04ee27022d0c26b06c1064e0a68c5a8323064c0c880d08aef022c0ff43b3935614141d98b588a2b09ac46344d38912268a262c8d704b912f63aa8a690ea1122e0458485873a0d921d7c3af13650996148826485f726a4254805105f6318a085c63702161902241c3cd11050f7e4c586df173212121ebc9b3131620ac1d7cc1715162c821d6c9b110020ff419d43a992b238921b7c9b1030a10242344369936211fc1f889ea813f020c04f434b931631f21a2c98f08e50c9615e82af0b3226a2190c561044a0c6604589f6862f144427e889a862326bc24e83fd01290c0600b80110ada148c1c442f793520f3438489dd06010bbe48c848285c30f3445142df980a220461f42dd93521f246ed42d19116196a167cc73085d0ac63768afc855326a4668830710090a664d7829318e90a16133828484bf26b41a382730b4108a64d28037020a034a0d1c3df1b05059e13c879a8283233c2ed41199aba17d206bcce30f8d024e4d2826b04e225041a3857301ad01964cf84da80bf26b413b8576805b00b44c786e7111d00b608c802d192228ec4d684811846))) (q (q (ReplayFast.packedGroup 6 0x24ae469882d18621d1c452487597d2220446f44b9956631aa177c2ef09712156244822e9093205441789ab09fa138a2d3c98f1149138e2718a3b0b4d1e1e4d8888914761eca2d9c495093626f22c4c6a5135900a60148057033515562ce8849068d14762d988408a0f296461a448f898e28aa210c7630ee226fa206c2af0a39101602c834686032d1c21c429f81da273a144cb65134e2694574850684a726bc14484410869079e2028a2c83b725344a78cf91a1102e65eb89fd0172269c5b183c1187e1f5c42a8b371b861dfc0ed829f1361076e61081d103aa30a462f8c35187a360c2478c530f82103459d8be91baa2ce45a789b102fa076c00e800503ce15542c4874904a618e41e680a50602130c267878686030c0443a89a8853f02e45b183c1187e21544fe8bd7053e02e44fe84210dd2269c3bf898f0a4a327447d86a10d3e1ecc3c8429f97d21f042a48b4f12561a344d3877f053d24ae3b38dfc90eb235c4d34791934e26a446b87910f8e24ac43a442193fa2e7c210429f93622e7c14f4b5398ae383462040b9817226ba0edc2391a5a00d40ed4955867615b46c04301936212945cc40ed8796028c1468300817303b405c89b103021a344aa877b13fa1ba439b89e495fb13ec3e049558dd2263c62846679352164c3ca88d70cce2552542c26b171125564d485930f0a295414e48e986722a72076c0ed03aa074c2ba89b081db03b44fe88e913fa26c424e8ae491d31ba41e08b6509f62d3c4d489b1169a1b544c7848908d5236e2e788db0c811b5646b85930efa1d5c64e86250c32228c333cd0d0c81152e4d88489158103b64fe8bd7187e215457e8be90f82199c3fd8ab503ce03b45b2895515d2141c2a58b9f1361152e3bd829e85b71ba44c78756853f26c4244846b131e3732076cc3f10aa2f5c57e8be90f82199c55a87fb03ce2cdc54289fd01da2d5c5a940ed93622e7c4d880ed131e122423540ed93521dec37489951b9a32744d2829f00e202fc4a080ed00022e942b88c5d196223a44d5429f8eae08f464e89a90b261fdc5fd829f0f92338c36b84890daa26aa14fc2db02820a7c37e42db9352235c2c987f30a960b6c6c48b5b04ba26aa5cfc2b3056a36825abc9b105720aec6d04b53936212745724b37801e005c6d04afd93fa26c424f8ae513620ad44d882b31b412a1654289fd1362368425082b315c91a5e5eb8429187e1a5c6fb4ae5936212242374ad5919e2d5a554c9b1091211ba542c4a113fa26c454282b513612a16244846e93fb26bc1fd89b0938b040401f46978d421a5c5f48bfd11bd079e61081d11852317c61a8c3d1b06362c62941e183c2079c0cc41db98922c9c0ed89c491bf2fc46024875934e27f41a0475d8eba26b242ac1d118be319a36ac9a500760edc36a886e8f430acc46f4447856a111a263cde11816131c604461381a6215443a429f905a1e84047829f11a608f430989a502161fd2260c08f0981297e250849f0cfe1aaa46ec68d1931175e2c988dd123e175a527c7c9173d28e60c08c9881e726ac40a865681db03b40798b32944322dc66c4a0d9882315a483c059168d240e4818907137d1fc62d98d928c0b26cc19486048da3269c3c287f0816301e4058838e895b26a41ff8c151116009425646c597f62ff436286cb137d18062e486008d9f1b44367494b93560ca427e836291d309ac54348c9876e26ac4cf881f1149222644489b09183027451a4889894a0abc1dd48678ac20c12089c3c502251efe40f8be68f730f244de42a386ba0a8c2b08d10886f147c21b46298c5226ca3c8c9a70efa37e20cfc039036e066a072c0e50256067a32ac65509120aac5a9834689bb26cc29084dc82b7056c510412d860e04b22d0c9ab011a13f42d0475d9182297c464473391462a1445046a582963452323c9ab0b3a0d8a321c11f0112033a31dc3b70076143a2fbc7c90bc1172e13482808aef2ebc2ed452d855e3212245c7830e6d11d60a18b36889f0fec23a444997f217d42ad8888820f041c224844f1695121605280a30857269c3bf83d087bf12241578cea86ff13dc2fb4323935602242424311955226ba176c835106e28cc1ef4211934a08f401d80d083cb0abc4d482bd0f8d073e64288fa836712240d988e4826736fc4be8b08825b09c417640e9933e136a073c1cd039e15d40e8898b0dd223ec64e888f0a4a19fc34685bd047a1224108831101ce0cec00086fd025a2e4401d8a8703c605140cd813302aa1e4443780e9135e14a4191412d8dd2262c0e781cd01ce0cec00086fd062235140e88525193a16f410888fb0cfe1a34447823d15ca04b46d28d6717ae10a4209800b0912375c2ba8e0118be339c4d28b4d1bfe13ec6108c3f185a2acc49a8c6b12961b1c074863f0f2225640f28511135634d4321857708560e7c4f383990b3a098c0e48db7149e28e45eb86670f821dfc52d873317d10c8e4748ba883cb078c0f28a9481d319dc4d789a913ce22344d540e786221ba44c581d1039a073c2928c9d0b7a084447d867f0d1a223c11e8ae5025a359c2448dd70efe15d45068c5f0066316c0cc81e303ce039c5eb823d0912316c04e80111a8a359c2de875d16c60f0461f80e90c4a136c45289a9079a19dc31f852d12b226ac1ce832281d3339c6108429082630b45598c6b0d8e2d8c00589350bde) (ReplayFast.packedGroup 6 0x26aa34cc699082613ac3ea8be9078213ec5b28b4f0eda19fc3bf89770ce226cc4d8817d0a9626ba34cc00b0d3230b449a8c5f0bdd2bce1e087d495db30bc6158cf48d3331fc61045998dae22dc0808ce30b31196e4d48c5f0bde2bb40058aa9126a30b4610865b0d32262c5bb4699987e26c415786d30d32263c5b5465b93661b4c4d882af18fe30fc6fb8b770d1a263c32d89ae95db104c27584290faa2fa45eb83c109f62d945a786710f0e26ca1f0c16107c1283661a872314192aa60058c2f126929664d38b6515d2060a518c57301b50e9661a800b127a24d43918c211859094e4d783e904a506fe6cd81bd037e0e922e9cc47033516ce2d985d2945b1a2441346518ca220f250dc8bd0e65280634686a29087074461c43f9811a13f41b5c1d3171d0cb61fc8b86833b00540068da1171905e64ab8239028a0d1c2b9832c827f26b409f817906d6387c0ce464f8222358c421864e93fb04bc35a439993560e645ca422b84561c5a2cac90f0b29271e51e8b229323269401d88c901a126363c18a5692f329046fa494f8d1a28c24a6c2bd114d0eee4d8849f07750f9e2008c0112e1053e4c588aa827704ec0a7840907cd04c613884890261140e28189b28edf147c3b746c99a6a26ac4878b04896726a43e484b28a132fec5fe87fb0d92243218dc31b0a12346249fc219073a2bca495c02d170123f65e188e7981626ca44ec9b309f20fac0e88de490f713f4274c4e3005a0fec27448799a32337c67c88fc909f02345aa435786ae26aa2d6c9ab076e16b2423c9ab06ae3682419c689192520be3748da10002377240cc9b310660eba3dfc9a70b920f423cfc9b309f215aa136c9ad002a09b23a5c9ad03aa3684136c26d1aed1d1e28f83888de326c40be8ac08c63235c31846d58cee0ea2365c4091a55199e11c872e8c8321e435146378cde183e6008d28888726bc0ac844307c517e66aa887b1aad10de19484368bd726cc40c8c188b4326c41578a9c8abf26cc4c781d109ba0fec4d8450387f61372252ccfd13520c3c4a8447d957235643c4446584e60d1a22cc1cb164904ce4888132880f125c71042d793560b5c5c943f5849a140a1d0c14514350d5e1db85a0816b02d43b68bd6865b00d406d42f98d120402173c5930f0a236a16bc2790ded0b364d5879f108e09e4295429d8f9e3222066c10318ed02d606689b3131626c442780b5019a10a414e83c116c626a46678293135d0a765f48bf1180a2ff416689b309f62d343128771053a2ff45fd86cb136620d445288a1119a0b5c2f38694853b0f045b184fb169a187c312829d14821b9c47d429d906e1bc431e86351149055e2f586fc816b1db442784fb169a189406689b3053a26c415e861111ae0f045b18429047a00ec05a84fb169a184401d8625053a1f4c15e88d707822d8c11e89b10912055c2c988d705f1055e69e81031316136c46487bf065a16f4173832313560d641ab8746816b12246028bf117d205f44e3819b01c606b4588846d016a263426d88c90f7e0cb4173886f064626ac1ab815702060a864a080da853b183c2cc40cd8bf2213c214876d08fa2fa45f88c051362033423e82a1053a26a446b859309f62d3431283c116c60af42cc832d05f234f451282b5190e0e8403f429d9352122414e84fb169a0fd44c78be10da90fd64d8848909f62d341e08b63190e28f423583fb135d0a7615089a911ae164c27d8b4d0c4a178417c898f1352164c4d884fb169a0f045b1877f0e960a7464384a1147a11b21d0ca3d0f490be63c28a54854326a44d88011002e101c15082bd105d0a864d880011352235c2c984fb169a1864312848905f2263c2d384650efe19041508be10df90be64d884070e0e128430c8a3f0efe199a066cbfd17f6072c4d884fb169a18641e08b630796218c06682af1361033617c859311ae033400a80170f0a19040528b33135d033627d8b4d13620f045b18863019a321c3928a3d15510be65fe8bfb039626c417c849d135d0be61e08b63038a1fdc3fd83a1079626c41998407051a0fd438382f90a7214ec07a8b2b07210e861e08b63136213ec5a683a1081226421d0c3c116c626c427d8b4d190e28f457240cd9362128c27d8b4d07822d8c43181c5019a13ec5a683c116c610244c840cd8abe14e4252846308b207243b38287132236844dc80cd171e13bc25b84bb137a0e84473455f89f62d341e08b6313621cec4c844a587822d8c04d84fb169a218c29c853b164a1d9c26589911b42021c52e84b7171d11f64d883c116c611f425289b108fa101c00b801109f62d340be823d105e0af431b8aa9035a11642af44a593520f2c028828d094a0ae417c482f89f62d3431285990bc224fc4c789e5135d11f627d8b4d07822d8c64389b10c4a1e1c4d4889d02fa122427d8b4d07822d8c15e847d105d22762cc85e1065a24fc4c789af0a3e0fec301482f8f4a0cea3a3c0db04d625022fcc5f91052213c27d8b4d0c3e189449588d3129a20544d5882b105220bc4d8884f09f62d3444e8746929b228c52084fb169a1dfc46986190ea2173c13086408e8f26cc4c786230e961d1c5008aed129a13f44d9898b11f525364a689b303a2160c4d7494d8cda26bc6d483fb12f117e642784fb169a189446988a5131e229c15e86190efe17e44d985cf0c82164c4d48a9d135d)) (q (ReplayFast.packedGroup 6 0x3e65f4887c818b1b3c6cb40c396ea2114056ccf91a09029e699883f1a69010e1da8942804f09ec1754025855e029c4d989af05260fa421a80250e4e12744918529088602b41e589a7018a010c4d780ad0796269c1e680a707d2030c0138a7d131e229447e889c808711fc2b082ff008629142d2840b03b102b64d78293093a0fa421a80250e4e016429482df11ba029c4d98af90cde02b44d78293093a0fa421a80250e4e011c1868304815b269c3bf8bed004e1fac3f2898f112602b440d40c5935e127429482df11ba0fa457c866f17da1fac3f280c3935e127446e80a713660fa4013898f112623ec056cbc513561ba458540a7935e0a4c1f48435004a1c9c24e80a7134e0f2c02382af061a0c12053c2af135e1dfc24e88dd0dce1cda012c9af0a521274129829300320274012877f014e16dc4c582af11ba1cdc2f48d6b0dd208f443680ab0f8a348445240a7804a02744d7852907d2127449189b3014e0af415d81d70ada17fc41d8b2d112626aa053c9b311ba009c4c78d6b09962272013c5290ba900961578481135e12741f4846f134e009429483f50a7626cc4c78c70804b26bc24e829307d2146421e8025004e0e8c5928477068a11cc2378539136631c2013c025134e0f2c04e89af0a52127414983e90a32248c57c843d0fde0e54240834508e611bc46e80f9134a029c4d288fd00e6009c19d80c30ada272c0aa80c5136626ac2a188b70ac60cdc42988610a56106432b88f10ba1029e07e80a7015a043c4de81af021903f647e89a70796027407e80ff041a1e0c02680bb1c2615b404789ab13661f142b18853059904364ee8bc081f32f3c4d34025934e0f2c280810d013a091c07c8025135e0fa424e892316ae15b44d98481068a31c42374b57935e0fa424e8481135e0d142378c7111392d4e6cc8afb0ee51ca640f88fd0c5119963448664842f085c3944b39936607442eb47838f0625da022c9a7020a011259bc9ad07d21072505c6e70a9913ee27d8c05180e282c57e4aff9a6626ac6dc8afe96571b4c5b54b2391c207246cb4b05997e32dc3ea821d0e1d0ec62fa83b11ab52bde4d38b63163e2d0a576c1bb18092b3e0dd8d9695530ff41478af6886b26bc24e8434952326a41498cce94b326cc28f84e10ef6381252ac4db133e2fbc44689a509120b1c01d819b028a20e4043886e947326c424f836e946b1db432e4a198cfa286a456c51f052622b24d1c32912410e3628f838c92cf0ca428f8da110f5253e4d9851f09c11d3614983cb0e9924ae33f89770d261aba3a6c9a911161d3419d49278d1635aa490c52103a221ea1fac3cf07e9230e080888c918328cc5ef48958ada1e7a449c98f04b921ce467882d113d12ce4d488cf09651c3e61a8d968837106c4d8441f8ef61c3a20dc48910e50f8620f8a1908350b7e1f089ae851336842eb415785be263c0ab89b3051226c41578a9d135d0f061e08c05180e282c6e9487d95e62fc4603887517ae374a424c7731b3222045eb43a5924e0e9225cc00b0f8224d450684b88dab1b544d942a3854626a20c1caf30305211668f8c1a9083347c60e48339a3e230a3f4cd1d1839076e49081da8fc3248468546c78d8e076a3ebc6c71a151f5662a8d8289d713ac61647cb89d630ba209c41318591f062098c2e8017104c00547a796721fa23c6cb3910811dce59c8c2a89f713ec3eb476f89f61f521e0c3c10fad15562aa89aa87cf262c1f346db8db620ca320c64113611b2e42489b28d332b3c4d8469790fa26aa074c98f01d116962d28bea8cf71b6c54842d185a226c20c2c98b0f1904ee0c2813a8cc71dbc4d74407880e26c232dc17f0d9518c64958ce08c1b28e44d843a9875226ca2fdc82b118108463b3821088eb073423a42ad855a2fca2f7c9670ee5175e42289b28b6f20ac51a44e3912626ca0ecc9b30a46076419a84e28b33138c4d9426d802209b22bfc5d71351056e0e6815a8a93003c60b4499934626c216ec7cb0afd0a2663f82df13620b744d48c5f131e055c4d981e119ce2f5c244842908262aa461784990e4631ac5068b5315da26bc37883fb0b06140c2fd88fd135626b445985b70c620a2216ec9a905be263c0ab81e119ce31fc61f8549112a26bc4d48c3f07822d942c9877f09f62d3c5eb8429136212244d986f117d22fc46028aa50da6295434b82dc8a930f0427d8b65169e22f431845178f9222cc080866285bf145c5a782df0a2e15240ab89b303c2339c3698525036a1df434486a10d3e1e1c3c887871352350c4d5859909890b7e62f84fb0faa104c4d38b6514b22ba416f8aa909321b4c6358aed16722dac5eb45498a2e2d3c27d87d5082607846738be917e20b7c5548c5f09321b4c6358b6b15da2f5c14487c10a4a15246a189ab0bde1a242cc8ccc8bdf1b4c0da45998dae19f228bc7670da6223a0abc6df02ae262c5b5415782ae30fc27d8dff169d055e4d88bd70852104c62f81e119ce2aa424c8c6b15da262c2cc877b0472122401d86df0a4a296c3ab8a2d0d4a145c38086ff0562055c3d387e10cf516665eb89a716ca2ba459c8dff169d0e9649a83a4897331ac24c43a5897212620f0c1e118be17ba0f0c6990cb62f5c2148413155230fc1e08b6509f62d3c05a8785001624d46168c21074a00ec36989b11bfa253c244868b0d12078430685990bfa) (ReplayFast.packedGroup 6 0x66c04181b9034e2054453899f0e7e29ac084851302d5024e4d7817d0a95020e01d89ab076e19cc2b2808301aa024c172817306cd093e06d83d70f0e26a44d380db11a6164c49241fb857a27820d5c3b7194d04ce13b8446822729245df40db83f6262c06d40f7834633ba06dc9b1135e127c0fd86df0912036c2928c9d0b7a280c0f2822e81b707ec4d38dff01b6207c6a189aa81b726c40fd87e9007612240be89af01b61b7c50189e10a5632e407b81ab0ed5041e520882681b7036c4d781fb0dbe26c4083898b093e05f41768a0308d1041e06d898f1655036e0fd898b026626c44d781fb01b60eec0f28837106a2c6a06dc9b102fa1fa4244803b0242055c0998db917ae10a40dd89af093e07ec36f8c5f1a8a269c5b2804b07821f6c3e08d99141a1afc63581131c020f644d58d35073e279c1ed895b066e2a64511824f15d6375c59a8469111220046b38da5075a25042ea80831b8e37240838b070ae6036a1edc13307b626ba1ecc9b102fa127c0fd86df103e280c2344113936204cc0be87ff135d041e1db844b08a2041c1ec811287b726c40be89ad0902385a180c34705160c02099c9b103f61fa44c7802d02660f6c4e489ac87b719e436f86ff05622dbc64e85bd0a8504ce4d889af134e2a443f4804b18be2f5c2148b6507821f045068c6b097207ec0168e01131e36e40dd86df1a8a1f6c6cc86bf03b604cc4d58d35073e18bc4ae8579135a36944ad8dd71ace0f6c244817d05260abc1e58677116a20fa1edc5d507b624141068ce70dbe170c6a18bb50b2e182a45aca990eeb0284515457993921fa2099cc5f17ae10a45b283c10f82283463584b90376263c0fd86df0fb6366435f81db136226bc4d38a91091200b4700817d093e35144af881f19fe261c501896d026627243f44133935a36944c08dd70f660af470c8cfb1ace339c3ba88a1199633bc45a8579021e34143a08905026508b611687fe9493208c69141fb98fe07ea522cb4f1c39211e3698846818b031447048478efa310a0fdc9b3136205f44d784890fba0fec28f87e9148a285c5c8884713560ca40fd484782fa12243ee83fb0f0e27844d482bd0989041e6e3844b08a2098c08383c501362c944234a45936226cc4d7817d0fd2147c1fd89a7009612244d982c70f4a15b40fd47dd931e2b023edca3719751d763ed87dd0eb90f3e482820d0b2d093e1e7824e8b8726142e143a7890e0e9a50bc6d30efa09124cdc98f0f92131239cc73911c11fa64d28dff0fd126061f3846e8fd326c40be89af13661fa44c787fe8fd31b4c4d28767111d087e10f8560815b35140564793879a0972056c99b015a353235ecd4512c625746a6839f1a66030a056c7e9015a21022fcc7930bf21af23fcc905041a26fa2eac1db089218bc2ea46c38bba1fe235ec6bd0d8522ee4d684f9142e097a224ccfb1352204445d43db923633ec6658d351b7226a46a288bb19de35346828d5f08922fe41ed89111a3236fc4f981af130224345844a2f813a0e7452e40498ac201241a34807935e0fac4034a2391fa2d624cbcc3d0ee6265c6cc431b99e2341418d4a17935a13e464749ff895633da099cd1902651cb6625872d1891008e01180210f2d06be11a8251035d096e12b825b035d27ce00c801b0f2d22ee5ba84ab0185211e03a80b1017517be4d581d30aca211a2e1c8bb0bdd16ae2e185ab1c45272e5fc8e03152d190e32189a4932f1fdc6ea496580760edc13b863b144634024a9c11f13dd17065d285c10681242665f85e891eb21e469c48f197e22bb243ec71b022921d604f89e290c31b7c4d9484d9a3221021b0c9ab076e020c1b045ff902217fa061ccef018521164d6874b142d1f866cc8cbe81871f84061483f936230544f047ff93620fec3ff4135890226cc1f88289026a308a404c8fd114d1fbe24f8c9a89cf26cc28f83fb09cd0bee4d4829307960bea2fec1d10bf90d864d5827709ee0d82162c9a51372273419d403f858a00fc23447e38aea106a3ebc33b147a2bd2144c28913651f164d68727166d1e0e4d2803b09122c746d182e88e9b32ec3bf8b4f132e2f5c27d46cf903e254a364c6b71099197e23182fc8caf1a443718ccc87630ec46d5464189f235c22ffc30f16e917d64408d991102317c63f85d08bd3087465b41339b721fa457f8d4d073e04ca2eacd4d026725846af891b17f204ca2e8cc211609102e20585f48a371fac3f685de8a27146c28989bc8b6f0f34640459587d226ba2a3ccf119fa2b646828d391082353c4b285471abe35842b1c8651a8a3522009c08d1491003e4d88013001e05fc320454396c226ca22ccbfb17fa071422c81c88a7f26a424e874c8a570af41e6889e8a330af44cf88a0809306dc024865e8a0333bc3eb43bf8472052c240817d17590e4645084db057a2a744d4438b871628bc1c8437f86520fc429f85fe8487263c44f4147935612040a3837e81b700ec1df824301b511de4c5867888e719fc566444399e21f8a21ec1c91b3110662408c228817165436443a3865632ba1cac51309de13a219bc40108d22f544d84319825e35b217fc9ff13650b7e2408b30859b36645fe8bfb134e2d8c47a8b5284a705f424489f2841b371c4848dc883b3147c6e241af90120c3c4d4410f92d602b4419410d89f621d45eb40ff84320c6207ec0a315dd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1afe4c78e088d53187400489a9134a1a1c30e89a90ca22692343c9b10d161a24461898f0c9919463bd89ad136626c4326898f17661d44374879f135d19364d6847f13660fc42eb81d503a615d4235826d147918864d9852303a213e42eb8599131e2eca30ec00913520d2c4d245b18b6217e448e86aa8c2f2d944d38b050a262dec5bc81110c9a34f22f3c67f1989165618d8d388aab23bc36743b99ac61942004c9b1001226ac4d489a5077226bc4d3877f136613f41fd88d716a20ca4273894f131e0b6c37487bf1bba185c3e888a2877326bc4d289ab001226cc27e89a907f60ca44f384e7129e36844c7853b0a721ba43bd83af1c0a223c6288b5b047a12240198a0911ca06642aa81e31706252a1d7c98f119e1dec1d788cf17c21b9437188a3113e20a45d28a4107ba18845e443af932a1d444478689174a090c2d38ce30c3a2e8218ac67f17bd06163448750801326c44d7859513161dec3738995134a1d4434485bd135606142448a5b075e00244f3802d12ce0ad41ad40099b722d343b78c210826043462f83a5156631ac6eb8a0b0ee22ed45f48bd715fa290c4d48c29077229fc671892d1ace136c45886170c3a00245bd82b116ca0c521dcc9a50b2a262c0c284890dce1dec52d83af132a1d4434485bd1bae282c3b88b4d0ede3084209810d1566317c63583a5176a2fa45eb8afd148626ac4d48c291b72359c54d84db113e2d941dc8617079e2dec18ac513062a369428682770d0e022c54a4009920a08342f38009137d1a1e1f4827702960b7c3938bb6875f0ebc15b802d06b50ebe37383af106220646ee46118c22339a304c5510c11144e21e851312122bec1dd465b99f626a44ff85448c7736e44bf443787f610da319c445135d16564d589ad0a1a27a44d745138bd210f2254c1810381124e2c586a8887b30d461e8cb715462c12086c76f02190c5669a89ab0e560c521e8c9b3106a23da1d8c33b0746343a18ac4490c5e0482189cdbd0876374432d41219a8a0e7c09042b988922dd435f8023087906de1868cdc833f269c5b28ae9077504864ae8120828f258459e891b1b5625fc6de8dd10fd103de07b8d04821f1e141e840d592d6043c4018bf4810736e44d78dcf1ba2371c6e48abb1b7a11541d8406980d2036c06a89b1102a020c4d6819f010626b40a389c8833f26cc2cf898b080205f44d7847f03ca127c237414793620354423817d0ffe26ba09fcda7092626b2090c91b0db5035604189ad139203543b286d3178d035606d806901aa26c404189ad135e0fa44d3804b1316263c51c89e481ab26cc4c5819e80db13dc7134069810626b44d7806907d226c2034c0db00d2234c4d78083135a01b441589b1093e05f4240880a80db26cc03489af0b2a020c4d6806d136205f424089f90fba285a036c595010626bc4d989ad01b601a446989b1093e05f424087dd08de202c15e88fd0e66267c0a34069935e020c4d6806907d226c2034c7b300d226bc4d489b101b620ac467849f02fa020c4d68481101501a64d389af0b2a26ac04189ad136613dc06a84a9136205f424083a710c618ec00c8deb006a06dc09f8313062a04842b28513057218cc2cc894113c614ec0368a9300d210e231dc9ab135e020c4d689a71366035425489af100e147c65183cb0526300c04d872681ab020c4d689ab136613dc4d8848101aa26cc4d789b102fa020c4d684810fba26ac06d89a9134e2b546a140d58c7604cc13b82b3136a035419d4595810626b44d7880f0dbe26c42ca847f1316127c3b286cb055e1a1c3a946cb810626b44d780db101e26c42ca847f1056127c4d488cf101605f44d846098b2e1b2a249c609158e18ac295849308751dce4c78dd70ee5203e4d989ab0652020c2d689ac900306ec46f47ef8a5610ea3f4c54b0ee51f6e295853285730ae456b47ab9a9206bc6c741838376060a3d3c95d1542246c4e547738ee614ca339c97f0ce51dce315852a8db72a8436d4493892625fc30584451b6d1cfe6d586088e5733ec4d4895109561b1a36dc97b17f2165c67286cb8876373c32d46738b2e373c299865b8c5615ca2a8c55112f918f62a88dc08c1724444be4609922237022ffcd4f1ac117f66a689628bd735346b0400b801624f22eac00b1269165e70089128af3380448a45739c0218222a5ce031225150e70189148a57380c3044527811e18f223ac98b13650c0618089ae88a321144d94135826a26b2225c80f1365069e0d389ac888f1fbc4d84419883226b2009c0131355107e3bf86da87eb20ac36543a78a720e9a1f7c5fd13650f8629383f4865b0cb44d643db87c226b21eccaa9135d0d6e1ad89b08277074c09d43bb85da1e9a1d6c1d30cb50d9e1f7847486c317fc22442ed89f61dca172c0810e55060e0c18c04849f18bc4b041fb85ba28da0d3c7ab1216225a0cfc9b312ea17aa004c91f0011020e04189b081271b4c43e40838106036c3c383d68107020c06d89a9033e1f2443980930aad067e4c589b3135e05f44c7854a82e7216c42e841e82131df452b40d58aca0d82041c9b101b60f5c3c389af02fa12243ee89a901b60fec0fd88730106024e520869f0d420502041c9af03ce26bc24f83fb16220acc0be84890fba024c3698bff0a7226a40fd80db119e00ec127804b0676250463f877b03ba04843ad80e3033e) (ReplayFast.packedGroup 6 0x332c5ba808b0241035e4d98dff1349022e6d2850d011609d2050c9b3131626bc4d580d7136626c43bd86e707960a4c24e82af0ea219fc34586890d1a12245dd86770b7a290c53d8a2b0142026c60a804d1412219a106cc1515c9035e4d9898b134e08344d485930efe26cc37380d7001228b43a885250d421e4206bc9a5134e107c471868b0b7a035a106cb4d0ede26944d989a70ce22f5c27d87c1059a33d42ea8c5f18d6153c5b18b1f0a6a26c424482af1bae26ac4c5839f1a6a35146dc89af0dce377c6388679098628b429280390c0e19dc6d281db0c5e25746b386010b7a1764090869501ae0c4c106890512e62b7421089a1119a220a303cc21134a269c58f8b63169a144a300c3610c12030a158c7450c0d035e4d3877d01ae235c26d8601056118263088cfc8c0f1b6422e45f99366262c1e845db95722cf2166cb4d09f6269458682cc8bb335141cf8aa08ba306ec2e845c791d226c22bbc66d0bb10ee64d98577113106be4868263035e2c9c47f431397f20ee42ad86331b4a0c4a2ddc9af0b63127446e43139b5618f431d85971b720c4a22ec0a30a5211722bbca8b112115a64f981af121912462488d648abb0a4c02c43b997f2156c5268673131e18220d1cb65134e1fec1dc40d58ede13ec3e082ed19ea31ac0618b7501aa068a2acc2ed187913962e3871f0e2512460118d8888db1dec6e640838ab22cf4526897f0a9610ec295862b1b9e020c232c6331b4906163818184853b0a7421e8221103a2ef221ecbd1020d0f961cf8a4a84db128c23641b582a22f5a0bdcbd705da30842894039836a00e44d6843f13661d2c019826d03aa05ec24889a51382074c3748699131e223a02bc9ad029613e45d780571ae506d601c8465087e26944d989ad0922052c27c81b513620fc41f2817d168a175c139843d1356263c3438bca88cb269421f89b308ca1db40ea81d3135a06d401c89b10d320fc44c78e070d0a1a0c46187771355119621f81b5135a26944d88465087e26cc4d689b107e21ddc4d544658bae263c5ef888d0d0a1a0c08044639a72157221fc9ad135e10fc1f489b0887f06d44d28777069626aa213c9b3084a22744c78bcc87d7207446042dd82220eea0dac039135a26a44d781b513660fac3d941b5935a00e44c589af036a26945b482bd09310b6e1a08bd10cda04520dac9af05ba26aa0c7c9ad08fe1f1203dc07b135103ee37381b4812b35244f98d8e80af11944d6814910d20f6a01cc9a5084e118c01c84e5136100e623189b3135e109c00482db134a26c44d683eb131e13e4157847f093a14ec29c8095062a1dec5e5875102963244374843f01f60aac1868039032e250c02b818f0b7513964d98a3b0eee26ac3438650827f263c6d38dd7027e359c65644c398e213944d8408b81162f4a231c9b1001226bc4d683e9093a109c4c78c7113050b6e4d889a5098615dc21385691366002416d84270ad226cc2d8877713550b6e64889ad0b6210640b88481029613e44c7860705b6118c24186e91232209a261c9b10aee00244d383cb084e15a44d989a50bf20b6e64889ad0b6210640b88481029613e44c7877b062a181c23186e90986133c16d8a5b0bb6367c03a89dc88c7263c18a89ad175e176c43483470d1a118c2338c510dc61a445af8cd3061a33b2303c77b1796290c34586890d222d7a2fcc4270ad226cc2d88777135515de2bb89b08b6328ec4d84577935e109c4c789ad0012269424e8a1b057a1f343e788dd1b9506163bd8a1b14321a440c240fb935a052c07d45698ef6109c4c789a50dce1d44344868b13621a344d68009117a16f442889af09cb127464c44d5912a26ca249c6e903a22e9a21ec9ad029615da213c9b10c9a26c44d68009135e0fa4373877b1402262c3a844258c0e26ca1e7cb4d15ee269216ec9ad0a1a27a208bc39f022e26aa161cc211572356408b8b22828f30840868c2917d22f5c57e843c822f1cb459d86e0815b15a41a84009935226c424480ad135e18744d983fb134a002435f88b7119e20544a6835b0e7606044f240d58046096c6c440ad8d5218744d9800919f626a46108b4d021a30a43b7841315662fa44d289b1022e19fc346868914ce1a2c5eb848915fa051c4d783fb0a3e0d6c6b388c308d2180c15e8163056a040425089c506522d244f28289007e317c1618d33136e0eb46d28ce7074a31ac212843d11ca11243378ccb0e5603542498db90159051e4c788c2822f26c46a286a90c3a26cc00489a918422d340868c290ede104c5598be9134a045c4c78c5f176622346b383a518d62a0440e872b135e147c3bd8751198a25dc3748bd70ec61dc443d879f15fa34cc6d2862f1b962f8416e85910f6236e44498ce70c2e23541e786bd018616c448d8aa112f62fe46728dcf0a8610ec2958dd70c55045e0a3861d136626bc28f89b107f626943018333066a26a45d9877b09aa139427a85d71b4a24bc0048db91bae26244c283291a6623f445b8d671a8a30845a6810d18521dbc2098ab317d2317c1d28c6b083628f41d6872b064a11a433784270c5e269c5b28495093612bc6e381170bf21e9c5a185130891051e30e89b1136626bc1fd851f0c060ccc19a8575083502b66a285fd1236375c678831b015a34e45fc8d4919ca18ec0a3854b0d721dcc55d8dce89ab074c26a85750835)) (q (ReplayFast.packedGroup 6 0x35146658b750806246c4bd842d087614ac21f8ce517f22a842f58ab91ab235240e484431b1d046659e81191aaa355c55c8901110a34f418044d597f2339421f44ab879a1c620bdc91b17f205ea231c47d0f95112e23187ca82f73394305817a88870fdc55e441f965231621fbc7e10bd21c3c3ea43e7804627cc69643cf86de2af21d5ccfb13520eac1f384ab1579022e67d89a91b2a022a1c7cc351519035e06b89a6871326a46c7829d1a26096c39c434b888623d2156c3f706660ab2190c38f191a107a14eccfb0b29076e1578ae4831310fc22587ee82f710fc22587da816f248c2b6408b909a12ac1c44039863612ac1904033873e0e3a004c033134e022c4d78009007226c44f3802d07f6259c07d82b5190900e64d5808b135e00e42d08009134a0d2c4d440398012022c01689b0801326bc04589b107f600e4004851f0c060ccc19a818880eb2f4403a4039801200cc4d3808b135e263c01c89b107f612741578489045e1ba44a740398116263c004830f169a1dbc4d28033134e2c7c5b180a10f8236e44d789ab1a6626c41fd849d055e317c6ef8d67183e1df461080391a8a2acc1d2851f0c1e328c63587b317d2081c1e7817b09122b940ed822f016e060437486e30dca15b426a8d69053a1a3c6d28cfd19ce0f341b08abd15b61d242018d8f1632246c6a4897b0bfe10b45fc843b19ca10fc295436f98420632004c00906de26bc04589b109fa061e19484e68013269401989a706de26c44c78ddf001226bc24f808b07f6279c4b382b5030e2b92261c33304c90dbe4d2808b0066269c4d489b113561e143df84c3116e26bc1fd836f00121b4c5cd8979190a207419244c3916e235c4c788930f621f4421e436f935226c426189af093e022c1fd836f08d2061c4f244c38066269c46b89af01160fec44982bd13c1124663685db156d03ee4c580fa88fb1dbc400810c88c703e457988f088bb37442bc44599ba2150a227cdd11a7d112e6e78542887f373c69f442d9bae152a210cdd70b2d107e41985fc880718bc2fe43e792d625721d5c83312b90e3e419896085db0bb467a438990f22102190c8791a750c6e68c8d3a860313c432d418d831a144a170c18d0ba1043e08789a684032b3c28e418d8142212209acc6b074a1caa019c08b026a063401989af0dce262c4d883fb0a5a1dec3a8418d806626940c68dff0011063604589b1026a26bc0be87fe826b00cc045802d136100ce17089a9011626bc2d089b1135e0b844d4849d055e00cc045840307f626944c7853b0a72020c3bd84fd15ca2eec5e58751147a1ba437186e5115a021409a8a190402063426942e185c2022c4d783010b42002401989b107f626945cd868d190a11a415a82b307f62754216844a86030b840458033136226bc1fd89a501060ebc0048403055e127445682fb947a2b92170c9af1362127c045803307f62c4415a82b312cd081e4c783148377233c671889e831328f422741859842044459387f0826b08941908145040d02ae0c484b48107263c2364033806626bc4d4808b0b422d343b78033135e0bec08687c117d226a414983cb0116147c1878cfd1a6626ac6dc89a5131e26c46eb83fb173a2ec424e82af0a7614e40168c75009a1e2423e8c5f1ace044404d846d062a308401c84cb17ae30a455983a507122bbc5dd8afd18d6254460f81850e0602ac22c8bcb0c2e0d84408862f16ca26844178aaf0f7634e46d288130a8e020a058c9af059e1a3a019c033135e022c4d883fb1356269409a89a50066022c4d7851f01621dec4d883fb13560d2c45b860310460ccc19a81bb0eda197463f8be10012229c31b851a837726bc04589b107f626ac4d285a104ea28f4004857508d225a456f89b7008104d64d6803908fe1d9c6fe8a3f06960ad409a40db99c62882058c9a5136200cc4d7808b0ffe061c51c83fb1356147c2b6834b0c0500ce4d889ab011626944c7888d103a208405889ab011626c44d2898f111a207441088c1135e1afc41188b71ace00b429c853b07f61ecc4f082bd0bc209741708b651196235452080db04a600e40be89af093e1224045851f18be0fec4d28bc917961d8c3b887350ff227c4019830081631dec520846d17ba00243e985910c6e09743f586a6815b02b44d540758aee0d02019cd451a662d343b78bd709f61f046108ab318d60e94395862f12ba33ec0dd89af0116147c6dc811101362c9c0488075016214d40bd838f05222afc22483ab188e2a844eb88e517f2052c019855b1b4a36844bd8ce508ba373c61a85431b2e10ec470852b0636118a041c90f1496020a189c9ab12d220745d542cd935e0fec4d488ad01da1274491853e83072fec5fe81c50f31022e045818307ae00e213ac9b1091228f41ad4183934a37fc4d941218922151206bc58d0da1022e04589b08143060c086408b936626940458dff087d022e4d980a1011626bc4d2834b13521274157898f07ce31c457240a1936626940508dff087d028604589b3134a25641a589a9055e26cc373881f1316314432c408b9366262c0508cfb135234d44d58db9135e26cc5a6876f134a035c61080390012104c62f86e70ef626c46eb87510cfe1a2c3448bd704a6122427d8ab3074a31ac395862f1ace282c2de823d0ec61dc41dc84db0e6a25cc4b688bd116216743fc874119ce) (ReplayFast.packedGroup 6 0x26ac2cf840117761d42092c9a7193a15142de8a0280e326c401989af093a0abc3bd86d30b420fec4c78bbb0ea101062ad8a4d0aa20102019c033135a01c44d88c7f00762894092868d0c95049601989ad00e226c463f803b144a0494233864a824b01c44d889af006626b41f482b5024a262c22841258ef612f2083c97b19ca01062168532806701c44d882bd135e26a402089a7006613144c7898b09ce07b4314403399f6339c62f813100d22fa40208b63089628346358ccb02ae1b1c4d38071136226a421585cf1a8a164c46b85310b8a029463f8bd71ba603e43bd87bf0076359c51282bd1b7226bc3698723186a26ac69a83b7073e382c019898f08ce11b45b78c9d020e09143ab8791169e190c54d85f901c61da448f851318da34f415c838d024a32dc0c4884b157a0e22019c9ab19f6339c62f813100d22fa40208b63089628346358ccb02ae1b1c03889b113521dec3df8d67056a0acc4d786d3006629044b385f8806726ac1db8d35134e01a44d4842b0b26235c29885c517d231fc5eb8b631ba603e401d8db9135e33ec3918ce718be2e6c0ee80fb169e190c3028507196a31b46d28abd006501060988071136231fc51282b5135e059c4c7898b13660fec0fe83b7058226ac020847102fe27920fec9b1135e059c4c5898f18fe07f43468d7b09cd07f64d78167131e26c44c5803b1736077441c81fd09cd059e038877b0da62dbc0b383b7135612f417c851884a3233c40a88a682cf01c44d88c7f144a0acc0b3868d04a21e944a04251936211b463f868d0076289415a82b30589059e3bd84bc80e326bc2b889a90b2626c43bd88d7007612240b383b70a1e134c18289ad17461efc2988251131e262c1ad826b0c521a340bf818100e109461db89b1091200ec46b85930ef61b4c65d8107048a31442fc87d10c86326c3ce8aca82cf26c4034813118fe12244d485930ef61b4c4d586d702ce26b41f48595131e262c4c28989068a2cbc51f89b300821aac3ca875b04f2338c3af87f304a20b8c2da8a8910ee1bb43cd407180e2159a2cac6d70da628b46b4416793561b5c63f89a90b2626c43bd86d312d216544c7898b130a26241ad89b30d1a0fec3ad83450ebe1284355879519c61fcc12882e3008216d443b81668b2b1b5c3698107103a1f0a2b8c9b1135e12242b8898f06b6262c4d983fb030205fc4f24571935e269c18289ab136231fc01d89a90ef61b4c25e846d16de09146288689172204042a581f910710c164d8848900760c144c7898b06b609ac0c080bd0ae20fec4d9457193621224642873b0acf2e6c0ee8566860b0edc63f803b0ef61b4c23682450eae314418288c48abf06040154533887e14ac21dc533131e10ea2a2c98b0dbe2152098c9b118fe04c44d789b30a420fec30189451af61b4c3bd868d1035099640a8d6b124e1f0c3448570826326bc098898b103e15144d68c7f04ca0acc0f2855f134d09962a28c7f0dbe262c4d68595135e15144d68c7f04ca157a2cac9a70efe091452d86a4812b2af46a2809486b325041ac84b08abf26dc44387d68a8b262c36f8131103e15144af88910ef62654622870d11d5152e45c84da8a8b26bc36f898b0262207c501802d0a8a08f40e789a71bfe00ec2948391117220e40e881fd09d115164d78c7f0dbe262c294854505660ad44e784e90ef61d643468d7a8a8b262c098881f0dbe280c0168c850ef61d6a0bdc9b30146148c0bd8a5c8a2b15d45c441cf83ca073a0bdc34f0b3104c609889b080672dd46c7803307ca05ea098c5150a8a26ac4d78529145e1ef44d3849d055e04c44d9854b07f6263c5dd8d6a82631dfc15783b70dbe262c53b873719721a3411e803b055604c45c44515935614544d98921135d152e4d789b307f6148430145158a8a26bc24e89ab0a2a0abc36f898b1056280c2a5802d12ca12245dd89ad045e0bfc4d38677091200ec6ff898b0dbe05fc0c086f50ace2d022a5c54513160abc36f89af1056280c24e87068a8b26ac2a289af1316157a2a2c54513610c163b580e3060915164d789ab0a8a24844d94545935226ac4d886df1bfe0edc2a2868d14ce1a2c344867f0b7a00ec2448757048a1dac071854b1a8626aa2a5c9a716a20794321886e8a8b26ac6ff8d6b1a86269a182c08910dd09ae5c4826b04e9015602a830489e736541878d8e8777038c43742519352164c27940958a96094404a420d841a26c216eccb705ba0eea283c9b3065232dc2838512877732dc1fb854507751636082858c812b351469989ab154217ac04a87208b1b00dc1868db28af314ac2278db9156d15de2ba886e89870acc26145638d761aba2accbb10f11152e69980c3157a34cc4d58aa10bd61eac35c45479106120c384840582ea10122a2c6491a79150e5b280f917d238742a1448f8136123c65e45438ab22bec46c45138a262a9446c453f934e235c4fd411d823a02ea29aca4b0ac617fa296c81f1b39146e15e889e8a272d8c1e08997134d119614789e2841b0abc24e820c841f083c4e3411997d22f5c08c43ab873e351442685d917f2156c6c78464818b33ec40883aa8047008c12d83e7018913c66c783e711c111966a48b3d09e2263c526897f0842119421d44f1949a25fc210853308cb15cc221c43f089e119455b41899a9217fc5fc855b167a154452681888603))) (q (q (ReplayFast.packedGroup 6 0x3332035c77f026226bc30781590efe12741498c0f0a4601ac194898f133628bc25e8927193a333448c82bd0a8d04c650a8131131e12f409ccc9d1232264a098c9af0c1e057c1fd8a9d0576075c2b741258066028c4598083134e022446988150b4e0abc54e89ae81e3028c04189a7005a262c502881f039d003e3518181001d02de1f8877f005a280439b40a39356268c4d74089806626a404189a70146053c4cd8b39011102ce4938c9d0a2d028e04489ab0a4607441bf408981120fec4d740898106269c4d48033022602240a7899b0251022604489ab0dbe0fba044c08907f626ba044c9ab010600cc044898f0be102264d3877f135a170c4d4853f0b26235c3e487790f8e17dc0598af10dfa0b4c16c857f0be61d74481859a810700cc041868901121b7433e868b0e9e028c45981011141028e04486df07de26aa044c0830cfe1a340df8131016e020c43186890d1600cc4d680a3116604040bd880d011e0f2c4d7860f02be0222051c13110c60f2c05185231356027c1948725024a02dc29180830cfe04c41d38863013e1c9419488bf07360e5c346829f01da21d409c859d006a1dec65d8195048a274407880f7128604f40d041bf84721a920bdc29f0a46027c194817b0e4a22fc0168816832b00d40238c7b049a091c67989430e161daa098c131135e06544c7898b08490656041819513521a24345803317dd06560988523135607441bf419181f21d345b24131806604c404186890d1604044d6867f0d1a26bc1fd8195131e06420cac131006626a404186890d16040445987c91141064601f8c84826326ac4d189ae81fb28f40ed4083806626bc098898b016e0b3421380330ef603f40418131131e26bc45989ad03221ba439481571019064607e81310ef61cf44d6898f006626bc1fd819111fa0cd41998a3d007e106a0c8c98b131e26bc1fd812882c714d46a48bf919ca25fc216843b0a5610fc248844e82631dec25e408380661dec29180830b861da44d6875b0dd20dfa041c9af07f600cc3bd80b701fa04c44d487c9074e0ca404f80a30a46058c4c7898b13122844528819509da0d3c3ad845f07621d9c3af83c50105058e3bd84bc82630ca404f80a30a461dec43183cb0e4a12f4092c98b024903f64d589a3135d02de05b89ad004a04c44d5803311a226a205bc523026226ac01988150f5a1e0443889af07f6058c43180fd093a02da0b1c033026226ac46889a882af1bcc37f875a824b263c0924131934626ba092ca1113a620941468349184d003e0078db481ef14ec25183d281671f2445788588113028c38e40838302028c04183e108e211ec11b40838942125424d823706f60e6c361406b893a0fec28181d70e0d00ce4d8808313661b7c4c580b300660abc2dd877b0ea100ce04189b30dbe02cc4c589b1091200ec019877f14ee296c3254033816626c4244803b01ee00cc2338c7f0c9500ce4d480831366262c044803318161b7c092807300d6223c2a58210824b26a40598c7f0066022404189b30dbe262c01d8c0b1362223c2a5823d14a62a1a07bc9a7135202cc04480830b3e10044d98dff131600ec0198c0b0dbe26c407b888f0a9608f441c806b01aa058c2ba8a3d1a2d02ce04189b301121b7c4c589b1091226b405982af18e21b52059c0331362020c4d98c0b0112262c6ff86df135a223c11e80b31352152c0ab81e5024a0d5409841578112020c4d986df131600cc60589a90a9626c46ff888f047a02cc07b84890076269c41c806b02ae04c42ba84670f49055e04189b31bfe269c0198c0b01ee00ec04486df131626a42a5888f047a20e403589b10b3e100424480d502c615d451e87a482632a1c58e815504fa09fc17a40d59362106c0aa8a86816703541a181e5118a269a044c08910fe26b2044c131010626cc01989ab1bfe262c1db832b064e302c36f89b1098e03dc17f84010076122451e888f047a1dac0718b9102ae122401d83b70656022419e886f160215d4230806301662b420abce2f134e1dfc0f2886f0c8619dc5a889a8826326ac041803306560c9c4d880f7135e12241358a3d0f4a15d2092c9b31316149459040f79366262c5c24083936200cc19a833301060abc07b8a3b05f612744d740f7810616844d740d5867e2e22020c0c3157a2a846c78bf91a920102041c9b1006631fc01d8489066a0ccc51e81fd006606441948d3318fe26c40988083135223f4092898f03f20cd41998a3d1ace14ec29c84d1091200ec3258da500d22fa45a7846318fe00ec5eb8cfb02ae339c62f89a716ca2ba41768c6b0d8e332c06a8d450806246c5eb8cfb1352339c6dc80f7136212240df88e483fb192c4d641f98da62dbc36b87c30879064601981311352263c0928265134e2ee4199835918fe26c40198335066628f40418489007623f416381f911ca064407441dd935e36e42228106826331fc4d8803309120cd41998a3d007626bc13a89b90ae903de5508bf919ca18ec216843b0a5610fc6e3850901ee04c2020cb3d0081059e52f8a8e826336e44d78aa117f233944bf842d087614ac21f844f1b922aec55b8455083d04960198329135502564d884090e7501c62ec8094806700cc4d882af0da626bc24e80711366262c5b7812500e226cc4c589b1006626bc24e82af0ef61b4c09889af006626c415783048263) (ReplayFast.packedGroup 6 0x176537898b16de044c34485bd00ba267c26d405d94de262c5b781130cfe1a3409089ab024a002411c86890b7a26c44d78141010e020409884c1135a386c1f4814b0902144409c805c828304844d58009022608e4537898b16de1a242de888d007620e209cc279133104c611c803b09121e94071857711c90496004823913161dec0178a6f0f7e2c842c441218012044c537898b16de1a242de81210a9a189426d41218012044c33f823914de262c5b786890b7a1a344d88121077a04943bd8009047200ec6a1864316a10496092898b11ae16f44414125807612240f283bb11c904866a189a6822b26b42868e1a82271dec537873681d72f5c16e402f805e0af407589a9126626bc3e987d1136200b41fd80f1990a2f7202dc9bd188e1234472402f81d626a449989390f8e016c004802f01d624cc49b8939135e29bc6f089a7190e26c40788113001226bc4d489a7007608e44468cb1107204540f18c51058d045627481f718a20b1a089c489047226ac27f89e7076e259c1918a3d056a316a078c93314de1dec52b405b9266002426b84d1066a29bc4d8877b111e314452b8751047a2e44642813d0ae900be01780eb135224cc49b893912ea29bc6f089b1135e0fec0048b8b0f8e2c4c0078cb1134e26ac05f83a712ce13fc0468e2b0bda0e6c1cb81150b3900be4998937127225d400489af14de378411c80f1065213fc046802f13620fec1d3887b0d1a06046d0800f11f6269c715839b072e04545c5805a805f0024078808d126629bc49c893709fe08e44d789b107f60e9c007802f07360e5c08a8b8b00b500be0898009126e24cc4d880f11bc226bc4ba832901d626a4537893909fe08e42668a4f134e2d6c7158967005e12245c581a480b71674538805a822b002411c89af028a0c640ff80dd044616ca078c009022608e407589a9135e26ac0a789a7190e03c448b89b1005a0fec08a8a6f1266314208ac2c908d503c64d58009125203c43d68113047224cc49b8a6f0dde00ec4d8848903323142089c93314de1dec52b40f1801203c443f89ac820f13e40ce40f1926614b2075c0eb055e26c2075c0eb135d0156030805481d726c40168a9c816f03ac4fe40b3935e14a40b58311056102b616588c68147095412b80ac812726b46d28abb020d02266d28cfb08922a845fc8abd1b1e352459e873f0c7610b42bc843a801f26c400789a70066020c04486d313561b5c04985a1135d024e4c781391ad5022600789a7010626ac01989a91336053c08989af09ce07b4314403f847200fa007c00f18fe26b41f882390832321c01fc03b14a5003e01f8c7f001e052c044868d058d0226369877b103501ae6b2825b024100fe63f800f09020fc404189ab006622cc3bd89af047213e40a58e15101a055c346803b0331003e00786d3007e263c51d877b135e12741578bbb0ea100fe00785a1135d003e034800f18fe2f5c5f48083006628540518b4f15fa04344d58723186a317c4d489af07f6147c01f8cb70a262ba42a18113029e266c301403f806626a404189ab135e147c1fd80b3010600cc4d489ab11661dec369803f131e206c48c84da807f2ba40418d33006626a44018cfb00d2003c63f8bd70852317c50a80a3169e043425c895100d635145f48463141a31ac2248403135626bc28f83fb1b721f246d289690f5a170c4598c35011201ac04189ab006628544d489af0a3e0fec63f86d31316199440f8b6f0b6e0d040008581052a32cc20d8a3d007d022604989890c06359c47e81131012246c3a18b65119602240b140b3934e044c0a7899b0c05028e5cd83131481024e574806b00d2020c4d58033001e26a44d7851f07f636e43e4880319f625a43d685c3116634cc6a28c7f17ae10a43698723186a2fa462f846d032202cc5a787cb09722d942a18a0d12a214bc22484030c06359c47e891b0e86229c454816311aa022614e8309154a2ad434b86c48107020c3468089135e0fec24e81da811326bc28f83fb065202244c7898b0c05022604489a70066020c4d4877b0f7e290446b87c90bee30cc3ef85f2811311b46a14083935e147c1fd83290106263c4c5860281072e6c6b58d43134d01ae4d8806b010626bc24e83fb0d1a076a041c00f0da61dec035875b0df218dc08a406b801e00cc4d487c90cd61dec041868b0d1201ac5d285ab10e631a42598985131222bc48e869d0125020e4d488cf0f9219ac3bd86d30eb6155c3af87691312020c523891d016e26a4041891d148e233c3e4866b0da602242be85a309ca25bc42d8552811320b44d488cf0f921b4c0448ba50ffa19b405140b798d222bc38d89bf12de139438985a30b9a313404440a382e617ca044c9a90cd61dec369871b137e0b6c4b787b709ca2cfa041c9a9119e1f2433586d3096608d412b84e50cf625bc2ee8a790be616443db85c080d726a446787c90ef61b4c52087b70be61e8c08a869d0d360502007c9b10da6022404189a70efe00cc39e80a3116601ac1f8848101e2003c05b898f097a327452d87570262246433e86ad0b5e1c0416b40b78106269c044806b016e2ce2007c523016e1dfc24083f1065213dc00786311422075c25e8c9d026208bc48c867d198e23ac1a685a881e3269c45988d3102a0abc2d38a9d135d01ae05180890106269c01989ad01e204940354131924e)) (q (ReplayFast.packedGroup 6 0xc4e397838e86232fa45a1836e86130c2421d403380660022184c573005a14aa017c02f136501be03789b2812302444d941fd83fa26ca182c02f1365024e016809282c700b40b141dd805a0772044c02d011101060168040824b04944d94189805a0622180c02d06010bfe016845885fb00b42164187805a061a09fc02d027d0be6016862085ef00b41f742f5805a139a176c02d129d0b960168b38851300b414442e3805a1e7a16ec02d0b310b6e2fd89b285b300b426e42d7919226ca169c48b13650b3601684de859700b42eb42c9915626ca162ca9b13650b0601689ea857700b44a242b9805a15aa15bc02d13c90ac601684e0853f34944d94295805a251a13fc02d181909f601689d4825300b4094426b805a180a132c8351365097e15b89b284b720dc4d94257805a20ea12ac81f136509164ad89b2847700b42c1415b8812056a11bc15116cd08ae08680f9169e2d9405a85be837f28f45874167857a13140b34119890200d40df82df051a28f2016c02d1361045e6a48b3d022e0462111c33b00fe0b920d5c9411461068669b8d6480f701ec00c801d0f11004e0098364805b00b44d68009047203c4373898b0ef61d42078c68d0cfe1a92052c77b0e2a26bc0528746805b002411189af07f61b9c3bd898b132a00bc016848901e212244c5802d18e20d6c15a82b312cd03c64d5881f034206ac1aa8c71027203c2111c67f131607f2108ca5714b604c20d2c3b7047206920e5c1d1061a0c1c0e5420b8ac20bf20fec6e703f31dec3a8400f801e00220f6c3fb135a11fc45d415f98c2057a0f1c4a108d1075e1d68b5d0cde158a08ac115135d073e4d5886b0f5d07360e68a9e820b04145b841ab92b21552070c9a9135e303c30781ab0a3e0a4c070415f935a08a44a4815e83971b6411c83a117b507160008bdc837f065c6618202835726a424e855c834b03fc32a41a191da36120ccc487047506564c5877f132a29d20c8c23902fa1cd43da41838032007c0108bda81cf039c4d94141828200ec63740a1934e2d9457480a082f706ac4d54173811a0edc66d4153935615941ab411d89ea13bc0a9409d807607145fe8bfb03961fdc0c1893b10de021c10c809d164a04720b7c8ef0bc9004e0b7801282cf0abc4d4415f88fe097a0a9c3c30f7104d63748ac4825f263c4c58011002a26cc392801713ca26ba08ac67f06a22b242c58167095d008e011834a81d72fa45eb8dd301f230840a3821d01d503ee4d385cf01f6189c2f140fb934e173c3138da881eb26b405b814907b503665598134810726cc373802f103e262c1dc406f81ea01bc20089b113161b9c0178b6f01f623bc0488355135e002404183f91116036454e40fb828a26b4004850d011a08e4105812f155503d64c5877b0dce03d4346875081eb036403784011362262c373802f135e1274329833916de02441f640d9805e1b9c4c5806f136200b45b78091003e006c08a89ae812323bc41b83b880df002406c808d131600bc373831716de03d43448239028a255c18c80910b7a01bc44c40f58dce262c5b780d9011a00bc18b877b0eb608f45aa8319012201bc34a85bd0cda1bac0a681ff16fe08aa06cc98b0dce00bc00784e316de226c41a88370b7a1c1452084568123037406081fe80df13642648a1e80d301a4004405d82561ad2017c15f131600bc0d289ad12e226ac0ca89af12ea01744d48293001229bc6f08b6f0ef6064404689b1093a05ec4d3817308ee03ec64e85bd09fe073c0df806f07fe1a7c0cc81a11106229430c899f0076190c3c1406f92ea057c4c5802f034a26b44b889ab00ba37844d7819514de26c45b7817b134e32742de84ff024a11dc0b989a9093a0a4c00481bf02a62fa46f08975135e01740ca815f131600bc0d289ad12e226ac5378d671a6a06444d880f502f6269c0928bd71ba60e7c6a28c2118be2bcc20980f9074a2acc63584a51c162dbc64e85bd08ee33f44d480091b72044403783cd090622946738625061e332c5a783cf075501be4ba815f131600bc0d289ad12e226ac1ce8de114de01740ca877b136226bc1ff817b134e11dc0b98009011a26a41498a2b1c520244037807718260e8c256861901b1054e0eb89ab011a262c1e68483114a18b41ef862502a601cc4c841d78ac20c0a0e7c319028a10c406e81fe837f3784537897500ba06544c581a5135a057c0178971135626c40bd89a701f626bc4d4849d177505ee4d789a9093a0a4c1e5848f02f61d844ed8059182a0b3c5148438834b262c0ca805d14de26c43bd89af135216c43a841a18a6212ac31c419d99ce0c3c0f0895083330f3417b8b0315ce01641d18c9e81eb26a41498b6516c60f2c4dd80f51455065602e89a9055e26c20c8c15f005e29bc1e882ff0cca2dbc41b834082f70f2c3ba4173847a11da0afc15f136101e603c8dd882bf01744d482af080226bc24e893114de05666288ae480df25d44d78de1145601bc5704157935e127c1ff8b72829f2d8c4d38c2107ee32dc5a1872d1bd9043e4d3810f0b9235a20a0c17d026104e63d28574824b262c084400b801617543918c210825048633f868d058d044e244803b032d0176537898b16de044c33f868d024226ac09286890b7a26c4004805d003204e444684db0bda22cc0408130827329bc4c58b6f02261a242de899f09b5) (ReplayFast.packedGroup 6 0x21fc0044057801e002464389b109f208e40a5848100ae0024643877f007e26c445985f713520abc4d88009001e052c64388b30bee08e44d483cb0232218c3bf83f109f2017c4d881d30ada038202fccd7006628f452d833301da0b742e58de1182218dc37286e30e2218d461b4057935602341fc8123065207fc3eb868d073209bc16f80e501520d1a01fc9b10902003c0a5800904720fc427c803f0d4a044c1b28d4b147a060452d85750ada0a0c374880500c602da019c00902960b1a006c00f135a0024006810713620fc403e400d9362017c4d4806d131e19fc00689ab0066339c45980608067359c4d68c5f001e308402b8be909d619fc036898f04562acc635800d1a66017c06a8b650012269c5748033040e2d3c1888449135626a43bd87510dca1b8c2588d4508e60fc427c8e0501ea1b845508bf91b4e0364062891b1c3a30d467d82011a9204fa030c57b068500ce06a89a700be26a4036898f135a0fc400689ab09f2002417c806116fa152c01940d580be26a433f806d131e00344d588fb17c2131202fc9ad004a26b402b80d5134e017c5a78be90012003c036898f001a26ac00a8ce70cfe08ac62f8c2109d623ec3718df11ad20c6467e830f156631ac4408d331b4e359c61a8a8d029e0d8410b891b157a363c14a8bf903b900563bf8681002903564d682ad055e11fc007800907e20b8427c8c87067e0f2c2d28da10a920cb407a856104e60d1c0238661135d01b64d682cb03aa078c199822c80af002403689a7001e0b840258056819f0d64114406d801a26ac4d681511352235c036898f11261f44162406d85960da40ea81d30ae901864d682e5131e074408289ae80bf1db44d881350a7a0b2a00ac98f0cae310a006c9ad13620fc4004808d09f211fc1db805f04ee003415781b719b500364d689b107e22d140a1827708fe107427c805f00120edc195808d05c226a4006801500220ad4018813305e2266c0ba836e802b26c419589ad07e22d140a1827708fe107427c805f00120edc04682e10aca01b40bb8061002a07540eb809280c300241db808d135a26c41f88b4502860cac006898f04ee13e402f847f05c215d40b9803719ba018406a80ce801b26b44d883f1168a050c13b8009076e023413e89ad136200340c081c084fb1594160827d00da0dd43d0432b935a0ca42d6800885c308e400442958a6a0f944d540938126263c4d883f1052903564d480d507d62232100cc2104020b8455e84f106550e3621c82cf06071014181436786d6278a0b6c16502da289a1a6c14b02410d26643800880af26b41f881290e96015a1a1c4db103a2f72191c0150566004441f89ae81a317bc01889ab011a0edc0ea81d30aea054c11c80d1075e09d44d7419789fa213a02ec239028a01740cb42d5810e379a15dc1ff141e0822060c0c1018e065a05bc0b7158509364388bcf0ac108d627e8956846709ec112823313ee05146d742178806323412741f9933e22dc41c41ed98c2254c5f141cd828a0b5205ac4fb016a2d3a0b1c9ad13920022094c009077e26b2082c9a9135a0b8c5e64033806626b427c83f1047e074415d829509960ccc29d89af03da04144a081cd06ce119c10b40d58dca1dec52b40939352269c26287d10589022e0948333190e1f8a039c9a9111a348c2628065057a00ec06a8073139900e667d8abd1b4a26a4045809306422fe448d8ce512fe0bf421f844f04c62adc4f98d650072093461d40938a6a093447a408999f62af46d289ad007a07e42248cfb00e22fe46d28d450806246c4d6803d0126058c6e38dc9046a0d7422a86b90f2e0222184c7c305890bde33f86e30ef60c8a162c4c50fa60422126c2f71a6507a64d48489119e20541a1403d9a8a33ec224807108060d32019c00f006626ac182834880670c240078861007a26a401987c9058a350c4d3403d849a0c2401989a90f92003c23a8861001207a40ef81eb0d1616442928a831682269c01e808d107109361db8008848b11d44308245060a024412643899a6a26ac1cf824e83f315a46c7412394d21ba40fc401393560fe42b280130675016e091811b00b50dfe62f8cb686f70744320420b93520abc105436f8356269a021c03b09121bec021834686cb08e409e8856825b0edc046823900760fe40a2812d03550d6e3be8be10eb50a263be8d30845b26bc28f83fb04d5078e4d889ad05960a240e984a882ff26bc11689b107f600242448239007609d451e857503c605fa116c22d13610d5e00783551362235c11c82a1020223e42938ba90fea22e42a580e9017e2534042c72501090a8601d82391356054c04683b707f20a82084cbd102110216097841a80fb00fc20c401383aa01f405e808509fa004c0bc434d923625ec1a6434f847205f401d84890ba50d3626a82fc82a7004400b81528693003c4308a608613003c6ff89b285ff0c2417f845c85fb0c2417e8420868711c44c7851b08dd088e15e88a083af2504111417f82fe075a016c3fb005a29620a7c47d029d01d633f807482df0c140b789b28273289409c42fb85f626c207ac0f50011028e11a80a2820b04144d24195832a26ca19fc55f0011076e0ed89b085c30b84188433d8fba11d2126c3050bc9066629c819881ef093407b432b89e60a72193c2b3189d0c8e3368bc70d2612ba18cc3a50949)))) (q (q (q (ReplayFast.packedGroup 6 0xfec0158025181e002400a8239052618dc28f877b0dc61a443c988a111fa040439481d915622d1c3458177006a0124233845b00a2066c01480330405010601f89ab116626c44d783fb00560094607849d0526147c3bd800f16de1d4434480170202120c111804109b60c0c2658b46809300244d7851f13620fec01580250526303c5a38035156205dc0ec803f1356127431b877b120e01540248032808f00fc4d588b3136226bc1fd802b004a303c24e82930a3e1dec37481d503a60ce43a88c5105a22464267848309b6241a01fc9b1135e0fec01582ed06721ba424e877b17761d4200bc2af1539005600689b1005618dc33f89af001e00b44d58151007e0f2c4d386c9079a12743bd8033055e0fec01282a3163236e46108be909d62d8c00b8ab319fa34cc004830f002236946b3804715a6014c10581110029011e00689b1005618dc33f89af001e00b44d58151007e0f2c4d386c9079a12743bd8033055e0fec01282a3163236e46108be909d62d8c00b8ab319fa34cc004830f002236946b38dd5002b1684103801518be2d3c673819d18d62d0c180403f8ef600ac4d886370cfe26bc007802d13560544019800917963814157849d0526147c1fd8011001a1ac435b86b3181e03841c684cb06ba021c03c82ef07260d4433481a6806700cc01f86a6808322cc4d882af09b6120c02c402b936226bc0158041135600b2020c9a9005619fc02b8047001226a4015800f18420c545a7876f082619fc6dc8c5f136226bc0088d67134e2d940508ae9190e350c55980d91a6631ac02083110112339c459857b0685011e6b482210589010624481e702fa15d4223402b935226bc4d88009047200ac346868b0d1201044618101008e00043e189a709b60194643805e80831a340048239135613f40468329030e0e9c29d8363091200ec1ce819b01c62e0c0bd402b936226bc1fd877b00c2015c004823913521dec4d887510dc635a44d38c87005607ac000881d0686230c51e806500bd00ae00780091352015c3bd87510dc635a44d38c8715d22f8412e83cd16ca26c44d783fb0a3e1ba41588d3318be30845eb8429082600ac5598c6b01b22f246dc8cfb002236946a28d6717ba0d4c1ee8623169e28dc0c68449042e246c1b2857509120cec2b68b33050a191404d8c35039201443c6804117d220f45fc829d19ca045c31d8ab7089e0bfa030c9ab05da1ba43a8405f916604c41b28a1c80af077c0f98bdc80a3270c0c8404d82fa00244d5808d007606cc1298646808f2f4411c877b136204041a083550f7e314409c8a548083317c67d89a91a8a003c224807115420a54673829d0f920b0c26281fb146e2f440f88ddc807f1f943f5825c80671f9c3f6825c80570f0427d8b65169e1dfc05a88b70f620afc461401781f206d41e040118022269c3bf802b1c0a005c0498009001e00444d3877f0056381433f824119ae26c424082cb0a7214ec00680331362004400b802b134e1dfc7028015059500ce157803b044a0bac2078c0e805726c400889a70efe00240078107007e005c45985f713520ab40078009020e0d943eb401790fe0022008c9b1001e13e40048c87002226a4015801113520ab400b89b1001e00240a48c8709f200cc00889b11352002464381d313c500ce35a812b037d00ae4d5808d07e60d9a012c9af0a3e0a6200bc01113520f2c0048c871362005c0128017002226a44d886370ef619fc0a8802a804b08e4012402b9352011c00c8009041616342508562804b26a4004814b0231005e012801113520f2c015800f0012321c27c89b1001a005c37481d3047200cc081809b008225546d087a90ada37841468415082e0292019c9b1002226a400b833903a60f2c0048c87068e015c0268d8c802f00444d489b10c6e0f2c0048c8707e213e400b800f05aa002200bc347050e017c00b814300c2014c0288063147a00ca031c77b135226c42ef84a1081901860b68a2702ea1204211405f93520f2c0048c871116015c0268d8c80af1ea4134833a808302fc14d4025802226c400489a901da321c00781d10472218c1078cd68023002464389b100220d943eb84c3135d008e139844108450046004801110fe22cc4d8834d00c100460048c870ef600fc0118009190e1dec0128009136202fc64380230aea26bc0088a3d037e183457186bb00a6297a012c9b10676130c4d7402399ce00240f089b118be003c610802b16ca2bcc2098365062a2d3c0508ab318d61b1c27c81d302861ad400b887f190e2ba41f886331a8a359c4d78db905da147c0ae82e31a662fa423983111c3a030c10b80231b7218cc00784f9001235146b38843043200943cb86e100ad008e61a805f0082008c0c4405f935e35543708c8b06da03741f140419ace010467d849d01f9015e67d804080571dfc02b8a571c0a017c015801700da26c41658009190e26a44d881510efe0fc431b8a3d03b61284495402b89f21dfc02b8e0500fa003c27c877f00ae381400480630d6a017c4d882cb0a7214ec52b8c870ada15d4036802a80fb0ae44d7406d97c21312015c00913520134112865f0055018e02f89b1001e1dfc02b8e050596002433f82410bce321c00681490286104420a806311fa132c199856d128200542ba8031100a184c2b080651351018e3bf80571c0a13e415c89ae80bf) (ReplayFast.packedGroup 6 0x240088b1f0b9e1dfc46989b100be317c4d8800f0f0e051c18885e7007e2d8a02fc9a90b2610ac46d89af075e321c30c861b07f6147c038828907ea019a02cc1ed0d9a26ac40a805f0022234c40a8c3518be26c40078c21055e01643c38a8d17d2051c65b88811676053c2b0899d007e229202fc9a90b2626bc08587f500be034a032c12d0469018e4d882af07f612742d08bbb12ee18942d3405f8102267c2a5894d0081015600885cf0efe234c4d8800f0b2610ac46d89af075e042c30c861b07f60a8440a8066805b00b402f8008805b01540048011102a26ac47e808d00c202e401689ae80ab26a402a80630011017e008805f14e6037c4d889af07f60b9c3c28c5f001e02f405f806d002229cc0078065102a0a82032c9b100220ebc5a7898f14e6234c013800f04861f0c03287d3021208e40a0814680db01c4039807900da2d3c03b814702fe000409782c480f326c44d789ab0bde10da03bc9b1135e0fec51c82b680e726c400888fd102a26ac2f784fd04fd017e00888d3136207444d785cf14e6148406f83f5001202f4039898f04861f0c3e98be100be32741ab4073801200444d881d1135e14841fa83fb05b208ec4d58073136226dc2ba407393620fec2d0804100e501c633f868d02723212033c94d00ce229a036c6190c3630941928067990a0d6a030c9b100c20042031c06703aa02f44d880270022234c007878713de018c5a7861b0b4e16844d7406396c603e45f48489007608e462f8c21062203ac5bc81111102032437d8313029d01864d5894b09fa0df416e40559352015407789b113520abc4dd89ae80b31e1c086405593620abc00888d3135e0fec24e8bbb01ae01040e282fa805726c401382af001e13f40d24027935e003c01389ab09fa26c41fd802b00aa263c1668009065e0cc4046836b0fc5015601389ab002201544d883fb00222b5450d89a9057a1f3c3e6849d17762f7202acd4300b100ae01389ab13620fec00886e903aa074c2ba802b1a8601040ac8ad50b0900ae008805914e600ac4d44041931e04bc13a4027802226c424488d113520abc4d783fb093a0d145dd88b3102a1ccc3e68040800f26c44d3803f1362001c4d38c87134e00444d78054800f269c0038011102a003c11c81d1001a0c1c18681cb17ca1444013806d0c2a199c12640559362001c1578815093a26dc2328b96806b2fa462f800f18420c441fb8b4f1ba60c545eb40279362269c003801100aa002401a86d9004e16844d74055802226c44d3800700e201540318307136212241578009100a059410a821b060e00744d8800701ee12241578011102a2c7449d849705522e5c35f80610689018e0048307000e12241578815001e08e40368805057609e40b2817100c501c64d889a7000e01540088815001a073c00780f709120abc0e889a5047e00ec11c806d10720ed40388307100a09e40b2817101e60a9c0318121041208dc6328377092e0aa425a82510fce1b043f286ab094e261426d40719362269c00381d1006a218c15786d9004e0254030825680c71bbc2008434800f03dc157800f117222cc45b899d03320aac4d283070616072c112803b047213bc0fa81f904f6021c1238007068d015600480111362269c07b8489055e08fc02a8a3b006a009c11286d900c6004440a800d0c2a1f6442988a680c720140b28171086901564d889a710c60154643872480ab26c4157873b1362269c43181d104ad009e00781d1102a269c0368667055e12240318035147608e401d823f01ee00344fb82bb097604f444389e3004e09e413380f3068e21c455340278502009c02a8346804f269c1578805004e1e84123809880db0abc2448063047200ec11f80f7001a023c0438b17140e09e423c8805004e2d2c2b0821f0639018e00781d1001a13bc10d81cb13ee023c58b8a071a5d00d607b8489055e205400781d1001a018c277821b13ee023c58b8a070069018e2c681c703860c3400e801b003208fc40a800d1286010c49d83c70c2a21c41b8406190c6003c11c803b01ee122415781d10e4a020444384bf039638c42c3820505d2201410d8215127605c424b80ab080d017e5208bdc80b3269c4698c5d01ae20a4416843c80ab2a9c4388614809329344bf844305f900b627e89b1005a263c0c3404793620abc2d38a9c80832c545ee403f990e005a01ac2791afd004600889ae80533084546837f07ee312462587fb156a1cc200bc2af131e218c04240118022263c004851f002e269c643802913620fec1358333002900ae4c785c6805300444c7851f13620fec0048017134e321c135867f06661dec0bf40178a3e00444c789b107f609ac199833500120054008898f0efe19fc0bf401593620d943f14011807e34cc4d589b1135e0fec01580251b72003c610801517ae10a4209849d052618dc3bd80111b4a00240068d670052339c11f830f055e2eec62f875117921ba43718017001200ec24482af001e08e445c8625133a2c7437d830b010e2ea408d8bd9015e01dc08e838a802f005c47e81010e520e54024853b079a0f2c1e187930c4e269c5b1810f069e09842e280b519fa0c645f485311566374c14b8c6b16320c0200bc02b136226bc15783fb004a303c007849d0526147c45284db079a02c418184cb002d00a60208047007e26ac45989b1135e)) (q (ReplayFast.packedGroup 6 0x2054013803b09120abc54e86fb01d1001e67d8abd1b1e0a545fc855b009230ec6b28c871a6e2f5c3bd867f005631246258aad0462089c58c897b05fa10fc6728da5098605fc0df898f0a76071c02b893b019d001600a8001001e009c6a189ab1a6600a46738c2117d213ac5b280f9156631ac06181e10d8e0044432824f102a00ec4d8848915d2001c3968aad164e2cec10e83e71a5a34f461a89af0ef6001467d82af153a1bec074400593620fec6dc80050052009c673800f18422fa42758b6501f22acc63580c3006a2d3c6b38201052a2fe42ad851f0516012408a8c3b17ae0682003c0150002003c0138d43135634cc0148ce718422fa42758b6501f22acc63580c303c21b1c0088865049e205401d82391362233c5a78ae91ace005c5eb8365005a003c01389b1002e0d945eb80150002350c4d5802919ce30845f484eb16ca03e45598c6b03c21b1c0088815007608e424488cf0a0208fc6b38007135e0fec2908039001e08e427c814b00460dea01ccdb9190e022c2ba898f0a76007c01c8d37039202745b684ef0436113429b402d986a1474470834b052a2fe42ad8db9009230ec0358cfb10c600fc6b3829517f2156c00f826312f60bf4643843f19ca16946d2401f810e07e44524017805626bc000800f004e350c699802919ce30845f484eb16ca03e45598c6b018607843638011135621941278d6706960a545fc855b136219fc4408015006a005c61a877b08e6365c6dc8c87003e33ec01f805705ee12c200fc51f13620fec014802719ce0d2c11f8011001a359c0248c3b1aca06bc594897b003e0bf421f8ce51b4a13e426181bf0e4e05fc06381bd025614ec1f1831f06f214da00bc001002a005a015c00f110200046108be9002a00d44708d97186a005e4d88011135e26dc6a189ab102a0fec33f808b131e015c17b81ba802b00ac5eb8881004e2fa40008ce70052003c61084eb16ca03e45598c6b0a0226a41878cfd157a21340f086c7002a350c6b38d331b1e0a545fc855b002e204c4d589b109120abc01a8b4f047e001c61a8d97030a238459d8231005a34b42c6818b008614ec136402d976226ba015c02717d200046738029001e30842758b6501f22acc635850113520c3c67e8abd109a078436380151a86359c6998d8f052a2fe42ad8017102626ac5a78ae91a6e068c55a8007186a362c3f840179a6600a40138ce719fa2af44d4830f0636359c2058db9009100561908388800326c4000802b1352218c0098c871362000401589a910c61c9400a800f007608e42448011116e26bc24e8017153a083417d83d518a2081c2ac86e900ba030425b83d88027003c4d58153002500ae00a8011005620544468c87136201044d7402b9362009c008800f13560a8427e808d076e27b458e80d102f1005600789b100220af415782b3056a26a451089ab00270edc0094001801e26c400881030542000415e82af144226a2000c00f02060a8445b8011102a26c40008015001e040c15089b100221db43818315158a1b8c06d803f1351005600a812f111a26a44d7828f072212744ed84cb015900564d88365002a003c08182a11362004435f84cb1352218c03f4015935e26c41fd8c87002900064d8803b0472033405f80bd0e4a00b401389b1150e09e401d800f0472033405f848905d200ac08182a1116e004440a823f00020554097888d13521dec3818a41105e1d544d7861f07220e5437b853b0a2208ca016c94108360d944c783148057003c0438021003e009c01d823913620edc1fc81ab05662a12014c011001a003c610802b134e2d940168bd701720f0402389ab102a00a410e8c5f196e015400489b10056269c014815b0646012c1a4833a80ab2fa46e983f70fee2ad455280550472067c5a788b70146114c69e8511030501564d28b4d0c9e0c42014c047135600ac5b2802d17ae0f0400789b1134e009c2448011184230d45468c5f005232dc0048a371ba62c9c01d8be900a205f447281ad00aa1afc37889ae80ab26a415782a8808f00ac5b2802d17ae0f04007804717d2374c02a802b16ca00b45eb804717d2374c4d3800f004e350c27e83c1017226c461080ff18be0fdc3fb8aa50392193c1388311169a0fe404f851480ab30d462f8028808f00b4015800f136205f44d38d43091202e40088009135e08e41db83f90096065c023833d0aca2054191888d1762075a023c02b134e26c400783b70096054c009402d8056269c4d88011005a05f402389b1005a05f42448315067a26ba023cd43135605444d783fb093e07a201aca45134900b60158b6501f21dec2fa8be9136222044d3801100122ba470e8035169e263c51a86e90dca1b8c01689b1086e26ba016c9ab01b600fc4d4402b80120044469877f00b20744016802b005a0154004402b935200ac4d5881500c626ba016c059001200b403089a9002208e436689ab03da26bc2918011102a009c4d884890076234c1fd849d008e0a4c4cf82cf0df501863bf801111a626c42c9823900761b344d588150b9e26bc08589b70fea277c040854b0aea010202fc9ab011a0ca403040598012004446989b1004e003c02c8b4f00aa26a4157863700be2054414882d10be26ac0a980fb0926019202fc055135200443bf88d300c626ba02cc009007608e400885cf0efe00b446989b100b2) (ReplayFast.packedGroup 5 0xd44d4887f001e136c459832712820c244d3403f8a5226ba01ac009135e00144d8806516ce094c0a28347007e14a401a403f8012001403489b100ca0d944d78163055e12240be803f13560edc5b3814504a60d1c0438239007627841fe81ab134e19dc00684ff1c621d14019804f1426220a032c009008e0bca01cc9a70cea20e2002c9af004a26c424f8161003a0024294816b000a10041db803913550096004800f194a018a002c009001a05ac6ba840100720014288802506be05dc0b48430803b008400e89ad04e6063a031c01f001e1e2a030c98d04a500060008244805f0004017405f800201ba02ec00101050166000809080af00040b74055800207f2029c001032901260008304808f0004092404380020ee2020c001060900fe00086d4807300041d4403580020b6a019c00101cd00b600082d680570004169402980020f5a013c00105910096000829e804700043c7401f8002239a00cc00114d9005e0008264802b000412f40138002096a008c0010b71003e0008254801b000423a400780022242002c0010c7d000e43f8008800300040088a731362002411f8003135e0fec0128293093a00044d382af0022234c49289ef00a638a4219820b07920dcc1c28225010e047c05d4003935200044d385930022234c49240018002147c4d74001801a000c00280071362000400880090cfe012c6438725102a0e041c3838304d6263c4d7830900ae0a2c1488cc106b204ec4ec400d800226c4004815706463302003c005000600044d881511351001600189b1135613f41948007000200144d84007934a081c17a89ae800b012c2f7805e8007002400089b10096321c1b28323067500060048001000626a44d888630025000e000805f02a626c400881d312820342000c0010efe26c4001867f000a321c116833302fd001600280010006004440a89a9131e0c22002c0030cfe26c44d783fb002200043bf82af093a00144c7853d0482001c019866f0cc5001e28f8293181e0a641e589bb060603bc0f64005935e26c424e82af07f61c1a001c9b1135e0fec0008003055e127438389b1004e1274157803b001e08e4244836507f6004440a88d3131e169c00f822f133e07e437d86e90102030402e8465096e10ba001c027007608e44d8836500222054000877f11a626a40018005131e169c449801f0a9607e40408be1042100164d8848906ca26bc1fd846b03020ada001c9b1069215d2000cc5f000a27cc3fd8003002a000400780271a8626ac699802919ce30845f484eb16ca03e45598c6b01860784363801110ca093c11c89b1001a359c4d78db9000e26c400d80190022))) (q (q (ReplayFast.packedGroup 4 0x7940508a8d0ede104c559805d002201244d78007057a111400e8db90016359c6d38d2d0a5e153c39588a1014e22cc673837f007900564d8800d002a12644d740058022002411c8009006a26a44d789b1001a009c4d5800513ce1d1402589a711ae00cc0298882800b002401389ab076e023400d89ad007e00d44d489af02c2001400680210092010c0098017004600244d8800d006e094c023803880471b642428212804326bc00689b100c2002400689b1049200ac4fa89a70d1a08f45328489007623940d48a13005a008c010806303ca220c5314023801200ac00689f50492269c4d88a65091201a4346803b11ca06a4509802d02c608f40e68b67049638c44e181f7005e010c011801f13560ecc285805b127d009e00d805d1359006e0048035135226c4006847f13922634018804f001e152c02080370012006c007800d13620114446802702ce184a020c009009e003401a89a9001e152c0188069135e26c41f4800509b622cc020800d001e00d44d489b1111a26bc01989a700920174032815e808301046b880658a22001a027c87f001100c6004800d00d226bc01a89a9000a00c400483b71962003c4d54031809e00c401b80cb10da21fc4d883e9136200344d4800f09b622cc01989a702c2127c059404f801200344e489b1026e) (ReplayFast.packedGroup 3 0x1e4d489b1135e12741578007002200144d6800d009200a402f8043003e0f2c65e807a80032dbc0004007800a26b402e89aa800b002411c80f1001a0152001c009001a26c40248011000626b4021805d0052007c0098025135602341db89af13ce001c00189ad000a003400880490086005c0098a3300ba26ac5ef8d43134d001e5b3836504a60134244803b047205f40a281ef0a220c5c282850b00a2239419b859d0356015c20081b9134e0d4c3d9833b1352025c46b858f11e602ec0d88126800b00440234003935e126400189b100ba04a400480691842001461a800d002a000c00789b1139205444d4888d169e)) (q (ReplayFast.packedGroup 2 0x15c02c80190a2201d412c866d029a1c5c15284af082e1504089400b8002004400289ad001a012402e80431356004c00b8a41001600440068b6e8017016400580188003004400289ad001a0002005c0090092096418b8192800f004400289ad001a001c344868b003201240214007800e269c008800d11f5) (ReplayFast.packedGroup 1 0x340088b6f001200144d68011001a002c02480430026000c00b8a41000208e43bd80071362))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008000000088080000400000000000000048020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008000000088080000400000000000000048020000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008000000088080000400000000000000048020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 87, 90, 154, 175, 183, 187, 219, 230, 234] 0x44008000000088080000400000000000000048020000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j11.mp hpred)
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
