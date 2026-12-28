import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xced96242)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x137e684ce)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1035ff3fc)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x173ee02a0)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xe7dc838e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xce19431843) (leaf 0x15069928c)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11b62f26e)) (leaf 0x1b63346588b)) (.fork (leaf 0x19a2744888d) (leaf 0x1be36c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xdcdb224a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x142e7e4fa)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1348b8)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x2b3)) (leaf 0xde1ac2784b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf7de825a)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x161ebc296)) (leaf 0x1f63cc6d8bb))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13c848)) (leaf 0x1a233464851)) (.fork (leaf 0x10e195) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 23 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 30 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 12 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 41 7 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(start h 1 (by decide))⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 20 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xd5da4346)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13d673282)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x109e0c416)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1816fb2a8)) (leaf 0xde19c17827)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12b826)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x159eac292)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12363f272)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1a224446889) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xe2dbe37a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x148e8a512)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x114e2226a)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x14624c41803) (leaf 0x17a2d44e895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xfe5f525e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1696cb29a)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x13365f27c)) (leaf 0x1e635c698c3)) (.fork (leaf 0x13e2744d88b) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 10 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 40 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 25 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 32 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 14 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 28 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 37 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xd259d338)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13ae6e280)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x106605262)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x17a6ed2a4)) (leaf 0xee15c1b817)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x12a824)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x148860)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11f637270)) (leaf 0x1da3346584d)) (.fork (leaf 0x19e2bc4788b) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xdf5b736c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x145e84506)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x111e1c268)) (leaf 0x1ca334628c3)) (.fork (leaf 0x2022043f87d) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xfb5ef3dc)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1656c3298)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x13d8ca)) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 39 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 24 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 31 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 42 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 27 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 21 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xd9dac248)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x140e7a284)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x10ce12422)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1568fc)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x12c8a8)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x15deb4566)) (leaf 0x1fe3dc798b7))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x126e46274)) (leaf 0x1c2344678cd)) (.fork (leaf 0x16a2744a893) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1288a0)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x14ce9228a)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11762744c)) (leaf 0x1b234464889)) (.fork (leaf 0x1922a444809) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x130830)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x14f8ee)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x13f84e)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 11 7 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 41 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 26 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 33 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 29 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xd0d9a244)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1408d0)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1318b2)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1776e72a2)) (leaf 0xde13c1780f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xe9dcc252)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xd619431823) (leaf 0x152e9e28e)) (leaf 0x1f63cc59873))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1388c0)) (leaf 0x1ba334658c5)) (.fork (leaf 0x15e27c4888f) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x12681c)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x144e82502)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x110e1a268)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x2bb)) (leaf 0xd219c32863)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12e82c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14c868)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x12ce52278)) (leaf 0x1e234466851)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 9 3 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 16 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 46 4 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 42 4 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 27 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(start h 5 (by decide))⟩,(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 35 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xd7da8248)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13ee76282)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x10ae0e41a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x184f022aa)) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf15db256)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14a864)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x125643274)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x340580a012223846010) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xe3dc037e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x149e8c516)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x13683c)) (leaf 0x1a232463889)) (.fork (leaf 0x15224444809) (leaf 0x1be36c4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xff5f73ec)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x16bed029c)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13466127c)) (leaf 0x1b235462895)) (.fork (leaf 0x1762744d893) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 11 3 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 40 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 18 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 33 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 14 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 53 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 37 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xd45a1246)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13be70280)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x108e0a264)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x17def42a6)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xeddd4254)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1576a7290)) (leaf 0x1f23d4798e5))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x12163b272)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x12223c46889) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xe0dba24c)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1448d8)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x113e2026a)) (leaf 0x1ca354668c5)) (.fork (leaf 0x2022043c841) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xfcdf225c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14d8ea)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x130e5a27a)) (leaf 0x1e6354698c3)) (.fork (leaf 0x1422644a889) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 10 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 39 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 25 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 17 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 32 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 13 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 28 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 21 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 36 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xdbdb024a)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x141e7c4f6)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10de14426)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x1578fe)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xf55e3258)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15eeb656a)) (leaf 0x1fa3ec798db))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x128e4a276)) (leaf 0x1a233c64851)) (.fork (leaf 0x1aa2744c895) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xe6dc6250)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x14685c)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x13783e)) (leaf 0x19e334658c3)) (.fork (leaf 0x15a2744688b) (leaf 0x1da394668c5)))) (.fork (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1025fd3f8)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x150870)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x136e664ca)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x17627c4d88b) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 12 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 41 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 19 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 34 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 15 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 23 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 38 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x122814)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xa213425845) (leaf 0x1386694d0)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x103e003fe)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x176ee62a2)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1298a2)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14785e)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11c63126e)) (leaf 0x1b633c6588b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1f63cc6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xdd5b324a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x144681286)) (leaf 0x1da39471865))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x110619268)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x2b7)) (leaf 0xb215c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf8dea25a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1626bd296)) (leaf 0x1f636c5d87b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12be50278)) (leaf 0x1c234466851)) (.fork (leaf 0x16e2644b893) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 38 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 23 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 30 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 42 3 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 27 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(start h 3 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 35 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x124818)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13de744e6)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x10a60d418)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x15587a)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xf05d9256)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15aeae292)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13a8c4)) (leaf 0x1be3446784f)) (.fork (leaf 0x1a228448889) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xe35bf37c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x14968b514)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11562326a)) (leaf 0x10d1c7)) (.fork (leaf 0x18628c41803) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xfedf63ea)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14e86c)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x133e6027c)) (leaf 0x1e636c698c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 40 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 25 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 18 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 14 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 28 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x123816)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13b66f280)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x107607262)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x153876)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0xecdd2254)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1566a5290)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x139842)) (leaf 0x1da374688cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xe05b924c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x146685508)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1358ba)) (leaf 0x1aa334648c5)) (.fork (leaf 0x2022043f861) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xfbdf03de)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x165ec4298)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x12fe5827a)) (leaf 0x1b635469893)) (.fork (leaf 0x13225c4a889) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 39 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 24 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 47 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 13 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 42 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 21 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x12589a)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x14167b4f4)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x10d613424)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x188f0a2ac)) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xf45e1258)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x15e6b5568)) (leaf 0x2023e47b8e9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13b8c6)) (leaf 0x1a233c66891)) (.fork (leaf 0x1aa2d44a893) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xe65c5250)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x14d69328a)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11862926c)) (leaf 0x1d236464889)) (.fork (leaf 0x13623445883) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x101dfc260)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x16fed829e)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13666527e)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x17627c4d893) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 41 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 26 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 19 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 49 6 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 15 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 29 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 23 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 38 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xd1d9c244)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x13a66d280)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x105e04262)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x152874)) (leaf 0xbe15c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xeadce252)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x153ea028e)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11e635270)) (leaf 0x19a32c6284d)) (.fork (leaf 0x15e27c4788b) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xdedb624c)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x145683504)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11161b268)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x1021f43d83d) (leaf 0x2bf)) (leaf 0xde1ac33863)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xfadee25c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x164ec2298)) (leaf 0x2023e470881))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x12de54278)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 39 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 24 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 16 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 31 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 42 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 27 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 62 [61, 64, 30] (by decide)),(start h 7 (by decide))⟩,(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 51 5 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xd8daa248)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x142854)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10c611266)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x185703604)) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xf25dd256)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x15d6b3294)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x125e44274)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x13a2644a893) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xe45c1380)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14be9028a)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x116e2626c)) (leaf 0x1b232462889)) (.fork (leaf 0x15226444809) (leaf 0x1da394568a5)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xffdf83ee)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x16ced229c)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x134e6227c)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1762744d88b) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 26 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 18 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 33 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 14 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 29 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 22 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 53 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 37 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x141852)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x10960b414)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x154878)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xee5d53a8)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x149862)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12263d272)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1a224447889) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xe25bd24e)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x148689510)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x11462126a)) (leaf 0x1ca33462845)) (.fork (leaf 0x14622c41803) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12f82e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x168eca29a)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x13e84c)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 25 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 17 6 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 32 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 14 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 43 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 28 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xdc5b124a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x14267d4f8)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10e615428)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x18c7112ae)) (leaf 0xa213c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x12d82a)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x160eba296)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x129e4c276)) (leaf 0x1c2344668c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xe75c738c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x14f69728c)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11a62d26e)) (leaf 0x19e3346588b)) (.fork (leaf 0x19a2b44688b) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x102dfe3fa)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x172ede2a0)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1376674cc)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 12 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 41 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 26 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 50 4 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 34 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 15 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 30 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(prev h 23 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xcf597242)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x13866927e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x103e00260)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x151872)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x129822)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xce19431823) (leaf 0x150e9a28c)) (leaf 0x1ee3cc718d3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11be3026e)) (leaf 0x1b633c658c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x1ee3cc6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xdcdb2362)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1438d6)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x10fe18268)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x2b5)) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf85e925a)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x161ebc576)) (leaf 0x1f63cc6d87b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13c8c8)) (leaf 0x1c234466891)) (.fork (leaf 0x13e2644b893) (leaf 0xc05792f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 23 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 30 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 12 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 27 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(start h 2 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 20 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 50 6 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xd65a5348)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13de74282)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10a60d264)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x181efc2a8)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12b8a6)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x15a6ad292)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a844)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x16228448889) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xe35bf24e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x14968b288)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x114e22442)) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0x18624c41803) (leaf 0x17e2dc4f897)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xfedf625e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1696cb594)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x13365f4bc)) (leaf 0x1e635c69893)) (.fork (leaf 0x17627c4e89b) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 10 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 40 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 25 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 14 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 28 6 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 37 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xd2d9e33a)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13ae6e4da)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x106e06262)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x17aeee2a4)) (leaf 0x7e0ec0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x12a8a4)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1488e0)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x11fe38270)) (leaf 0x1ba344668c5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xdfdb824c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x146685286)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x111e1c436)) (leaf 0x1ca354628c3)) (.fork (leaf 0x2022043f879) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xfbdf025c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1656c3584)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x12f65727a)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x16e27c4b817) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 39 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 24 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 31 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 42 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 27 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 21 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 51 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x12581a)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14167b284)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x10d613266)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1887092ac)) (leaf 0xba15426845)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xf3de0258)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x15e6b5294)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13b846)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1aa2744a893) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xe5dc4250)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x14ce92522)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x117e2826c)) (leaf 0x1d234464889)) (.fork (leaf 0x11e23445883) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1308b0)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x16f6d729e)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x13f8ce)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1b62744d81b) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 41 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 19 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 15 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 29 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xd159b244)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x139e6c280)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x105603262)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1776e75cc)) (leaf 0xea1541a815)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xea5cd252)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15369f28e)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x11de34270)) (leaf 0x19a32c6288d)) (.fork (leaf 0x19e27c4888f) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x12689c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x145683286)) (leaf 0x1ea394628a5))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x110e1a432)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x2bd)) (leaf 0xda1ac32863)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x12e8ac)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14c8e8)) (leaf 0x2023fc60881))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12d653278)) (leaf 0x1a233448851)) (.fork (leaf 0x16e27c4b893) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 9 4 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 39 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 24 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 16 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 31 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 42 5 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 27 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(start h 6 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 35 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xd85a9248)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xc214427811) (leaf 0x13f677282)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x133836)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1857032aa)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xf1ddc256)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x14a8e4)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x125643484)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xe45c124e)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x14585a)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1368bc)) (leaf 0x1a232462889)) (.fork (leaf 0x19224444809) (leaf 0x1f636c5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xffdf825e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x16c6d129c)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x1346614c0)) (leaf 0x1aa3144a855)) (.fork (leaf 0x1b62744d893) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 11 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 40 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 18 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 33 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 14 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 22 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 53 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 37 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xd4da2246)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13be704de)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x10960b264)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x17e6f52a6)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0xee5d5254)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x157ea8290)) (leaf 0x1fa3d4798e5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x121e3c272)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x14224447889) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x12781e)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x148689288)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x113e2043e)) (leaf 0x1aa33462845)) (.fork (leaf 0x12622c41803) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xfcdf23e2)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1686c929a)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x13165b27a)) (leaf 0x1e635469893)) (.fork (leaf 0x1b22644a889) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 10 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 39 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 25 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(inc h 17 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 32 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 28 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 21 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 36 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xdbdb035e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xae15429813) (leaf 0x14267d284)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x10e615266)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x18bf102ae)) (leaf 0xee19c2b847)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xf5de4258)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14b8e6)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12964b276)) (leaf 0x1a233c48851)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe75c7250)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1468dc)) (leaf 0x1de33c5786f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1378be)) (leaf 0x1b633c668cb)) (.fork (leaf 0x19a2744688b) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x102dfe260)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1508f0)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x13766727e)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 12 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 41 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 26 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 19 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 34 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 23 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x122894)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x140850)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x131832)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x176ee65ca)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xe95cb252)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1478de)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x138840)) (leaf 0x1b633c6584b)) (.fork (leaf 0x19a2744680d) (leaf 0x1ea3cc728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xdd5b3364)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x144e82286)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x110619430)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x2b9)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xf95eb25a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1626bd578)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x12c651278)) (leaf 0x1e234466891)) (.fork (leaf 0x16e27c4c897) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 16 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 42 4 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 27 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(start h 4 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 50 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 35 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x124898)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xc214427849) (leaf 0x13e675282)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x10ae0e264)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1558fa)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xf0dda256)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x15b6af292)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x124e42274)) (leaf 0x19e32c4784f)) (.fork (leaf 0x1a22c448889) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xe3dc024e)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x149e8c288)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x115623444)) (leaf 0x19231c62889)) (.fork (leaf 0x13224444809) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xff5f725e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14e8ec)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x133e604be)) (leaf 0x1e636c69893)) (.fork (leaf 0x13e2744d81b) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 40 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 18 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 33 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 14 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 28 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 37 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x123896)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13b66f4dc)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1328b4)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1538f6)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xed5d3254)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x156ea6290)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1398c2)) (leaf 0x1ba3446688d)) (.fork (leaf 0x19e27c4780f) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xe05b9370)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x144858)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11361f26a)) (leaf 0x1ca334648c5)) (.fork (leaf 0x2022043f841) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xfc5f13e0)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x165ec4586)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13065927a)) (leaf 0x1b635469853)) (.fork (leaf 0x1422644b889) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 39 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 17 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 13 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 28 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xdb5af24a)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xae15429843) (leaf 0x141e7c284)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x10de14266)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x15787e)) (leaf 0xbe15c27847)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xf4de2258)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x15eeb6294)) (leaf 0x2023e47b8b9))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x128649276)) (leaf 0x1a233c66851)) (.fork (leaf 0x16a2744c895) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xe65c5388)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x14d693524)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x118e2a26c)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1f63cc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1025fd260)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1706d929e)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x136e6627e)) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1b627c4d893) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 12 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 41 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 19 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 49 7 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 34 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 15 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 29 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 23 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 38 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xd1d9c336)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13a66d4d8)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x105e04406)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1528f4)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xeb5cf252)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1546a128e)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11ee36270)) (leaf 0x1da3346588d)) (.fork (leaf 0x19e27c4788b) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xdf5b724c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x145e84286)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11161b434)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x63e)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xfb5ef25c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x164ec2582)) (leaf 0x2023c470881))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x13d84a)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xc357f23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 9 5 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 39 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 46 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 31 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 42 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 27 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(finish h)⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 21 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 51 5 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xd95ab248)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe214427811) (leaf 0x1428d4)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10ce12266)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x15687c)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12c828)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x15deb4294)) (leaf 0x1f23dc798b7))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x126645274)) (leaf 0x1a233c668c9)) (.fork (leaf 0x16a2644a893) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x128820)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14c69128a)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11762726c)) (leaf 0x1d232462889)) (.fork (leaf 0x19226444809) (leaf 0x17e2dc578a7)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1005f93f0)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14f86e)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x134e624c2)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1b62744d88b) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 11 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 29 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 22 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 37 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd5da4246)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1418d2)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x109e0c264)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1548f8)) (leaf 0xea1941a825)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xeedd63aa)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1498e2)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x122e3e272)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x16224446889) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xe2dbe24e)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x148e8a288)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x114621440)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x18622c41803) (leaf 0x1be33c4f88f)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12f8ae)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x168eca592)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x132e5e27c)) (leaf 0x1b635c69893)) (.fork (leaf 0x13e2744d893) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 25 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 17 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 32 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 14 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 28 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 37 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xdc5b1360)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x142e7e284)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x134838)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x18ff1862e)) (leaf 0xda1ac2684b)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xf75e725a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1616bb296)) (leaf 0x1fe3ec798db))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12a64d276)) (leaf 0x1e2344668c9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xe7dc8250)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14fe9828c)) (leaf 0x1f63dc798e3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11ae2e26e)) (leaf 0x1b6334658c3)) (.fork (leaf 0x15a2744888d) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1035ff260)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1736df2a0)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x137e6827e)) (leaf 0x1b235c6a859)) (.fork (leaf 0x17627c4d81b) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 12 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 41 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 20 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 34 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 15 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 30 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 23 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6a680cc25187d33fe49f81771281339e36c852519cd3396338867919ca1b9267ec5590d3e193a67dc76d08d630ec2bc85510b3533e62f384e707d60eaa67bc2bd0e760afa67ac6e30bba18c430c4cf38bca30ea678c6df19de1ce41094cef842e1b7a676c0bd08ee1b92675c1bf034933a62a7859a99cf1b6431283f10831339613e82de99c707dc0f98c3899c31b9414f82a717520b2461e4cdf8dba03241828c6299bb1acc27a4cdb8d4a1a3266cc26504c230f266bc1030db9335635c869d0cee1b22669c6930f0a1a3a668c5b50b5e30fa667c27f0635333620e86d8999717ec2fe8c3e9993108436c4cc7848208fc61c4cc58b9a1852661c21d044630f2660cb3f169d31fe63f89a0997f31fc4cf4cbd98fe267265dcc7f133532e663f899898df31bc45d4cb798de22e265acc6f116d32ce63788b4996331bc4594c6998d222b2657cc69115532b663488a8995731a44534ca998d22292636cc6d111d329e636888c994b31b44454ca398da2222650cc6d110d327e635882e993b31ac4164c9b98d620aa64ccc6b1051325e63b880c98e331c43fe4c9598e21fea639cc730fdd319e63987ec97cf1f7c5f38c670fa1324e5f387cc99231b4c1df4c8f8dc618443c08614991b1a941dd84f0991707d41714c898dc61774318860e990f0ff4360851c990b1b7c18181e7041d320e25d846f094d320622984550de131fe4ca8c47132d2fa628085030a0a141c61f85c30b8e1bc2631c1010db93176402880718bf0ef403686e098db220c622888498d322844518c658902032c36e4c6191221c744494c6f915e31344584c7d8122216a63dcc7b10d6216c63a8c7b18f231ac4358c7d103e20bc4208c7b10da212442a4c7590661c5441a4c7d90b62054387881698f731ec63e8c6b106231e44118c75102631c44018c6f18c231946348c6d18be31745a68b4b0f25317662e87a098bf317c3d74c6d98da1ee2634cc690f8d319663287d698c331843f34c6f98de1fd263ecc6b18f231dc6388c73108a211c41a882f103e208440b880f0ffa1fbc63e8c6718c61f3c3e887cb0f7e2fa43de4c7d8fbe10bc3ed4c7b909221625f3cbe70f7631043de4be798c61efa635c8251896209a63ccc7718ea204263bcc7718f231ac6338c630fc21f8c3ed87cf0fa21f2c3df8be70f7931e663987f098ef31c43ff4c7598ea31cc63787f298eb31c44004c738fd231243f54c718fee310c3fc4c6f98c231ac3f24c6198ca31843ea4c6598d231943e24c6998da31a43db4c6d98da31bc5a58b490f2131be62e879e98db317c3d64c6b98c2319c3e94c6198ca31843e14c6598d231943da4c6998d231ac5a48b470f1d31ae62e879c98d3317c3d54c6798c2318c3e04c6198ca31843d94c6598ca319c5a38b450f19319e62e879a98cb317c3d44c6398c21ec46318c6516862d043c44c6598ba1e5a631cc5f0f4931866308c63168a2d0c3c54c6398ba1e62630c7a718bf1b543d14c5d8da21e5262dc0090eaa002a62cc0090ea6002a62bc0090ea2002a62ac0090e9e002a629c0090e8e002a628c0090e62002a627c0050e02001a626c0050dfe001a625c0050dfa001a624c0050df6001a623c0010df2000a622c0010dee000a621c0010dea000a620c0010de6000a61fc6d70da61bb261ec6d50da21baa61dc6d30dae1ba261cc6d10daa1b9a61bc00b0d9e002261ac00b0d9a0022619c00b0d960022618c6b7001530be35a800a985b15d40034c2b8ae6001a614c571000d309e2b78006984b15b40034c238ad6001a610c569000d307e2b38006983b15240014c1b8a8e000a60cc5450005305e2a18002982b12340034c138916001a608c489000d303e2438006981b12140034c0b8906001a604c4610005301e22f8002980b11740014c0388b6000a600c3db000d2ffe1ec800697fb0f5c0034bfb87aa001a5fcc3a7000d2fde1d2800697eb0e8c0034bf38742001a5f8c39f000d2fbe1ce800697db0e6c0034beb8732001a5f4c37500052f9e1b9800297cb001c1b8800497c7001c1b7800497c3001c1b6800497bf001c1b5800497bb001c1b4800497b7001c1b3800497b3000c1b2800097af000c1b1800097ab000c1b0800097a7000c1af800097a3000c1ae8000979f000c1ad8000979b00241ac800a979700241ab800a979300241aa800a978f00241a9800a978b00241a8800a97870d340044bc1868200225dfc31100112ef613d8008977707c40024bb983de00125dbc1ed00092ed60f58004976707240004bb1838e00025d7c0db00092eb606c80049757035c0024ba981aa00125d3c0d300092e9606880049747033c0024ba1819a00125cfc0a700012e760528000973702240024b99810e00125cbc08500092e560418004972702040024b9180fe00125c7c07d00092e3603d8004971701940004b8980c600025c3c06100012e1602f8000970701740004b8180b600025bfc05900092df602b800496f701540024b7980a600125bbc05100092dd6027800496e701340024b71805a00025b7c02b00012db6014800096d7009c0004b69804a00025b3c02300012d960028021000d2d8e002801f000d2d86002801d000d2d7e002801b000d2d760028019000d2d6e0028017000d2d66000801500052d5e000801300052d56000801100052d4e000800f00052d46000800d0005) (q (ReplayFast.packedGroup 6 0x21c4212881698fb20bc40e882d1086215463e8866993b327441e884910a5327e4248c9f10aa21a463d888098c322f44634def91b623646f788c918c2232a6f7cca7113632bc65b8c73917a2312653cca718e631c44348def193e215a639c87d18e2218c42d887b10e21c5c4374c719bde21244294df1993620e26f7cc9b193a20fa64dcc9b1bde37c46388c731bda2f9a6f8cc5d101537be6e8881a9bdb37b43ec83970fb537b636f8ded0fb60e543ec4ded8dba1f6c02587d89bd7261c62889889bd3270462789c29bcf1b8c4e78baf13a137965428d53150d378e6f186e515ce19cc5724de395ca0bc45734d2d9a5a2c3c3518b0c9a5b34b43724c97965e31645984de1966e316c59c4c9f993a210c64f8dd118f2207a64ecc9d1bc2317464b4de19ba2207262ecc5d0db1377e4da81e9136537763718cf31876160c3074ddb8dca09f46704dd98dba0c146ea8cd91baf030408681069bab1b74088803f19ad374e49f81851281374640a83d3102d373e437887108b2115c61f4dcd9402285450b8a07141227ec3a189f09b9701a40334dc98b0218941bd859a9b8f1b740808ba10205371631283850afe166a6e1c6a109aa1a4a6e0c1e103fe072a6dfc37f095136f61db84f09b770f841bc83769b73176c1d983aa9b6f2b241678aca9b6b1b94329877b0ca936ce0398c3c9b63295c52c8d650c0a1b82645c303191536be35186e49b5b0ff429d84369b57079c15b4da989461b6a6d3c6df04ea3696022820e9b47175c3714bfd88762ff46d0c447187d367e20f86d89b3b1c2c0aa4d9b82de02cc0ab4d9985920b2c61e4d9785d20bd43774d958dbe354c10c4c178b82172c61f4c0d8dc2156430f85d30d3e2fea5d7c58704061b7a5fec43b17fa10da5d1cba3175e0af25fdc5ed0dc1350e19082850635351632786e4983b18543714d8d82e230f26c9c6030c0e30fa6c8c6e30c2e1dac30c4d2b816a34125b4c20305bd33c6170874105b52dae160872105752dee37186c10bce100c3074bb5927e05e44a04d5b8dba1b7c6ad83091a62083c0808bb5174230f2679c5e719e535d62bf8c3a9a771b645b38d3b1aea2dec5b58d2519e1340e37185e51a0530663718c191a0715fc3084d818dc60fac2f386109a5b2c345878d2d0d4e1b826c1c3031b0534ee6ba86d916f62dac5b38d250dbe1cdc69d4d5786060b7a6b8cd711aad342e28a86f09aeb2d9c6ba8b6b0db200cc68580310db62dec01a8c4918822d446c0853d19e2340c1c98d2916d234ac13e86e50aae1544371863507ca364461f8d7708e230ec68383cb1b2636325b4c03500662d9c5b58b7b1aea33c45b486d91a1600c436d8d031a5236041c9853d18822d4460e84bb08fa35dc25b83051ad61b9423885511a0e30ec1e58d451b1930765b38d751b022dac5bd8cf1072600cc01886db1a0614f436c8d0b006a30746a184090dc618d42bd8bfb1b1d350e36c80310db62d9c5b58c49006a2dec0198d7519e2340c60e8d0b1b0231045a88d8d1a8634a41c9853d060a0c0c606847f187615e460b85a90c6a1b8a6a1cd43088a107c1f286e29b27103c2214d918db211145fd841e9b1f33442ce4d8d879633e43714d8b84261b7a6c4c8f71219361e49f81751281361631a861a9a8b149429a819f037e14fc6a24d8383ce086a6c0cb6716d62dec6ba86dd1ab6360431a86e29a8b103c2048d450ebe11026c0cd610db1307636c8d0b183a1b8a6bfc28b1afb0c0c16c4d7b8be21b826bcc30505b1307636c857b07ca167420d844519a1306660c8c1d0b3535de36d84bb091e11942524d758db22dec5b58b671aea1b7c39b8303042935d66a98d609a3b1abc68e4d73875a33e26aec6e30c4a35726b8c6250dc535be22484c70a8135b636e8d170e42335a6b5c2d90e960b726a0c3031a81315657c8c5515f5358637186251ac12fee5fd8bff088535a6395819c9acf15ec30b4d6594ae099c52c4d63945628fa629ca9118a62a4a6accb191ab1358637183e50af6185c6afc7851a2535761f886c10af6184a6adc6df0612084a6a3c409081e351c6a24c5798ae2c8a6accc571641355e1a586e307ca177430a4d558af61b7a699cd330dc1354e31d82770dbd35461f2841a9a9f351c21e4d4d984e30ac2cc4d4b8db612ac25784a29a93067c394819a98431b6429283e30835307e60f8c210b31351e3ae843e9a7f075c69f4d458812103c21e4d439a5230fc2ab86e51a8309f416c4d3f8aba1b92608c6db094630442504d379a6e1b6a680cc011a0134f62058411087934066808c3e9817302c36d4d3b8dbe0c0c10a4d3987be0eaa69bcc151826127a680cd011852166269ac6e307e21b0430a4d3384921cd41254d0198023402698c6dd0612335a697cac9059a2b2a696cb0d06562c3a695c67b05b134a62cd877d0b31315e58e8c57163d303636e84b7093a12d2605cc0b181a127a693c6e30c4a344a692c34b0dc61894691c57b1a25348627584e91875347e21b8767087130c668a84f51862347635886f09a37139c2728c3a9a1b343436c4d1987d6106267ac6e30af633d268bc1090db9345627f877509ed344e37183e51a2318d43094d0f8b6216cc3784d0d88321d9c20b4d0b8c4a1b8a684c6db1a0e11a42378c3b187e15fc2a6859a9a0f1b6c2508771093d341615187350549340e33c8ce50e9a) (ReplayFast.packedGroup 6 0x32ec75889709d5f3ab4757895a9d5b3aac75689469d573a9c75589309d4f3a9c754891c9d4f3284753890e994332a465088f899533a9465488e49d4b32c475288d09adf2d4c5a88c41008a338c0174c518a5631446b74e018982048c7004d398bc60ec462184df079a34e26b9cc43078a35ca6e8c6c70781329e653885f1ba2378c43b4cb1994e32c464b886098ab31546964ebf98aa3afa75dcebb1d7d3bbe5638ad69ddb2b1456b4eeb958e2b52774cac515a93b9e5538ab89dcb2a9c55b4ee394ea319a770ca5514d13b7e5298a689dbb29545334edb94a6299a76cca2b14813b5e5018a189dab281450c4ed39406286a768ca0514353b3e65189ec98ff259463f4ecd92ce31fa765c93d12a13b2649d89509d8f24f44a94ec5922a249a6f7cdef1209326e6f78902994f329c64d883a994f20dc4284cc1964e3302652cb25198132be5938b2a996f2c945954ec39d8623b2639cec311d537be7618def11dd32ce65988d29d873b0c6398cb7195e3294653889c9d8732cc46b4ec199662352660cb291981315e58d8c569a5b2c2c6964ebf961234b270bcb071c2d3af65828e1698ab2b8c62a4ebb95c231526f6cadf1bd9379656e8dec99272b6c6494c679506319a64aca811929314e53f8c531bca2a2a629cc53152d3ae65228eb794623ad65108eb3941637fe4fa8ddf9bce277a651c9b1194532ae4d78caa995b26b46564de9935232d26f3ccb91bce37a44d38ddf136d37a66f489c49bcf379c4e94c7f92ee31fa65fc975197d32f64b98cbc9bd725bc65d4cb99d6232e46f5896d1bfe25f26f5cdeb13153ac64ab8eaf92863ab64968eab92323aa64858ea791ea32864708ca99d4a2332658c8751ba13a966f18ea5196232a444a887319413a9645e88be9bc7217464bc837109932663e58c989bc31f2464c4cc19982378464b8b349bc3378459e4cc19982378c64b8b329bc7378459d4c5598aa2bdc6f18aec98ab31545804ded9bda2bd46f18aea9bdb315457f4c9399262bcc6f18ae89927315457e4c6798ce37945474c6798a62a6a64acc951bca2a3264acc531531317662e8de5151131766298a949947328c62e8ddf137d31766f489cc9947379c4ed4cab9956328c6ef89bc994737a44e54cab9bce2762656ccad1956377c4dd4cab9bd22722656cde713ad32d665a8cad1bbe26e2656cde9138d32d66f389d498ff31fc65a8dff130932d66f58992997f32fc65a8dff130532d66f58990997b32f465a8dff130132d66f5898e997732ec65a8dff12fd32d66f5898c996732cc65a8ca5113232b2659c8bd118537466e88cb31956328c44b4dd1917a230264ccc991ba2317464a8c67192637b2751caef060e2bc2750c63f08da13747214e9f8d860b726fcca5714b236c46fc4df7866a37da6e0cc471b813a766228283015e02a26dfc6db097a36fa6dccc431b7136760b780b31b3a366a6ddcc411b7534ae37282cb1a553a6e62280c501513a666218d3899f3310c67c4c8399061b6a644c1f503fa322436f4d4d8d4218f43464e15984e30ac70a8d4c9d2f21c4437844d0db13a5612b873b04b1372e0468c4300ea08ec0988dca9d27096c38682549d231b8c30887690c313a3e62682cb0182043405a80dc9d1b1b6c077871901e1341668286e49d17312c0454e8989721b72743c4a90db53a1612286e09d07311c2a54e818ca21b9273fcc4f0aed39f620c86d89cf7105c36c4e7988361b6273bcc4b07b939d662381ca9ce717bc3704e7198920ea2737c5ad0dbd39b62d586de9cd718443714e698c261b8a733c29f0dc9399662280a89cc7091c3704e6184921b8272fc24b0dc1397662180669cb731040174e59820a1b7272bc6170dc5395615386e49ca70a743724e5185461b92727c2a10dc9393615286e49c9703d436d4e4981de1b6a723c0f10db5391607986da9c8731142314e418c1e1b8a71fc2110dbd38f632a86e49c77129436d4e39893e1b6a71bc4a70db538d625086da9c67195c3724e3198b21b22717c2190dbd38b610786de9c5719343724df198860eaa62dcc5b069d31d62818d149c2b1dfc2cf4ca5994a1b6470a887910de11344384c71906620d420086e29c2b3854638885b1092213c63a8df09c5303b436d4e278dc618841f88c8e9c4b07fc1008c389c470cf40648daa98431b641c28c209c431b8c307877f1839387e47884bf11e533f667e86e49c3b1b7c31a857b0b59386e1448c389c33316c1a2834e9bdb37b43ee4c7198e2218a696cd2d1625385e6968b109c2b31c44324c5d98ba20226e8cdd11031384e18582ff0ddd38462ac85f09c1f281c1128a089c1b24fc28489409c17295c2ff8a589c1324fc28789409c0f1b8c3128d030c22160461d4e058b420e1c36c4e03975e1842700c4c5024e30fc6278c3c9bff25ec29f89789bfb253449f872f128137ee50385b7141137e630086f09bef079c1604df5820e1b726f9c2e10e7e0b625f3c6e503aa0ca414f4c7d835a068a635c3d119b931e61be859a98ef050c0a08c3898f70f4421b4c9d87260e5464fc2150dbd36ae1868daa98db31041bb4ced817633b436d4c698baa174461d4c6f84c6097c3774c61940e08cc5044def9bde31846378c69194e227c6368c9f193a31ec63b8c7918d621fc43788811066212463e883510e2201c20386d898fb20344108c7d106a))) (q (q (ReplayFast.packedGroup 6 0x319a829cf85154541467c28aa4a09f0fa41f68c3aa09b18ac7184d3f8ab634fc370504b818e3992824c6e307ee179c7204b799c522de472250438dc230ec821854f17f5411e5ef838917f941166a986350c661b7c0f38250a08717642ed8c3aa0830c140628c629d0f1b6c743876d1b5140fe18482d89fbb18847ee503d927e060c4a0503b89c61acc345503989c63cf281bc871089a21ba7d5c6e1145e35947d550359e0e30ec2a98658a0670d2c60e50318372068a817cad315762afa816c6db06f240ae2968e34a0532b247fa8acaa04f32646f08ca91b12328470f88dea04b0bdc811c2db0e9a0b72810ccc303ba38ba80fc581203b187c735501b85ee0b7a80cc6dd0372405e0648df4a02b27cc36f8a15142e404e70789fb202327744f24def9f0a402455586e513e61b7c4f389fb142e28a451d8a4f14c629c464a8aa5156637bc5578aa318a629bc52f8a4b146e289c807ca111426383c4ee8c969bdf3a8c5618fb71dde3afc6f2900798ae3af46ac9006a00b13dc3b984f49f4f14e42708fa6a01b354c31a8e2c9937378464d900d11ba402c8028deea01b31cc6f7500b9f3a23227c2ca9d05222a7a6f0c89119da224a64ccc990db20e1c6f04f839f063e14370500994f629e431686d8a00f2cb4660500599663b0a801c3f7079637c2800c30305c93ffe1fd838d1e513ff670f88ca9ff7079c7fcc303056d3fde01e8d3b1cb53fd63328663187d3fce1fb83cb08813fc61e983d104a93fbe6a9863304b53cfe79f86e49fdb077c1308e929fd715446a24fe987ee0fec61d4bed887a2fb421b4fe78d660cfc12d4fe58db2111c1c08f5d1fc71d8473c4bf7878e2fda7f0c44908961bc27aecf5d0db13f7e22283c708813f761dd8bfa9fb730fc1c58bfc9fb311141e3843c9faf16842d183871fa238a274cc3cb1d31343636c852d070a34327eac1bf1a913f463398fd09fa71b6c33884751a0d3f4617886e498471674611859a9f9f0e1c72d4fcd8dba011c36e830d0192318a7e5c1e31ce93f2601b8e5a9f8f0f4468f4cf79b3233da7e2c451089e1bc27e1c2ef05b53a2636e84bb08fa3a227e0c2b7057e077c5d68c3c9f7f334461f85570b453dfe7bf85a29f7b08a461e4c838db612ec2378c830eb63a1a7ddc1b903353ee625d8c3e9f6f34bc5684fb5957e2b327d9c8f1023e23ca7d8c0c1059633da7d7c93f0a2625027d6ce1f11be3ada68ac3c71a293eae51b8fa99496297a7d3c3cb09e9329e4248ca69f4b27944fd4fa391e213244794fa18a5a32327cfcac90cca2b2a7cec8f1022623ca7cdca5704de29627ccc2bb0e720afa5d8cbb11ccd3e5e48b891e9f2b24fc28b89409b27295c6c98a589f2702e47264c0f89f6303c27a4c019af630045fd4c7588fa31d27c8c1b703863db27c7c13b027a30e27c6c1b7033d3e2e097813118713e2647884c111e53e1e55d8d2f1dd22b045688f6e9f0b268c69f89a49f07268c2ad89a49edb0b1c7b64f818d660f446358c0f09f53de62808f789eff1d6c2d04f7d9c8630ea7bdc55f0bf13de628386f09eef293c5314f7594c629c27b9c1bf03352fc671a8bf11c6d3dc65608ad09edf3aec6f28c571d7a32dc6ac8ca49edb0b143774f6b8a0a30fa7b4c48f092630ea7b3c4cb1c713d9618282d897ef141427d4f4b8db20e042ce8f4b17ee1d846cf4f63876237c27b0cd45182638ca7afc47d0a0613f25f9c59b17e6168a7aec381088e367a7adc2ef19e13d6622283c908793d5e37085590d562fea7aac3850ce2166a7a9c3cd1be13d4636c8629070a1b641dd852d1cf93d3e18482d89e9b149479a4daf865a36ba7a5cbf717e639e27a4c6d9088a0edc6664f478a3e3d16795851c9e872fd471c4f4198763cbc6364f3f88e619947154f3d866a0cfc3454f3b856e09446328f3987a6345279bc51f1e6b124428e4e498db6392438d8e4a9a1f33442888d0e9e670f1c22284429e630dec6364f2f8936126461d4f2d8372069a795c497092a30ea794c37d18d93c9e141828118713c960568e6d818a3992737c0c9067a388c7378e6d03d20c3c15b4eff8dc20ed43558efe9e470ff436c8521088a0edc3128ccc9dff1b842ac8efe9e431b641dc844519993c7e3728e331c7a155c2398c3e984f38f46138d449d0715447414f1d822a046c66c4f1b852209f414586e51e331a843464f09862a3c2262fcc5f0db13a3636d811100723a3278bc3251e133c243464e1b850e386a78ac6e501720be40ea8be70e92394a789c1cf1ce93c460e88e749e1f04340888cd89e1b0a541498c389e1704340888c3c9e131a8c19586e49e0f18f431f8c3a9a1f343c2858cd09e0b18f42b08e829e07298c5328d6514963c065168a369dff1b8430f8bfa99170bb413e8c8a99ab0b1c19882c098b3188c62c852f19a93bf617681f505bd3bee19e80c7056d3be65568abc98bb2a8453e8c5c9def296c5364ef594662932779ca33148d3bc65068a229a5b379c4fb4c9793c227da6f4c9e113f937ae6f58de89bc725144ac4ea9928a257a758cea7125d32e648d892e996b246c49a4ca199422432752cea511d132ee46788e89d6b3a944714eb7919e238a75cceb31d722972759ceb31d6e2922759ceb31d6a28d2759cdff1d6628926ffcddf1bfe283a6efcde71bbe27e26f3cde7197632d465c89aa9bcf379c4f14cbb9d5e) (ReplayFast.packedGroup 6 0x3b2c763893f128224dc397892aa2071b943508d44a20308f47104bff9cf22ffc73e50ff8d1a1dd434a4cad86961b040ce4e9b81623a6a828ca070b922822633cc6720a13b966338ee4997b32f46564c7398e623fa773cec3120141468288ee69947414455a4cab99563e0c65189eea1fb32ac4f550fb995627a264aca7319293c460d886db0a6a1b6281ac69f2069356e8428d5aa12b1ddc84a4e1b9c4a30e470d8f10a1f3354c87a50df8c52437a82ec2f720b941a605590689edf3dbc3714fff89263ffa823cbdd208d407e80f86e29e0b17847824fcb83fe3f2a789c1f9051a3c4a6ddc38d1b753d4e2ef8f529d07179474150a595922b2c6db90a49b830a1c11b81d11b8139b61478e6c9923317c6484cbb9d8232ea87bc3b319f30f3c67c50f58dc618841f28c1ca1e70d2c34850f18aa617ca877c6c120e943b6372869f184d43ae3528690a1d31acc34850e7851a0a3c61c50e589b61a32871cf2f0a39437e1dd90dea1c30e042d050df8ab21aac2f950dd87e2436e29b84e31e99436617682da9f970a347e550d794e2325286ac0471cb5434e0d781a90ddd423626a908c998b1b8c3108cc4a1a302340478c38a19f15647aa5009a0123b9280ad0bd202a1bba866cca9194236247ce88dca0b7416c1ca86dca197188460e4b8d971a2e3c0a94c5394be414e8298a6f18a5421e84386e2a193197456550c78c3e380a862c8f1024223ca5cccb971736054a5c9cb931732054a861c6d9199a1d5c6cf4fb9897a3ee2860c5390a39305660a8c3ea17f40dc36c502fa05e37927baca4f1eea325280aca07202a282285eca09140e08b485dcdfb0dbd42e65038743141140562db82310dbd3bde77b8f84977b0bdc16f4d058dc641d46bac5811ae9426684c86dc9a6718d421b4e4b8db6392c3818e44976313ec3b784f89bb71b641f98835206e21246584cff87d60ec426990b2976f2edc61e4b95829e2e540aa4c09925638344998948a0571b6c1c2902aa16f1b741828f070dca0a4417782e10dc642dc6228c09180a33fc2e986830dc2376c5d88d250db12ec636e830505de0b7c36f8e231c4a06b405c832900d205640a7850909f21d8c27e4b6f940e2824630820b045230f466c806f1d29376e36e83050dca0bbc17082df0dba1b9417786e30ba61b840c683450686376c0888d6d16de2ec26edc6dd0dca0bbc37185d30dc2376c1828fb11a662dbc5d84d338dc6174c3708cd9187a08f43728d330dba0c1466b810f18c61b8c2ee85d30dc2336411e86e505de341415782ad1eda2ef412d4d0581723412699c06b1a652ec637280b906522ec47c54ddb8dc22d7c5b18dda9b9b373480a4dd79bae1b7267fcf070dca0a4436e830505de0b841a586e305be2ebc67f86d8a0e71b8c1f99072a16f0a4478386e319e61b9436e830505de1b8c16f8baf05c20d2c67f86d89fbb1a947ee4cff8dc618947484bb5976a33fc3774d8d82de363285ac325063533761e784e719b942ce2ef83cf1be1382649f89411c1214643784ddb8dca0ca40e98ddaa1631b8c1fe90ac9bfb253c6fe892b126542be36f81f51909350e11c83371a8542b637185dd0c6638826c5c6df193e1cdc6c54f1183c208dc78850ab8db214b485150a9811e396a80ec6e30ba64072636c39109260de463650a79f5e3e5461f50a585a21bba851c6d90c4a0e1473c50a18dc6174c84fc6211cd536ee2498dbaa1131b8c8448c1ca13b298c5688a711582325484dd051156542661848c62a12f148c3368e30a12b1b8c6818e6b0b023482730c7331cc13bf61848efca11339ac6478d532111424e18282b6a1230c1415f508f880a100c61d508d8d661a5a845c2570e6e0952844cbaf2109421e2c18f6ea103420437250858dbe1b7402183091b162dfc69850839fea312461e50819d021db4719507f989209b461e507d818a0ada83dcc8f0dbd41e61198e3e9d0718f474150778dba39643828df4a0eb1b8c1f890738c4a39aa741c57f1d0541c611786ee9fd71b9461d8f071fd53a16313861f1d0941be29f84fca0db07146314ce78db20e14673506b99da391a834c0bf1cc930a636f8dfb14212fce2d18bf3185230fa7a9c3f71ea5419e47888f30246049c61e4da1888a3682832c43b0ec610fa831c6e30af641863128e68a0bf0e4c21d4f13846e07947894bbb977630f282ec6db05da1b9423a86751c693cde29d8f36a0b7012c1cb86dea0b30d2c1a3868ca0af1b941768be698bb0fe424b838f1e513dbe31a83fd1c813bbe6268c3e9d473a8c5618eef205e3dba7c3cea31f0d3b8e7518f6ea01340247714f859f0a402462e4c939d46324a629d00918a53b066f08ec09bd73e0c6f54de79bc23e0c64c8de713f932b67c18cac9d5b378464c8ead12bd32ae7c18caa9d9f3e0c7674c739bc231ca659cde119653a9664c8de11d493b0e6f08ec29bbf37847c18c991bbd34b664c8de11f0634b2758cde119323ac2755cde119323aaa759cc991f0637847594dff993237847c18dff14453ad664c8de11d693abe6f08c991d5d415664c8de11d5a2562650cde119323282654cde1193232a2658cde1193232c2653cde11932329a753cde119323a9c49a4ec599363b1275dcea31d7531567518c549d7f3a8c75f4ded9d4637b26f2cea31bc93b9e7c28ee69dcb3e147724c95a0123252633d00914ee)) (q (ReplayFast.packedGroup 6 0x2772733ce670dc947fe64b8ef09d6713442698c3a9d33346c74c4da39b463acc5218e0b1ded47f66278da0a3f730446d051f981623992745c071013e09a47454e4388fe390a72ace550dc947de0da81a9034547a646e91e90db947d631a8e56a3e7188473e51e99d6a47a28f8cded200d3d5e1dd8f56a3df04a481851ed9f3630f48f5ca5704da29628f4cd891ffa31c2807c9f30dbe279c4fd900e9fb73f647ed4d9397be3f6a83fca5714b23e6c83f8d92a3cf0ecc74c51e58ab22fea8f1c4c1098a30fa825c0ad209546e649f91b912813ae63b284409bc302b47324e5b989630fa69dcd3b1cb532660d581b303453e0e6968ef09f0b295c1358a589d870fbc1bd8e7ca19b01148544c1589a63a627c6c1ab1f193e1e6b28a2c9d7b3af46ac4ea38c4217348d2c3e50c66395a8dbd1b72349442e8858ca31d463e1c60a4c71a36e31c48664da39b4631c48db8ec31f0a3e0c64c8de11d7229b26f7d10b1b4637ba813d1b718e2409a8f0d10b1f0d3b8e8858ee29de3368c7784de7a36e31c47618de69d5b31c48db8eac9db3368c76c4d639b46358a752cc711d4934b663891b71a593ac663891b71d613aae63891b71d553ace6d191b718e23b0c7594eb598e23ad2757cc71236e3aba82acc71236e4152650cc71236e3282654cc711951329e6388ca69b1346dc6c44ea7a36e31c47534ec5a36e3b1264dd1b7193624544944c57a216315a6acd10b1ab1477e6d18a26a3bb46dc48951dba36e24428eccda314513d5e3148f569cb700ec72d51d787c636842114f6b8a063daa6ffc0371add399e05c83231ccd377e8db8da318e2377c77891bd1bfd401e8858ebf200d47566c3892aa3a745646258ff4a3a3252c48b8cb8a39f336437051cda2b20ae28e5c33d212547262369102a38f46dc6388eb51b12402c65051c582f61bba7a3c4331e8d3aa67548cbca38718d46c850e58d4243928e0cd530c66094a72fd1770ba6397a8dfc6910f0e44e282fc63520bd316e1398c5aa2bb02e48ae51bd93e242e44f9510b962a0cfc58b4dfd927237f278ecf1d221631ba664cf2f0a761472666cccd0eb233228ddc3d300e211028dcc18302fe30f2739c6e10b9a188473951b7920e04d44844e51940e17045044e559caa1c7c72851b5a1362b028d9c5830b0a30ea8d8cfe10a56428a8a1c271228546be64b91ad9bc637aa8d5c3ef0c4a16047344c6d87de161463651a99de63bda8d3c2590e22096a8d2cc711c3e1b6c85f90cca3473f4416e51a18af62ebc7a786dea33f31c442d9037195132c66388cb10db1467687d89fe9f271b941778f92a33701dc1284cb1a06e32c28ccc37b0b0218942d05197850a0d1c7ad51958dc2187c6bd4fff8b023ffa83ec2f705b93c3678681e720f9464e0d6813303393bbe13686031ddd33863728c3d03a63382798c3ef1e61464613280711d29463e03c9188a31b32f44a4895ca31708dc61c518984a21d1412951879f56414a8c2ccd91fda095c0388c3c9fbb3f7437051818dc20eec8c04cbd9d8632f26f5cec31bd532fe7618cbe9d9b3b0c7664c7f9d8631fa6efcec31bbd34b67618d2c9bff3b0c6ff4e538dca0ca405c8e530e92399a8c1c6b309aa1a2a8c0c6e10d4a2fea8bfc6991fc145f61f286250c3545ee19e807304a93bbe7778c3ca2f306e40cd4ea188fe3a828bbc23d0bae1b82858d0b10dc545d613e917385de0b7a8b8c0c905852e265c18b8904a12e4612d8b9104a145be19a833f0d253cb60d68f2ca2db3f441778c23070a1b6a8b5ccf3188a386a8b4ce6922cf1e1472b4d618dc618d46b051658db218a41c28e7ca2c71a942e7868ea2c30c246b54dcd9402373266dc5d319b5457e05c81ad1f1601a40a7506f87c6148428e4e4d8dca02dc1658e4c9f2f25346fe8e0d1f2d35a60cf8d6920dd4576194814ea2b736bc350814ea2b30b4c16a8c3ca2af174c3705155871a44ca8a9c2f705b5454647884cb11e538de50385bb141130565548aaea1070b548414bf197e2305471b4d918dc6187c2bd8d90a29f18cc8a5514d940e28246308fbca2971b8c7f48c3b0b02395a8a4cc4f187d451e36084db1e6d420e1699082974b3fe41818ba5058145165e88bd5091e11ac23f9130a127032484950b18d8242c26b3c6e30c62359a8a1c17302da1bba8a0c6df1c5e1c1c64f513f89ba137c61d513d940e305c504513b8dbe0c340248e2ca273446c34551378dba06e466f4f218db244543ab8f209d8725ac78889689dcf3b9c761913511cd3b0e76188fea26b23c447988df0e4e23726d1ca1f143a08f46d186e0a2670fb479851319e0e3df25facbf5187d44be6d783130d25412e095828f20952fb61e88bec9d031b9474087791c792e661fa83f918752e4e61e8d8d00d62e4c5cc8b8d1d1544b66d5830d03ce1d2415c512b94762b445278ac12253298c86b909aa24f232c65d86db11f623f47ce88dd1d6d35a66b4819ea13f1b8c634909ea24b31bc12c51238dc610046798e409e5b04a4796512187c6147288fca5f14c2382c5218ef2a23b1b6c25d84711c6d446e11e86e12233174c37151178aa23d5288ac6d9077211146cf51138c723f1a888c155221f1c2c0ab4ec78ba63b1a886c06b1879442e08b811d19b1442649f817f128142be6a990aea20f354c3198cd91d2944160ce871303453b1e34f90fe9d97) (ReplayFast.packedGroup 6 0x1b62951cd7522f93d3629d8f4ca54347141138dd2a47b3c1c3464c698dc6125c24a8c6924793ef61198fbca53f304461f523d8dc61b6491e8ce6997b14e465e529d8cb63f82838c53909c6448294cc21d2531374e49f89411ba646e40bd822b20e1470e8e186e2a5371b04371529983b638ba630c6e30b9a18cc93d4c4fa43e313c9068c61237246b25facc2317e9433e31490cea52f136c3608cdaa52b0cec62d5171867a079c8b84d298c520e14694524f8d3e493a890c52522414a4e372867108d618fc67e50e989c643a2948c15118be4592848c0c921214a3e61c804719bd481608c8c3ca1d7136c8754dcd93ca373450091dd1da2293c8ec8ee1240931e62c08c78a51b0b5492c4fb5957634bc7da528b9fa20b8a944ce2d043615ec2db8f7ea50f06040be8c3c9f5b3eb48059222a50b38b410d857b0b6e168a864d0c915914a0e6ba8f54a5030ccc62d527fa0b6012421b527d80ee422a93dc61f1aea395a7d6ccbb24463eb48ed4f0d866a3c327ccc0c105963e62853c0430446362a71bc6c50dc53b4e4f886df1dae3b4c5038a091c6e27fc2dc90fb214e49e64a48cbea17b42f48e252778a0a36f293ac47b08ce44c2939c6d90702111c73c5269996249a2938cf111cf149be50a91d8a4db212436c885b240e40dc935d1ad1c1a4152758d0551d6238348d64e678ab2399a931c6db05de498a934ccbb2445498e36d81ad24c5499e322859aa4cb1b7c4f88dfb23fd498e05c8e44a4c33e5492fd03d1c0149765c28250a4b7487c92cd14d189644f2894caab0dca3b745289128a4af1b7c4f98e0f244944a68049128a4ab0fbc7835253835a3e2c8824d33872634ca928c2ef01720ca4154524f9e0e43fa778cef1192e46b4624d0a7189246e2926c0751d294786314918099830f1c27f4c5798ae3302894d12923c136163608d84a49718848fa52498a7e31f25f9ce0d1d5144ce1c89132980330045f98d7aa48f40247714ca5994a1b8a6c2c3fd1b09325652f8c94a48b447c64a4c13a1fa27fa626cc4d227936461e991889efb3cbc7be4ca586061b7c2bd86db068e187c65286351b2135167e882f705de38cc6a28c1317e546de495891711ba232c4248cb11d6e1b648db86dca2bf3f4417b8dc8a36f46dc65c915e989f27cc36f89e7195627ec4ee8e0f243d32968c984011949373e8c9871317f947d61f291f4994b18d472b4cb7996e32928cdc33723352fee1d98bfa98133024904515fa35a3ebc81e915f10e221bc6e780a3189e46e2921cca71d6d490650a91dc9c2f2ac455f8ad31bca315465b8e171949442e4ff8a1523b23b6c8854c93899e41ba889c3930a7a444a885c9fb23ba487c527910a9c2f385c6498acd159e34bc77ccaa91df148fe4ee8caaa47b0ecc682508f8806423c7978ea0a3a3245c48f8cb523a148ee5288a629db323c409288f2995737a490f91df1bf627cc64b5055922e3aac8d691d520a9471649f89411ba647128afc8cb0db646b482a8f951c03380447850839592420c5654f0d96aa2d4c7864e9997ae2f3c74c4b5196ae2d448af509f979e427a8a2cbd909ca451274dc283025e3a6a766cecd195531fe63f8caa9d9f3b347674caf98fe3b3a62bcc57195d32de62b8cb6a3b3476476c5239a3b228f28eed1d9147531ce63991dc9dcf3b9c8ee4cbf92c632fa8edc8fd23b548de2bd9072a3cb47943704f879f0e1b82761cec30db146968d286e2a2ab126c8aa516d85da45b28a3c3fd228d37ae148834b05c142be31a90ae9e130a447844c1587623052751cea30dc53d5e7ab86e0999b333436c4f318b023cc28d5d1ab0dc531762be8c5ca0d30a3c8345041a0821b727d5c1e90dae158a88fd11f1f5537be8048dee9ceb076473a5055a0aa37aa902d00914c6481291ac537197b133c28e512b92923aa2771cee9142a3b8c8ec912a9d5b3ab465e523387d60fbc61d4bfd835a04cc0d14b8f971e053275ccda11d722ff2918cd8919693ea67d48c94a24f449c8ed51df9426477a79fcf3f19a148be84d91e0a45b38344a44f6d83563db27f8ce9304b63fc46a98d1ea13f2f5484f4dff811e37fa626cc4d2299378e6f18deaa457212436c88cb0db6216c81b8c70a453328c5604de3a41e378a8dbc849119646dc6c4522787164192614c8cb0db61b7446f8f9d243942e68ef90b9185148964fd921ea3a347446c38948a217298c51b90d71496319c629910a976f258465f5159959245645654b7f96fe2eda911c8fb23b5380670088f2a33709048cd522180e605aa90fca1123bd485e4a49216a43b3adc6c44baf975e1b8a84fc6e307d6427a90dca37149548662699002a42f27ec4ae8cbd13c93dc680490d71ee148560a8871902a5484e6c48920a423216c81b8ea6a41f362465c4db399b236ca6acca07141241442e286f09ddf295c52c8f9b1ddd385e70b8d58a35f46bc7784eef8c0e3bba906ca0704522822807d00f23bd479634f91e49c971b6c0d68e4aa41746e462790a6a3c723c447990671896478a8e8c9211256302449991d09b67096c12b81db1b6548264ae8cbc9777096c5c88bbaa40f212436c885b206e3ac2902d0d71dd2426c5608ad11bca401a757ceaf1bd53dc6774909b1ee23b8a901c3810b393e1e2ac869f1801474e56491d31595447e51c8a4b223e3e1c52f4d2d9a5a377c77892019c1e)))) (q (q (ReplayFast.packedGroup 6 0x335a8e1d1c30db1344668886e2a387470c371819921b23f0c36d92dd07fe189471a86c10dc538d671a84910dba3d3c69186de9c6b1b8c3128fc30db60e1460c851f1c6a304497d91d7076213b47948f471fd1475e3128fc30db60e1428f842323ae111461193230af6136436f93191e9e1b727a9c3b11ea54a7e37186250db60e1428f90a319ce2ffc1d893230afe30646118f4b0a364a7a991c6250db60e1428f93231e5611bc2348da91aea2fd28e1c6e303323f0c36d92dd23861b840ca83ff030e0ca4969814f25021b62688c57b1a214a0667686e31f861b6c29283850c4a4a0471a8495092e33ca940cfc319da4a0471a86dd0a363d3c83d51fda3fa30f28e1c1990dc6174c8e18d410dbd38ae3388e2aa38f237c36e86d9109240dc8e353458ef216729a1cf691c85397e5038a09040a08d466c8e5e9edf07d47b786dea683179c2f28f2aa67f07d48b04f6f975e3dba6abc2911aad4cf617d82c5260137363708a2f1aca37327f4c6e31fd24cee6ba8e68a6731b747878d169bef0c0c1458df6999f0cd46674dcf868e373a7e4c1fb1f914a0667680b91a0d35565d782df060635543714e7b8db23d4429683bb0ece39ea7e9c6db070a3f4a709ce251e9d2f2671282d89a2f1b746fa87091a2d396e7d18e5b20cd430627190c097972f2c5e48e13250138ce7198fd105b9439678390e4a66f3f446785335a28a30ea847c40508063c1c84785e521c94cce11c868ca6633c1c3509316a65f2e547c9532d87fa1b8a963c671258d4cae13c8e18a6530bbc71b523d8ba648f289dc6df04ea079c89d4cf784fa33da810d02118794b1e96386e4a64f414c6b28a5ea64b319406484f4a6471b6c7958e34a07f080481f5321860a0a2c1704e679a7e399a98fd29b0db5475614782d8a3f33c9c8fc508b8dca0bbc695513197b22f5467680b922621b9280bc6dd060a405a97bd2f70b4537c61d783c31be131c60f38efaa3d332c48f45027a04e31c436d531183ce4c428e7cb6116b6446c2e991cf21154ace1f286331a9d3d0661d838d1e8131ce63988f11dce32cc46588c90e4a23ca962d2c50dc93ca66ba8f2897e72fcc6c4528fa51e1b727ebcf7f1fad4c365e8930c9943328495952d599424b52627cc4f0dbd49ee93d86e2a5ff149497f4e3d9c7a1b9267ec2ef19f930ce61991d4a63b1b8c360901ca2e30c348b85299a5321b7a634cc690dbd4c6e18291749c9f393c372531987c63d32899c49b2265429e85386dea3eb47d437151e1a3c21b82649c53919254c5e34987830d19400e2f39002a5b34b647d6531596be2d6c833531396ca2d848335311867a094a7b1c5e71ec548be3728aab245d45f6360915522f94c3e2138ccca2fb33cc8be4b779c5e2ddc716530d9a36390a90ec2ed05bd38c6337869b1c6135f634682911af945fe34d917ea3d347a490e530b80824812984c7870d154c1e5d792dc9c6314cc7185305a60a2ebc18482d8a60b15ec36f530399da11b40aa4f7d88f2119c7be51f1959a2c0c8f8530185821c8c15e52ff9e2247ba928c27d187a36640e992509a5b27cc6964e3b9f7238ea97ec4db0d421a4a66bc04319ad375636e81bf1ba94bee36d846920554be60728d6ca5ef1d642cf4ef98db2413477c52f5987e305c90152f39bea2dd46314be98dbe0c340248be922754bc66a98e209f5b3eb489352ef8dca11d43508c26a0771b042ee90e9a1d21e1c81d52ed8d421a3a957c69f255d389e37186c11c4d4bae36086e29c7b11d43508e3ca5d330e4023810aa5cf0bdc81152e58dc62ebc0fa91f50dbd4b8e6b28a62a5c304a40d68d9ca5bf2f6c5ee8c1699df1b7c6a98d950e1233ba96ecfd105b54b6e6a98e68a5b3488c70f9126a43b237436e86db1192387c90e514f9c4a35fa5e9cbd3179e2f448a786e2a007139c80152d78db218947f25085849a4212952d2a5187948b691691d0a5ab4acc90452d398be339a968c6e323663dba842d08519b14b3e5ff8fb8a59b1b8c1f8862520ea323c5d792c30dbd43d62e990f4a59709840ed8fee9fdb1b741828fed1baa41de36e8f0b187a030483b52c9975e39a2963c4752205389e37185d31c4d4b166e4910308da33ca80dc30903ea406a7eec6e10ba63f72961c30922e54b067e882dea56f0c2495b52bf860a406a95ec0fb01f238b25f4c73d1c7d4a9e95385bd17d14aee61c8ce321a9398e2688e429cc31b847308e629f5b3b0436e88df11ce3eb27cbc91f12723e5a794cc3b1fd23ca295cd05b0726321295bd29b22e61b6a95ac33d04b949d65e89274a56732c476088e724462484753922d1b114ac60f2828d239533f67e88cfca00f379480352af8d82174c34652ad89b237c2955c2e905b93be67f08e789f6b0a346bc50e18b6a43825f9ceab17e53e4e372827d1b323e4a754c30519c947562868d0e9c6f09f418282e0a4cb277493250079d7e401c75e8e37196d481636f8e3f0e8233ba77fc6e10baa3bfa7d9c0691cb9419e47888f320ce1b6c70f86dd1f664812756d1771d21418e0a481452209459e371916720c536266588ec111ce488c75b8d8923a2245c7558ead23aa3aa26f6cded1f6a3be456752a987063a1a953cf790b7e2fa265ec3fd19794a966cc81dd058139ee36c8629070a39ea727c0b70596393a634c275190948f634f923ca5374a6c634929b20e2) (q (ReplayFast.packedGroup 6 0x3b467688ed5237a27fa871c62507e21b046818d8121c5342e1848bc89d6f32c475b4f4781923d1a619c5b30b6230cc6858d0e9f5f18942bd8faf1f2a480a7dfc2f705bd480e66892031f7d41b636e80c920d94d169a28e04a1c343842da838126893df6473922297b32f445ea8bd909d23df279ac5371e694bce9798fc11be947ce8f986d89aa31b646d08d50a3fb06cc0de86ee971b35844255139892245d436d4d858af63612825d04b18713c361868f0ca00307d48005123897a39c25c0c9371299399632d865f0de1489636f89f11bf6489263dc53d18f532963708f51194940e636e8ddb0db206641ff8f65175e40e40cc8ddb0dba0c141708f65175e1b64614819503220ffc3718d610d82189436f8d031b023ab483086db1bae399486c91071706384a81cc6e11dc71b8c36090a09bb7376c047808d21cd376e3a68c291bb618d43714ddb98521b8c85886df03ce1b646a991c30dca06540c881871bb63b8c1488d53067e138c19a8cd30d8240e430585e50bce3cbc5b68b8122b633b498691229dc72e245b64ddb8a721b8c14886d907fe376c19f84e3066a0acc19e8ee319a64abc979905b1b5e1a8436090390dc244e42f285e720c21b6c6eb910707a62e3460791fd0881376e6a986df03ce2e245b65123a2aa33ca5b6c6df051e439c7128b6d19093b8e15882b318c530a636c8c291dc606641ff91231bb6138c5bd86e30d82436c81286da96f714ec37186c1175e07d47b78b7b1cd21b7c60d905f082a3322887cced221e4c0a690c27104be469a6edc9dd0dc6376c7608ee71936448c3608c2923560ffc3128d031a424c6489389251d9614ec71085e71e5e41bc48b8f971d9e33cc7348baf15b235744f986df21961b8485890471aca28bc5358a4323862aa43728199157635fc7a68b0323a232fc87d89ff1da2358c76d900924e9448e6ae86df0dc61b04046808f0332439c1818bc923aa31145d791ab224546fe88d8239237d34f61e58d3ca0c33cac8384e5ba2a2396a614c6d91aba1b6461486df07fe42c436c86e30d821b7477191c303324184148828b051e0a34868907d0db21b8c36090cb14d61b741828abb148638848d5862515b2306c6798e691f562ebc2b282dd1ba23f442f388df18e621246588fad124a216c8e389211bfa326c76589dd1d9e1b64312903716061b0455486e50a723f649628c9123a23d746738cbf20524b72614c6db0dc61b041ff9071092a125c6798e20a5bb47ec96e50618dc64c148304e659cca1b72720d0e716da337a771cee30dba1b640cc8e410db630a44ee8d5d20fa1b7a964c3b1200530a6858884919623b047738ee31f5a24947208c29124237f464d8ecb1d9e1b7436d8f9d11960ffc36c86e30d82432c3708d65145e29ac29c903711be2aec96482911486470c55486e503322b64145874d051e0a3458190d110b63f64908922d197e43ec6e690b1109232c47608ee71dc63eb44928e41185224846fe88cb0db2237c36e86db1f3a4b24147828d21a248449168cbf21f60ffc29c8fd903221d346eb828b16062b6464d8ecb1d9e1b8c36090cb0dc235945178a6b1576290c8e18aa90dca0664812907d175e3dbc5d986df13e23b4c7348b811b2627fc6b1862d20523b6c72f92469b9b35743128e21235627cc7348cf313fe2ebc76882dd1fa24b148fd89e51b9a442c7cf913ca58b1b6431286c10dca148496b86a125fa11b49628f1f0d5e1ac4613858b187e196c77c4e4187fe1b6437186c120e2125424b8cf31c413b8e964828b21621b6496491c315521b940cc83ff051e0a3437190d10d8214ec771905f0af62dec7348e41082a104c2f2935119913b8e36c8ee30db21b8c36092d9263213ac274933aa5b327cc4248cb11d823b9c64d885b0db240dc75292d9124a3b2c37186c121961b846b2853b208e28bc5358b031576290c91589211bfa18947418e2123562b647348d210bce33cc5d792e71e5e27749878ecf197e43ec4ff8ed11ac63b6c8049274a6a313a47a04ee38dc61b0436d849120e149d67ec9275205244f4771504d8a4e1aec8264d9397ba364a8fdc8df0dba1b6c46591faa68f36849a3534f80e6473a83ec30903ea41f29a6c1f520f9432e37185d3219543d687a86e2a697138c8b750b5866a42d2964d2c90dbe357436c52c983320ffc18186d90dc60b6431286c125913e9e19f8c6502d23e9a9a4c5d523cd39960628df501be3992722c3b31ae92eae021811102152e9e5d38bab1c894d1e290916c985730ac97b4f479e8e1b7283dc6e30c4a359a940c55725ed4b4e7e88cf097eb1b74991c0490dba03147a3c30d18c53ca636d83851c7139d60e68e74a3af044c26486da993f155c61f4f4d90b6471c7a6922a9987330c0ee8c9e9c972d945b086db01663c2c7254d238dbe27cc8a68ed6a6771b8c312933a96e71b042ee8f1a972708741118b92a3f73e746c4530f992647425bcc0b916f144be19f912e97672ecc5b88c389cc31b8466c8e60a38709f48e152ad8db2148437186c10bce0ec4956930f1c4133a63148ce8a2db0edc666502b8db63cac3388475205541d66799074a387470c5d7819907fe1b643718d610c4a1b0436f8d031b0233c47ad8fd122da1b6c292838521463cac8fd4e498dba04447248b731ad938d61908ccea5bb43ec6e6500185da400286cc6dd0222) (ReplayFast.packedGroup 6 0x2df619e827d1ff6058c19e912d11ba326c0f3830304fa31c49808c9f1b3207fc0fa8e2500ee08047c78b7d10b64c0c6398ecb0dc627745d7915b229a1b7466a933d1c3244a44f986d9109240dc1f286251d6a44d46fe8ecf1a46473c3708a2d1dc6358c4aa8b970dc61b641f28a6b00ee2ebc0f3833d16ae3a8c3618a432312466c56c8f5b034228b458186db2482433c8698f851ee945a637183e50c4a45a25cdc62523492e5e5db919ca39f1b8c8c485dd234944a66b086d896fb09d402081bb21a202745be86d91ac2481264fc6e300e60cf489686dd03ce09f4980915b193e44a4370861f0dc60ff429d827d0606473c36090951c06388416f913923820bbc14b8299190e2e5c5cd86db1e22451c0a64c9f8dc601cc5ad833d0606079c13e8c7122b6473c64f8cd923823634371834b1c420f9436c4d8d85b22f245d7823b0db218948d28254993f327c17786db0dc6079c13e930105320a5c5ad83031daa3632894c6e307fa01cc5ad81e7067a33648e091cf0d8238826a1c13f1a85363636c83e50252363264fd21d13ba255419e912d11ba326c64f885b260631cc7658caf14d61b8c56c8073217e3e6c36e81e704fa0c0c63882df175e38948e786d910920f946b08625234a3ad489a8e571c0627cc6fe8d530d862edc8c4919b1eb643ec8ce86e1145a2c0c36d88c91ac639ec70f90cf1b1241544f289dd195637a451b91dd2251487613e830303ea487264fc6d902521b8c1f2807316b6079c13e9301060631c476a833d22b6327c03986e304ea079c8bb833d06064cac0dd827d19aa31c499e8baf03fe43443128e91234a1b0c98881a104d2434a64fc2df05de0a5c14c86db1ac236346e08cd9193d36363708e7b1b1a05547889290a26b484c7fe8cba993f09d412e823b1b4944de36f821f04e238ba5bad01916ea44da990c28b060a14142819305264237cc7e88625254e16742d18381193d476e24c8ea09cab1b9413e8e54996332c491191db226a3ada7d6d20f22553746918918d241236a66c38da89f571b7402481bf1b8d49d642d90371d694746911900b194d2fce907900b19714c0618193009e831b7c712913aa3eb1b740df91f4a63f406c98f51f983ce09d46d2c6df1c4a369461c4fd38a5a3f4a5e5ceb7241d36a6495920ea4870e14312859c994f329c91191db226a490a981d30311ce476c6ed88cb248549a636d88c91c3e49a2825ccbb2426232c70f904b11913b167628da8a24f32d47498ecb1702449a871d0e30dc53a969818ea4a3bb285c8ee5239942e48e28ecca1723b13b4650a9238a1fb43f47685343a1fa280287dd0fb1da132fe4a58cbea413252c9044c7398e6249264dcc7319353b9e77389229d273b9c4924cb59dce326a813d027196932e68138cb89977409c4904cb1996232ea760ccb11d81329e6538cbaa34f469c749529fa53e1b62810d0210dbd41be26b906ea24312548904eb39d664d0a840d0811d01392672486daa55b0fd49564bc5978a2f2a898cbd122612d565aa91f897332e647a04ca199422fca86ec6c121b93cce1f28f32a2ef17748bb530da61a1b72887c46d221d37c61fb8df096b32d643715049a0921b8a9a7c5dd269d38d611c8e34a657070c99550978d52425a963d2c70dc9473e2ee91ce9a77023c0fd8d3aa3cf176c8f35077a0ee1b727f1cfe30db12f6631f8bd8a26715f48994f4d85223d92865ccf31d2136a67658da8a24f2edc63f4da99b5231fa981cca71d8144b6064912c970324ac7068b80a0bf372c3704ed584fa3b528b9cf2b22e61b6a60dc5d30dc53a760628e9ca45f3aac9354f7595563b748048f75245d2dee17782e49d0b167c2ce8d3f1d092ffe36c838517fd37d65648acb0cc60b4c47888f3262a396c8e986db098a412e7ce86dca173495c85c921e9a870d1c6a14c019ec23002958d2b120953f0620083f1033547be36086c323dd4d0e61d84692685325e1a3828b0635477e90f91df237a325a702d1ad262a4544905506d8dba0124186906ca0df12648374d498a7a11fc63550e98bc643a2699c3f7079634ca63dc63318f54aee61c80372575479e27391e6a6471b740df93231a914206372846b2102154461d4d0f9aae4aba858c28b068e42c2986c0491a6141de5b28b6116ba0c1483b515b81860b2c15d512189d214ec89050b1826642d29a5d0e71ff5367e3598d1b0d153f8e7f18d9ea0e732dc1a58c56a4ab0fac92a50b5847242d28fac6dd00924262875c5cf21d5496e7cf925a9ccf0bbc733520193e61b7c7688ed7240243ea955c2fd255535e61488d78a2ab16048aa4f338a7a3cca8bbd1770ba6096413286e096e31b7c0f08b709abf1b8c6af91f49d27096474983d3067e13d25b8c1ff1c593cce1c986351e65376e36e88dd1c3e3df26d4cf97176d4b3e9678da89ccf0a147334b57975e4282824c63520912d663128d809be3179c6f84ba78db602cc5d38154a3d347a465c5039a0721b043715039860640e4146819920722d645ab8bc8a6471b7499190d0a07340e46ed8baf0db20ffc8e186e521421b843718b7103ce18948398d031b023cbc9a590b122aa3c1a9a5c6d9175e31148aa8cf2a16342c436c91c30dca30a46a98195030e30e40348b8922aa4d2c679915b19da4c326edc3031bb6066416c4bbb97760b028e4d1c90dc93b560ee82c92601))) (q (q (ReplayFast.packedGroup 6 0x1b8c77186db260a388c36f863518523cb2982c6d90d823b8c9828d27119632cc65a884919623a4c76589dd17023b3c706892b0db6136c36092db200e24cc93c90fb0a723b8c98286d90c4a431c756932d25ae3c8c8148521212e0c1455d8f9d20562aa452186df03ce29ac98e916921c628bc6a9863711be358c56c920722564b8c581833526423cea96dc5391dc61b6c98286c10db218948638f571d5a148426d932d25b6349c36f90e3234d3d5e37085d31ead3b8e37190c71dc6472c0f48e831c461b7c2bd86a103260d2c815932d19be18d468890491c3a42442cb8f2f1d422e62771c305218e0d1c35084db0dc6064c1a5902b1dc6147c23a908f07fa32f477f9171092e310c2f392fd1c420cfc6a986350dbe079c7fd8ba5231203147128e2d210a011c64d508f8a3e136c8478f349dc71b6c36c8d61265a0c1486383470d42136c371834b20561b7c0f38ee3175e160496092fd067e2f8496b92ad16d63c1c8a34ee38dbe079c1a3932d06961b8c36c86250a42136c8638eff060a425c35081931cd6438c734911b1bae43646a98637220e14e496b8cd907a6406c7f384fb25fa4a9c7b58557233140ae36c86e307e2431c267902b0dc23b8c370862106960d1c88c8cdb0c924602771d1a11dc540ae371902b0db20fc494f8e36a057431c1a581970326133c36c86e307e24a7c29086251aaa340c6c08e691cd6438c815911b1d3a358436f92c31aa60c147d886df0402389486c8539220e01bc66c83d31bde326c99250c78dc60ff486386c10a3e32f424a849719e61b9436c929f218e30548308f45210e1b7a70cc3391c313d1637183f106120b7c5d7851f09b614e47a250c78db61b9499486db0dca065c74e81930312431c37082ef1a560c1436c85210dc61b0499684db1aaa18949668b5921c6340c734911b1c92354c66c8e9507a614e46498d1322e61b7c0f38e251fce01bc9928cf6a1c714dc8714c7798ee38d2863c6e325361b042e9932d218e187c64750c78db64cb436085d30dca1b7c86392c2a53f0bb47e882ef253d424619e90910dbe03241828cdf25e639bc62585950b263cfa952cf9b254942ee86490bb19023f125ddcc3d03be2eea64dc1e7067e3f9c64d8daaa47301d48c4522593ca489266fd05b0726337a84bc6bd212d45c63728671092a125c7f5509d9dd22d5c84e51499f4645448a453478dc618bc30e8e6897c31b641f18be1268d3c0e5218f029b3336648b84f039e063b4452751bd94863b7c76d8a4f1aca28b45cb4ed19da246f491c51779256403c85f8eb09b1b432485d86f0a41b00fc6b6505393e21b7c6099052a30b026c8c251a783ce0c3402481bf18c6474463291a6a667446c9994be59282144c49f4b6396ca2d8c8a64bdd97b62f7489e4be397c62f9489e4beb96b62d748a650539bf64902998c5d3218e35f277fc6e30dc23bfc2e9901f247943a626d90e9266145268a490669bd3277491f8de92471447e88f9052a3531b845178d652351425e311909697df2fbc5f585989f8b2b2456590c9205219847e24cc18a0a3302932c8cb24c939461fe92f0a3bf487c8ef8e51241a396c75851479fea3c7a7bacfc508794a5e14892969ee33ac44f34f458dc618943608b591a063d12770d23125514d1e5f19346a5c728bc3708b97149e4b8c7708f709b7b3dac6de4f859b96216a8cdce0d24f136f66de8c3ea54b453490f4f999f324a925abcc1320252e5e4f29134a39f42fc65d512d867a44b289ad3431da930466088d8e9f870a147e14f378ce2490a97ed2fd0d22179c7834be98dbe079c13a8be8a3a31b747878d6c9b0b18946798d849e0b15e478250f18bb21a7c878500790b61b644249129200e0f8c81b8f9d23a2484c48f8cbb1d6a245c4658f3711bd4c0e46e86dd26063ad489a5129a606335646e86dd10b61b6442490371d6a3a5a803c6d9109240dc7525013a482404c8ee509d949e427480352a99b0e46327dcc9171ba142e685c923ea23b1b6c338911d1f724aa461f4e4d9c9a33826f7c30519ed47e636f830323f144865c089171f2d2df686386e2a42339ac6478baf1afe1b7a715ce2b0dc92ed637183e5215931ce7e88e36a68f4d1c36c4d8f97fe363a99ecd430dc149967589264998f331c6674c9b818a462e11d918aa6032ebc7344be785220c146f94fab861a3eaa782c5511e09479631491e49d2f216c74b91349d1b1b6c17b8e8ca1772b243308acaa23f290c88f514da29a42ea8ecd26f237a47626edccb11bb6232a8c7c1e7067a09d48c74f278dca30e479380b117cd4c0e46e93029dab49048ee91bda37a27ea5bcc6db035a2de27d9c07704763eca5fdc6e10bb62fea64fcfe12145456e1c28fff19d335d46748c3a98e329ac3718c7104fa0cf40f3915b193e45341818ed520ce4c046cc912d11ba326c36e933d0db2212481b8d611d8227cc5bb88e71aa609c41398275244645a442d8c730b0215fc56c921d05be3ad476589dd05de3f44175829b24261b6c4648bb5155637f49088ecf24f2348c8ce926f16fa174c2ee87850bce33cc3708a2f14863da489092fb1aca350c76d89551b1241545818dee96fb09f40f38c9f0db2358418186e307ca189463893011b322ddc6a990331a8131c65d78c711aa645a436c4c71860609f463881e71c4a1b8c5d7833d16fa2e2436c85dd1735) (ReplayFast.packedGroup 6 0x479c1f288c91e423adc6e890fd1ac6322c70591a515b248745d789dd25160e146b08c6113ca2e5c4f98d7713f644f490f8a3715763df2645c6d90dc2479c37186e504fa3cec77086dd1916337c969909699bf245c4248ddb123e1b6479d86dd0dc643744aa8e1f11ba3b8437286e12642232475b8dd1191627744f28d6113e627ec7608ee71f2e2edc9a18ad9145a2e5c1c28ec521fa358c31083e51e42479c5358d2f1556337c48b88491bb6247c36c8f3b0dba1b8c86e89551c3e237477086e50dc24c844648eb71ba2322c4ee89e51ac227cc4fd8ad91d823b9c7cb8bb7145a2e5c5218ec521fa358c31083e51e4214f481b85d314d609f4181866b0cee4a2c5d78b7d22d21afc6d88f771f6e292c51b923f243e48bc89e8e8910b5337e8ad8d77227a487c55d925e9bbf21246ef51e993ca47a28d3d03d1f053a2621a8e88a12f0e142499096a3d327cc4fd91e8992b290c51b8f0319293cee3728ee10db64c8613e8f5aa55313946a44ddf922e47fc5b18beb2372377a9a0d24120262d8c5f591b923192f2e46e8bcb0db932fe4248cbf0db1314e76e8c5320124d028f4c9171092313c85f91e89bbf42fc6ef5275909249d436c4f158dca0ca478a4be59aca2f9437051b791961b6c49591b72551404693791d91c1e4042817ca2f20ff49049964fad922e2d8c5f58be32372478c7d651099ac62e5c8de8c8697cb2f94884907e9bf3245c6fa920f22563e5481e9082997f216c81b91e89b5349e46d48cbe97971b6c4648e1f1795497e5218f031dbe32ca954d2a924bd32565258c94a3671b8c2e991b324954d0655793409b631b641f28db1236237e27dbd0d715563b746298ee51f6d32de5578bc51b1e3aec65b902f1d79495664792551d8d46ce8f391b2a5c71b7c6b086d8a4bf237492f86dca12f123c6744f239562315a694c5590ce234a28bec6350af645f28f8cad123e1401e80183cb0822110a6f6d279207a37b283ac7791fad3ff67e890229bdb49e465f8f951c02483a738c4c31ce1315e55d8eed157e2b4c75f8c571bda3af292fd26d24be46b2650c91711ba1b74895925f19414aa67ca91ac9c2f2ac45e28e16974f06b419482ef174e4aa2770c6d91ac21b7a6ecd0d718ce4bf46ec8eeaa55306b405c8b79172a49426cfc6c30bba367c68d878722e14d065e28ca399464d02930d26125523b847fe90269b1f2aec7764eeb955e2f14775533598da4cd267dc6d90db631b41c286710af61894683847119f60fac6c74eeb957642c47768abf1d762b4c7754e179576385a933c64924cd33362228ccc9e5b45147965133a26641d296dca3718ab27945558a43237a3c0c6b28a4b2012435c6298fb6a5534aa49304fb795561b945578bc51f6e379475e8c5520e5349e86e86e2a17b487c85c90bd23593cb66b98c3a985335947be5261925624cc8c692611ba1376e7608ddaa09313548b852fda1ae319c65192291d762b44775ceeb20e535362f28d4ca30717748c151718bba1acc87951638d66458a7f6cabb214a3fb2860cd63265940ae768932c9dc72e5c9965305957e315c5698eeaa18f2d5c99651f1a13647c2906c111037e48325c6cb8d1d6d4cb65218d652659318e75e8aaf1bca2afc56952079826481a8c2c1bf17e9335e4f291bd1e0632ca996cedb2659325664a8ee524454a968ce8a43202627948de89fb20122d548da90d71eee4a947814fdb8c6a0f947ed4e179dda385a5f6c63317d93c7678e8cd719b1316e0e08c5aa13b0d1c16c500ba01632c27bac3c71ee9481e6fd926e9bb334bc554532da0124cb25f0d2a709f53fb67748feca6833aec9a04f7d9dba48ec659500ba0163df2752cca720163a925aaceed16a94cb67bb932c98ab3154697909a9d933b7c52590091d924cb677490d71fdb3aec8da934198ae2b447754c879eee32ce80490d724473ba48da8b559d762b4465b8eeb9bca3af2651cca31dd52f166518ac2a137426c7754edf949e3b7a764ca4f14c932d665a8ec89d9732d47654ebb96063aea75fcb031d7d3af65818ebca28f451c37251cd867e473270cc3011c31473e65391ce9e8f3d1c36e4f6387d63d8a8f2d1e50dc13eae7d586dca0df14ec837500184fa40025e3cbc717892d4e5a98b549d4f32ec753505384023fda7d9c12d1f65409e65d90269be3137c6f84b5796ae414a65dccb119753e661868f989d1f2e8c7474ea59d4a488a912c9dd2449480e31292029ecf1b6c1c18f669e871b6c1c18f429e1b3c3465985390dc6147c26d86c1190e4d0478d4cb38dc6232c659884919623a4c36c90371fda216c65d8dfd196a3b2c36d8f9d265a3c3414584db0d823c6c2f385210bca332446f8ea723363b341488cdb0dc2359488d8a2f04fa1b94350916f16062aa4146828f14862f8496b902914d6358436f89f32402358c76d90091bb224ac706920715762b64895909c9bb306e4064928f267249f27f6c6d90a421b6c9968f0d060a06fc371828b09b609f437286a105221b0466d916f1e361b8488d85e70bca33246ea8fed20ee3764038918504aa0ad46314f0d9e1a1b8c36090c70d42136c98284750a3e3b8c81591a107fa430424b917125fa310c824833f0dbe079c7fc80c51a153c3686386a10dc64c1423a851f1dc640ac8d086e30d820ff486091711886412436f8f0d229d4c1677183051be6)) (q (ReplayFast.packedGroup 6 0x40445bd8323198d2dee5bd86d90c52296477785e91eb92dee7db8bf31b3224aa5c7c8491d82245c80089dd12aa32bc5af86e30ba629ac3728f3b0db234bc4f986df15563b9c56c827d171e1b9413e83290dc63cec74d86d916be18a436f834b207e456c5bd8c73234204c41c2859b22d20f9469f85eb1c9e45948c591071e222e0c6564b8fa06e2e3c85683e510b62df475290b126363e5c46490a1176e2794900919d23b2366448b9027125632e455d90bd205536669108d9896bf2d7c79d916b0dbe0c340fa90a69dfb09f477e4b5f8db21b8c3128b5f07e21b04681916b0dc21b9436f8f3b06523a6c8e190531c36310c5a890610db52d7e8b58b5f16b63cec3728f0b0db23cec370916b0dc60f9437286df215a4c04372827d0dbe079c74d86e30c4a010c194830d06961e1481f915b16f6468472b918b00d20e146398d5320f23a12980d0b115b235940f38a43206e28bc5f589f310923b0448b900113ba25546578ed71ac618945358d2f15563b9c1c293011ba6354c13a91ab10b6394c75290a11f2e2edc90d4dd386860d148588d650dbe079c5f589f31d82245c8008caf1dae358c74d804316be0ca41868d2f1dce321471f8e250456374c5a88dcb1192216c6589027194e3e5c93c921aa60309f431286df00860c346a091a118e64c049218d5320f13c2e36d8f0b24c5330e36f8cc3187945ae37286df243a45aa90dcb57243545ae51789dd10923b0448b90011dce3cec36c90370dc22e3c42d8ea51f2e3b3c8b58f93207a247c3729221125624cc93c92011ac60ca48639329035a065c99750c78dc21b643728f3b0dbe42b48588ad910923b0448b8ee7206e3a947cb891f126649e437186c114d628bc69789f31556232465c912b1576431a7c9c6df0db23cec371862507c61b0468186e506520c3413e8f930db6418467b8fa71f3145ae51788491d82245c80089dd12aa32bc7738f3b0db240dc8b5885b1d4a3e5c5db92011ac627cc8ce891f0dca1b7c53590ad1486339481e9221125624cc9a0918d0dc235943728e9b065228bc36f891704fa42c47db8cb911923b249614ce58dbe1b643728f3b215a290c5358a2f10923b0448b900113ba25546578ee7206e45ac42d8ea51f2e2edc9008d630dc2359476089171dce3a947cb8bb70dca0ca451789f30dbe09f48588f931b322324850892b19722d5c7db5221867a04a40dc80c902e248828b5cf3b0dc22e3e3728e9b1b963d02726c6c116f146c636c83e523621bc2850c917119232c448f86db204e32a46e8533f86964cfa856c6e307ca42b41a590a09ba3463481e89171ba246347ca9148a02744ac80952a38c6617749514f01a43e42e45b18be31cb641528a8c9dd13e61b7c6ef931526263e8c8a8920b24b246ba6efc85b13e649b46ef50bd93e648247d28c4ea1430c243718d6b0f0a2ebc5cd515b8612456a5e7c9f3233a1b7c904901113ca2f3c66b508b948627744f986df223e461c8ff8f21189936a648b8da8a18b06b46754ca7922e329c48f8ca9204e37448c690c5238936a69188da8a13b0c24142909c96f30c247ea8d6b03fe43428abd05523fd36be6d7832922ae43fa800cee71d953ad648b88491bb6247c46e86dd0db23ad48139001119534163718d0522aa33ca997c6e501724cba7d6cb571f5a490290dc9e51eee27ec86b921f2436314a79dcf3b0dca1b641a5827d0dc618941f28b791dc23cec1a3834b0db21b8c1f290ad0c4a34944f98a6b0dca09f41818343068a34bc55589171092376c48f8ec11dce3e5c76588dd0dba387c84585d32142380c6aa8ad9243a45d417389dd11923b3c75b9001246236a460989e521fa40444fd8c711486245c36e88490db224ac86e8bcb1576255485e8f00a1171b7479d86e31ffe1b641c2834b0c4a1b9477086e11ca631c451788491d82245c7738ddb0db23cec37183470dba43744aa8ec51a4a3e5c5db92011ac6247c495893306960f9485686e11aca3b8452189f314d62f2c9048c1320263eda5bcc6db01720bbc0d68d5516f23a448b490a122361b84194908b1c9a441c0358b8e9e033b447804e538dca0ca4371827d06060bbc78a8e5316a2355469f8e910b3645ac1008ce49f6f3ddc4f986e515b248747db89dd1496279451b8bcf93f6313a764cb511c493c069968f011d912f463718bd1179e0fbc7034ccf9ac64d049964f3b8dc63b843728c710dca3b8490e89171092376c48f86dd1e762dec70f86d921ba255446e8ccf24ea37444ee89e5125609f47ad88c924da48fc7608ee71f2e2edc76290fd2686476456c885b060635844f98ddf147235ac53589e526861b945d7820103fe45a43198c7718a9337629e83e50bba0f449548c7b2566337474c840f1a95333e36c8ee11e762dec36e90dd070a1b9413e8303199d2dee372827d06060ca436d8ba716a22dec0978e2498431b641c28c2124e2068a8adce251ad5333e36c86e307ca18946e58d6b17922ebc0979169220a10b493852a98dc618942ee92a91aea4692800ce1f1ba243744aa4c8b9bce42e279dc6e10dca3b8436e86d91e76322c191813320021b8c8f3827d0606333c1208bc919e231147e8915aa00340043724c8b8dca09f46978ee106061b7479d8e1f145a1b8455589171092376c48f8ec11dce3e5c46e86d90dc629ac2e9862121ba25547628bb72642) (ReplayFast.packedGroup 6 0x2edc87d86d91eae3594521885b24ea40dc1f292d71ac2412c72c89f3181246744f2901113f646f48ee8c869cb3474c8148e5921b21414632853f1a29302e8ce91d8a4cb39ec9324fdf83ce0c3415c4ccd999a1b6273bc4d5076e11141e3850517ee39dc1338fe6998333042598fde9bc70dec2ce4df79bee378c36086e29c670c247194df79bc60d246fb86d90cfa1a1c3428c0b22da3d4436c86e307ca479414282ef05c2350c65251e599321b948f286e307ca358436f8e4d192d3d4636d852d070a11bc69b86db0db21b8c1f28f511a861b828b6cc0b1bee1b648b686db258e1b8c1f28f5126794b1e6fb86d922da1b6c2968c0b1bc61a141a486e5258e3f4c33884750aae1b747dd83e70dc618948558bff1e8630fa8b6cc0b1bc61a1c6fb916d1a86399a8b6cde306921a1c36c916d0dc60f9436c86e30c4a359c36f8e35175e35fa733c6d90dc2399c8f04d218db21b8c31286e51a7238d496b8f49175e35d461f91a30aae47228b6c6d922da1b646f18349181637dc37291e51932325a8b6cd610dbd325e11c83370516325c8b681e719e20c7c69082e91b2e47f45e34c0b98161b646fb91e317f2378c36c8df717fa140c344852d08de323485886e097f3465c36d4c0b8dbe358436c4f818a063e041e8853d09f21b746398c0a9a6f1b6c3728e810ce234da71acb9b0dc52ff66fb8de30d0e1b6460a8bfd0db638d45fc909d1ac21b7a5fcce351bee2ff436d86d9070a14b46f186850dca4b1c2c485571aa21b8a84ecbaf1bc61a146fb86e3213a16042bf8eb30db938d66f183491bee2ff436d8e7b0dc238d46fb8bfd0db61b641c2852d1bc61a14344867d0dca4b1c33884750aae38e46de8bf924861b8a5fecdf71bc61a1c36c8c150d021a14344867d06922ff46f48baf1f861b94371862507ca35d47f2846d187e309c14593069bd31b646fb8de3069219f4344868117fa1a143718d610c4a0f9436f8fe5232e30ac145933697fb2fdc29f8bfc999b0edc6664c2b8dca3c7c61f855718554a36946921ea3bb24ac8ee8de9145e49b473d88caa2db0c741978c9699a31b642d78cd11b4245b28f1c6e52162479637083bb23c9425e86881bf03353ea65218d651f5133a636d838519d2425c97d5177a43e2f8c4249177243e2d8c8f14de3868e378c88186d90c52306c90851038dc60f9436c4df18db218946f884451aea3f8c236858f0b16440a956c4db0db2148437186251a064ab46644de3a1621b82846c6a10dc6177467f908d17a23c1a7e9cfd30db5346636c83b11a313b661c38fe29bef0d1c6fb53279a5e2aa277acef5264d48ee6b2923a9dbb359476e51c592564712650d12b1f2a32828e2c9170dde471476c8de29cb3396436e51e58dc2306c8f24df78db237dc371862507e20a2c37186c12422174c85a86e09d7301a47124befa19e28ba72cc111008639625efcbdf17de3ae2894c6d9206e216c424891f1d4a44a2714c3871c5137de6fb86d921623cec37086290ab2464c1f38d6118361a7c36f9197051648446bf93370d0a2ebc6004e37919632ec48b926123f53d663198f589c9b1b8c2ee8b9b20f62ebc6bf86dea56f3e8c89e529ba5361b6a98ac917109232c448f892b12663b047738f9724f236a4939931524153cae4f98ed724022d8c5f18e5b1b513ebe4ee8de91da246b47d790bc9823216c46486db122e212465c91509c0b245c464892b19721b6c70290549f6f3edc36d4c198db21b6c1c286e307e218943608c190a4a15ec6088b591e553ede6a884711a0d37de36c8f3b0db637dc37190b123db1b849498e449f6318948d0859aa59f3c442929104a23b1b6431286db0ce20e1488e92cf07de3cb2722c6e1181a39148674df79e763b841a3828519e20a6c6fb4cc79092216c93a8bf29abf18946af509ba1a23f525aec0691cc14a1e5f5928720293cee79d8d610db1415e372827d20ad2e3e4248b8e96f33cec6b086d8a07f056c0b09110971f42fc8504d8598923aba913c447244d317662e86c11b0a2f5483050ef9d82245c77388c919623e5c93c90bf204d2d7e4f292251929304636c86db070a3042860cb9721813cee36f8f3b243a1b9279dc6e51e763a6c5af86df0db21b8c87785d307ca2e3c36f913b207e2de25c7cb8f264240fc98d4b8f971e2fac5ae8b5b10923b0448b900113ba1b643728f3b0dbe2d7c8778955195e348c4f98ee7119232c47cb8bb7233a49bc856909b1d360c8c099909d068e0804663509b95b229ac81b8d2f1556216c85089e5237a27ec804921f1e06435c84d8ebb20e63af46f28ad1157646d281fc34b16f92e3e5af86df1e761b9436c90ef171e28b44248ec1122e40044ee8955195e2d7c37185d30db218a479d86df061a27cc3728ee704fa40fc81b90ad07ca3a4487a8a4316fa46846aa81e7263644ec1a2834305ce3654464885b254232c481390a11f2e49e44f28b57240246748ec8d9910921b6481b8f3b0dca1b7c5af86e30ba60f945be931b2276216c85088c9213a09f4535830d122e24ac65c8fb123da3eda877c6e30ba643bc5d7827d256d40fe372827d171e28b44248ec1122e40044ee8955195e29ac3718f3b1d361b645af86290dbe3b9c1a5903f2652456c7268e3723421b6c464813110b63f4475183851962467c81b83e52142166c5218f9713ca2edc9a191352402))))) (q (q (q (ReplayFast.packedGroup 6 0x4d3c6a99045177601dc8ee8b76a2131b8c94091091bee2f8436c89551a4a46aa806c33d208a01dc36f830303ce354c8ee900d16ee36cc0618ba505724d2c16b82d517522eb462051ab93e61b7c36c862506960f9468192d7206e29ac3728f571aca290c7e986a1155227744248ec109aa370c76390ff0a7a0cf49998fdf09e628bc2f3934f231e216c56c91ab0dbe0c0c0f38d53208a4b2c8068b7700ee059c61e8ff905724d2c8e68bad05ae2ea462051aba3563fa468f8fd91d6611b473184b12052380462688cb11ba376c66a8ea725aa3a4c6fe919b13ca486c7658ecf21f6302a620cc4116ce42047234be1a5020d2c88486e50dc646646fb86e50dc64a041a584d522121a8482c8dc30d5e1ac463a52c989aa35d41e58f62a17f2e5c85f8cbb1811466631f86d923324b246ba51998a7a1b641f292d70c7e13543128e6b22d21a0c67986371ebe2fdc1bd8c3f1fc6155c6118427233219b45f052f78c4a167497b838706f634fc6798fcb188a30e471290cca68f2e945dd4c7586961b942f386a109aa45bc36c8f57266618941f28d250a7a1b7c0f38c750cda199c7f08fe306f6163c67993471cd211fc7bc8f39208931d636c83e525ae189437286a118ea37c46ba8f1f08da4724613858b187e3f8c32d8fe10a623be263ac53d07ca1b9435084d522de3d5c99986251cd2354c8228e7707a631d46155281a5021b7c6b086d8a5031b6437286e31eae4a045b6829103ce0cf41818efb05b22f245d7823b00ee41148b44b6d8db21b8c884928107ca4b5c3728f57231e3584181833d03ce3f4c1f2853d1fbe0b645b68d531fb2468c37286a1228e0ae40b18c7c96db0cf48c4807702ca2db40cd51dd867a080471280c726953f7e19e81e7175e08048b48d53231201dc0b3934aa50337dc37286e322124a041818ad912aa3f7c55d86d91eae35947e986250d422aa48ee829119e24cdc16c8baf03fe08047a58feb24a62f8a8eecdf70dca1b8c884928112aa3f7c36c8fd31cb606b48824be394d621247608ddb1d262e045db88dd0db233546b08c0917c53fae372863f159640a432186411ae6457c7f54e5b8dca1a8426a8cd30d622b644248ec11bb63a4c5c08bb711ba2aec36c8f571aca3f4c5548cd525ae14f46048a6b1ac22f8c8148ccd1fb214a4298862f1b192f8e4ee89e513e627ec521892b10923b047068cb5195e43ec9a191d91db6216c66b8cb3243e45dc7bb8b6317c6232c72d91dca5031b9488486d91fa60f9c0d6819c9fbf1b9437181e70db244247e9862507ca3f7c14891a1266e3d2c63e84d50a7e06fc07f80fd19823fe46b09169067e354c7af9205187e17049404fdf9bee1b9435086e30db213548848fd307ca334c19f86af0d6231f436c86e50c4a14fc0df80f701fa33047ef92d71fea451c7408fd10cda19c4333906b1fc23b62884c6e50dc637dc884917920931a8482451799bee1b8c88486d90dca177436e86a109aa1acc669829123422e6a884c6d90dc644248bc8dfb1a4a1b7a8bcc6dd221206e436c86e322f23f040d193391e220cf436e80c90db21b9431286a103ce0c3496b8f4921261b740dc80c91a2e3d1c0f3833d01c633c48118e41041a2e22849c6db0ce234a484953398dbe358436c4dfb867a1b7406486d90dca189435083e525ae37ec36c86dd07ca1b940dc8fcd03ce0d2c19e80c91eae189435093391a0648942c0913f24fa0b5c8e5527d975e0cf46aa8d5721ce4ccc93e4dfb8db614b43388bff1c4637ec7ef52258c4a3ab47f791689a530ae46fdc291228d442636c91090dbe349436c8df70dca1b8c7ab8d651486442436f8dfb12aa27744248ec10dba237c8058e931d9632bc5c08bb721f627c48ce926f1db615ec31290e115762b6426a86a1155234a48848ad9244a06b488252258dba3e7436c8df70dca1b8c7ab8d6514861b7c6fd895513ba212476088df20163a4c7658caf17022edc87d89f1233a49bc76d8abb12562aa442d9275206e412c60489e5244a3c0c7728c9515922b2c7cf866324923f6a64acc95244628bc93292449a531b6c464852d070a11d43388d291d6e308c5178dbd1f3e3e8c9098c0916bd442636e830512aa27744248ec111be402c7498ecb195e2e045db90fb15b237dc26a86d90dca1b8c7ab86250d422aa40f3910906960d0c1a28a6b1c720d2c0f386dd060a135436c8f570c4a1a8486c8fab230a012413a8dd519b249347128f41043615ec2db8b591a2a0a4485b92c11bc538e636d88c90a5a0e1423a86711c7243047d59185009209d40df8d311e3a475c265924d1b7a38942ab9288a1831b642968abb1eae18944ee884910b640dc1f292d71cf63d2465d8a2f20523024860510992aa27744248ec10dba237c8058e931d9632bc5c08bb721f62b6437286e3155237dc88486dd060a2b646fb86e50dc62aa44aa8c87230a425c0ff8fb4a2131b6c4648a6b221246147b9808d011e439c68551098db214b455d8f571aca290c31289dd1092216c81b83e525ae39ec7a48cbb145e40a460491089a2b334c9998fe6a49b08ec92650d98dba3e74535834b157625544ee88491d82237c8058e931d9632bc5c08bb721f61b647ab885b24ea40dc69283e525ae412c4f98e59181246744f2901113f647749964c8794d61b747ce8abb13ba212476088df20163a4c7658caf1702) (q (ReplayFast.packedGroup 6 0x29ac5dc8d53208e43d47ec86e1145e40a46674c1d94861b6480f86e11aca27744248ec1200232bc77391291bfa2edc87d8a2f1ac63b6c29e862507ca340c6b089f3233a40dc42d8ad914d624cc9a08f771bb2461c85e8cb911963ffc8a28e31187633cc96d92f1183a380c554863725724cb485d8ff2a03f0f942e9901f23ce493a864c93313ba3b048008caf1dce37f45db90fb13e646746548cb924c242f45e789e5202246f47818ac9159643247cf8dd905aa382492c91af223d2ee64f981e7148629ac4ee8e2d1c7e2ebc80e86e1145e35946b193411db64cb47bb8dd915922b2c7cf91871772198c16a9259243e312490b4eed926627744248ec1122e40046578ee71bfa2edc87d89f3233a1b6481b8f3b24ea331c7dc90bd179e27948088f0315922b2c7cf91bd21ae3b9433182d505a649648da8c491dda46b475d91ff18c641ca5efd11b25ee31a42db8d82a627237436e89dd13e64c4a7b0cbdd23a535ee37086290b9e1a7c2ac8d7b1ec22f7c6654b6396c62fac80a9287064e444490a80b322192d5686b8c6716a9455e626915696ab48a45aa834b19454c4e6ef91ff26263e2492c4c63a23e318a7c0c6d90dc63e0436f8eb10bba41ec36c83e50dc53e067c08c712501460e36d8cff0bba18948c18e031c0e3aa460392fa9d231acc26a86d919fe18941f292d707a23a4485686db0dba14b41c28c5921562ffc6a48bb11ffe342495185070cd61afc7f04f819d621acc26a86e30bba1b64312928107ca18cc1e88d711f021b641f285dd1d2241ec36f4f818db614b41c28f811aa2334467f90ad25521b72668c6df0af633447bd8c251efd3a463198d7104fa3d6a758ceb10dbe358436c4eb19d6231c494052b791921b6c5cb9241256e4b52758ceb10dbe358436c4eb19bee1b8c7588e910db64a047ee8d65180a0d2c56c895513ba24ac4248ec11c1a32d465792691d262e045db90fb0db23f4c5558e1f1192290c55d8d2f04fa29ac6668e9b0db61b64312852d070a34641dd8ec319d23f446784e9b945e358c76d8cb31eee2e5c60492131d6e372c46e8e9b22b5333656c895513ba24ac4248ec11c1a32d465792691d262e045db90fb0db2189436d852d070a346470f8fd31192467c1f292d71ffe39ec6669213145e34246048d6318e623749364fdd8db2189436d852d070a346426a86e11fba0eec35285550a9e3b0c8218f691d66300c6418dbe980b37dc3718eb11d224a0473bcad912aa1b647e98aab0db6232473b86d90c4a1b6c29683851a32316426a83e525ae14f47ff8ccd1a0642ac6848c3b1d661124214844b0cd630146184e7794d6216c73d90be9b7f36fc6de4e919d221b646b086dea4cf499c1bd8f069d2337dc940827d1eb60d2c371830305de2da456c8eb112aa277449588491d82383465a8caf0db218941f28e9122d2407488d8d53145e39dc6fb928104fa3d6c1a586e306060bbc5b486d907ca407451786e11ac227cc3128e91223640dc535917503ce2b644aa89dd125621247608e0d196a32bc74e8e8f1c4a2dbc76b8d63227e0c0c94091751d3a38946fb827d1eb60d2c37182ef16d21b641f2901d0dc245a46a983450686079c75884d50d4246648b78d151ff60b045c4825f01fa3db40d2513f955644fc8ce8bb717023a4c7c28ea49cef376c7498b81176e43ec6b18e771812335421680b9035a42ac7148fe29cef1b846b28a431db61b6429e81e71cee28bc6b089f314d634bc55d84d513ba27945cb89fb1eee37c497e8aab230e1a848cc921f22de2e4462650bf945e1b844ee892b10923b047068cb5195e32c47498b81176e43ec6b190bf1be13ac675886df1ac21b62758cdf725023ac436d91df0dba06fc98691f517420c2402482750dc64a0436c90411c3239ec3708dc121a233ac0cd8bc31e3a49347128f411d52360c2bd85b72485477e46f884911921b6436d895513ba24ac7608e0d196a32bc36e900b1d262e045db90fb1486216c81b8e7b239e34bc3708a2f181235946b189e5172e3b6c7bb8ad914d635844f989fb23be461c55d92fc9d631b7475886e325021b646b68e810dc135b636e8049037e35b474e82751b824744868924d19d6389470d80e121513ac64aa88491d821b7446f900b1d262e045db89dd1f3a49d49098c091d6239ec5178b9714861b846b28f770db21b8c1f290ab0892112c3128d0d1bee316494082ef061224ac7068cb5195e43ec4f2934323b246f426a8c2704fa2da46b0916913e610ac21389fb243e13bc8288d1d09f53ac64aa88491d821b7446f900b1d262e045db8f9d24ea484c60489dd1256383465a8caf21f627949a191d9237a1b6481b885b0dc64a046fb88cb1d6248fc7818e81184f290c55d8d2f14d6461c56c92fc9d030f9431285d325b74ca498d834b1c0549b64ee89e5268625549368e7b247e1b8451792daa27f1b8451792411be145de4f989fb22ed37c655d8d2f265934e62ee86d90c4a1b9435092d71a722ed45cd8bd30d721afc5d7857f1be235d489f846d19a63a04356830323464724613858b187e4a747f152819bee1b8c94085dd0db21b9431286a119fe13543598cd317a63c1a940c6d90dca1b8c7ab928106962f8488482910c7e18f4692833d0dbe079c1f28ba50b0235d4679913f1ec64bc46c84ba5867a1b7c0f38ba50606189474891691d5a) (ReplayFast.packedGroup 6 0x19c41c28dcb1a362ebc7aa8c23259e447268dc6df03ce0c0c6d390e705b14c8e5cd91a51bee1b8c2ee86d91f023cec86286db1b8a1b746cf86df264607fc1468f4e9b3f0d2c5e88d9e9737469436f83030dc6177436c8f811e76431436d8dc50c4a19c41c283e5173618cc0f38baf1a361b741e88c7b228a4acc64e914b19f2103c7db85570b82166268dc6e30bba1b645cd8baf176a1afc1a583e5234a1b7c3128f811e76431436d8671070a42b48d082911a3633740dc92ff18423edc70a85570b3238cc2df917e9a371b8c6fb85dd0db22e6c5da834b23420a341488f811e76431436d91a50dbe42b48f68aa9175e189481189f313ba2554464884910b62e3c4f289fb060647547608917200232bc7738cb11f2e2edc87d919d20222b645e9903714d6371446f8f011da23b74804901712561acc6088d1b1472334c91d869f21ae28bc77a8eeaa02f0d2c8fb81e7060606e4064833d1f9a405c8f78fbb251e4a548c58bbf035e2e0c637816b22864ad26e2c6710aa2371271dcf811e76431436d86710db20e147ea92cf011a023c68390e719da39b4709511d8db619c436c83851a0e4474323864b1ed2139c6694e118bba189436d8671070a1b847228f871c2211ac24785fb1c7540c63c38690a34b1b8c2bd85dd0db218948d251238c5638c2708c6e10d3e38428abc9dd2292455a96fc44725be448a862c6d9218a358436f50c58dc61b6486285dd20620d2c5cd8baf1a821b8c8628df70bba1b647c081ad20620d2c8828b9b0afe2ebc79d8cad07ce31f429f8f5917da40a43128bd320f629ac4aa8fc78db218cc1e8843d08923f1c82d8d1b0d662aa44ee89f310923b0448b8ee7225237f45db919d200232bc87d834b255640dc42d8ad90d7e1ae42ee8f3b15760c0c81191a305b20bd4148868f1af61a7c34c8a2f1ab2358c9208c29146e487c4fd89e52542361c8f78eb523194a86181892b126632146c5918d04e64a82818c6d9176a43166fb8f81035a4314882834b04ea40c436e86d90dc6189479d830303ce2ee455480b905de09f46aa8b591b36499c3708daf174e44445ca86712486445c5d18fbd266a4c2c9284bb99bee3e040d690c5220a0d2c4aa89dd10923b0448b9001195e3b9c8188ddb1f2e2edc87d891f0dc63cec36c8303157609d44aa89dd07ca358480f89f30dc246748c7892b12662b645dc8093013206928f4c6e1181a0ecc6cdc5d317a2493a862cdf7218a2b647c0834b18fa27744aa88491d82245c77390311bb63e5c5db86d91ac227cc8ce9001195e43ec42d9037123e1b7446e927524c227948ec8a6b035a2aec18181e721962aa46cd91e9125632640de833d1fbe36740b2903f2312408c16c8ced04e20bd41488cfd214a28bc95251e990923b0448b8ee71bb63e5c5db89dd13e646748008caf21f627948ec91bd10b6247c79d8cbf23d224cc5e78f0315922b2c7cf8dd90cc60b5416992591de2447a6cdcdf7218a0d2c37190cb1552079c55d8ad91f0231f43c290310dba14f44ee895510923b0448b8ee71bb63e5c5db86d91ac227cc8ce9001195e43ec42d9037123e237493a926113ca47641f28a6b0c4a06b479d86e1145a30348f68f870d3e156462f919522ee0cf46cd8165254a40a4841904704de47028bbc8cb10923b0448b8ee71bb63e5c5db885b0db240dc48f86dd11ba49d493089dd13e646748008caf21f627948ec91bd20123cec4959177197e3c0c66b91b721ae2b245658df51f3e420c98982d524b240f488f8da31c2d432e13e8f5aa18b290c36c8df71f023cec371901f0dc23594424885b206e245c8188ddb123e1b744aa88dd24ea49844ee8ec11dce3e5c5db8a2f172e3ddc6b089f3233a400465790fb13ca47648de89fb14d618940d68abb218a0bbc13e8ba71aaa3ffc8a290caa18b2aa4862892b1b3a2b646ec932d24b6461a862cabb14d6290c3708d6513ba212476089171dce376c7cb8bb7145e2e5c7bb86d91ac227cc8ce9001195e43ec4f291d9237a47a48c38ad91bb140c618486e3035a1b648188275220a4314024834b011a023c8738f25189e38942bd923725822f7a627c08d1e8140c655d895513ba21247608f81122e40046578ee7225237f45db90fb1bee1b646b089f3233a2b641848a6b0dc606b479d903106960d0c1a2901f0dc228bc6278d63183a24ac0dc80c9225a48846ce8bab155245648a6907e989f1b846b28a2f10923b0448b9001195e3b9c8948dfd176e43ec4f9919d0db240dc1848f9d148606b446f92751f7248c44f29011237a27ec9a08f771bb2461c90f8c4f16c6331c0879019125540c655d895513ba21247608f81122e40046578ee7225237f45db90fb1bee1b646b086e307ca40dc42d81e715b20c247ce8a6b035a3cec63e91f720624ca429f81c112562aa44998eed11be03f407f90f51aa609c482391691fb22ebc81482dd179e365c65c833111960ae48f680e91782444287ac6d907ca27744248ec11dce44a46fe8bb71ac227cc8ce9001195e43ec554892b126643d435f86b90f0a40dc42d81e714d618947168e3f175e45a43178d8d2192232c1c286711ffe490c8a291171846346c2e48c3b1e5a46c41e592f50d5e303a6c6caa913ba21247609001195e43ec36c90370c4a47b47c388cb19722f3c7cf90292176363460b8381071239c287acd6113e6))) (q (q (ReplayFast.packedGroup 6 0x42562e99095255d47a636e86d9237a1b8c1f88df70d8247a426d8f0d0bba2dcc81d86e5259a460a8f4c6d923d2358436f51e99e7637dc8de86e30d821b648f486d90dc618946fb91bd0d820fc453586dd10923b0446f900b122e247c918906d125624cc8629077009209d479d903b03ce3e744ee8e931d963e5c767901d1ac21b6280ec9f318d248145d78e03203a446c5179191229a3ef46918f371ac6232c75b8da9233a490456c91fb1bf32aec4ee932d251a37e47d251fb974e2aa2918c6dd218a3e7479d91bd1bee1b8c81d89dd10923b0446f900b1d263b2c48b8f971d9e247c36c83f10d82189442d9275206e06b46d4923121f629ac681901f1ac21b8451789f31ac6467456c91fb15b21b646b089f30d82407c51786e114d614e481b885b2076079c826830515760fc431288491886179c70192db1ca234d47168b77155218dc82d80471fe64ac422390bb1256482c9968bf3202547ee83091fb13ca2e5c4fd928d15524c6c5a98eb922b94a3652186e11aca3ddc76d90d718ce2aec9968d8f15922b2c7cf928d230d431679d91bd0db619c486291bd0dc63cec94d86e111be21244648eb70db619c436c86dd13ba3b048058e931d96245c7cb8ecf123e0fc462e81bf17ea490c6e58f4098bb3cec8de8df70dc640ec0f3929b145e1b8456c86d90db6149431283f117fe37144648917060a2aec36089dd1092216c81b906124e631748138c430bce40a47958e031ca2358c5bb8e2d2416011c87790e71c4629ac4958bf322562e5c9968aa916a6386a862cc190dbd44e61819138a60b0c0c13e82d8a09b1a6c336904c9b1f2abc5e28d8f1d762aec9824f8183d236925a9c0c516a546f636c91bd1f02431436c86db1e7619c437190991b8a3c048a292332486367c1a586d90c4a0e147ff8cf32066380c2168c691cf202640498f11034946f66b086de9b3f431436d8f011c3e42645358df70696367c52186e312aa27744248ec11f02245c8008caf1dce23246588f97176e43ec79d86d910b6467c81b8d25171e409c4f989e5233a47648de8e451b3e37dc7c08f3b218a1b8c7808cfb12aa232436c885b171e42641f286db0696079c8bd8ee29c8b24ac8a2901f241e2aec72290bd15b23c0c8c38dd8a2f70cf4039826522f647048804ee390923b0448b8ee719623e5c5db89dd0db234944f9919d200232bc87d89e523b23ffc535834b1e76371455d8c7115522b6480f8f2d145e420c7714f01a13237dc36c8f811e761b8c82f90c51192212446f86dd213229ac6fb834b1b3e290c371895513ba3b047c08917200232bc7738cb11f2e2edc87d86db1e761b6442d90371a4a2e3c4f989e5233a47644fd91bd1e023c0c86b8c6722a227747c090c512aa232442488df10b62e3c4f28d9f1d82245c7738cb11f2e2edc84c86d91a4a27cc8ce90370db627ec7808f03200232bc87d91d9237a29ac86b8c6716ea1b8a8a8c92b203e331c8a886e1145e461c7798d651dee2ac45e28c56a0bf1b748c2834b1a4a407c82f8f4096eb1b7436c83e5206e0c2446f8a6b148618941c28f3b10922dd49108d99155247b456c8eeb223e461c88a9156a48718942bd92430b4a459a84cc6d921321b8c86286db259e3ffc7db8d9f14861b647c08f3b1b8a25544ee88491d82245c8008caf1dce23246588f97176e43ec48f8df714d635844f9919d1c763e0486286e31f6e367c79d918f19f538ee495914512662aec7228c3b1c76479c56c8bcb145e482485e8d6313ca3c0c8c391bd1bb142666b086dea59f3edc36c90c50db61b8c1f292cf21461b747ea81bf1ac2024c04a842d0dbe42648b4830923422dc45cf909a9f6f1b647db86e3218a1b6c5f78fff1b3e25544248ec11f02245c77388c919623e5c5db885b0db22e3c4ee89e52686400465790fb23b246f481b902714863cec6e286711bee3ebc8628f810dc63cec91f8cfa9f5f24ac8a2853d19722aec7228c3b1f5e359469991e71eee42f45358e7c9f6f358436f4e7da30e2b646ec4cfb8db21b6c63891eca47f27747c090c512aa216c36c88c910922e3c4f28d9f1d82245c7738cb11f2e2edc9a186db17de387c81b923f06061b8c86286db1ffe1b641f28f811e7637143128671070a06e497f80c919f6341c73e8fb724e633b4238846b1a0238542ab8c1f184639b461d8e7f1f622ebc62185c1051a362c07c92e8a47f237482a9001195e43ec8ec8a6b1bee358437183e51e76189456c89f313ba27949a1923f1e0646f455d8c711bb22aa488f908b19ae47fc5ad8f6097df1b645f786d91f023cec86286db0dc61b746a089dd12aa216c4648849171e27946cf8ec1122e3b9c6588f97176e4d0c81b88df25fa381491f8f031256400465790fb23b246f45218a6b1ac2304488f8e1697df358436f4d418ce20e1437091ed0ab209f47d84e1794d6435c63386db0db2359456c8eeb1c2e2aa477b8d411de62ebc5f752fd8dba3e0446f8d9f12aa212476089171dce43144648cb11f2e2edc42d86d9171e27744f29343200232bc87d91d9237a1b8c1f290370c4a1b6c6fb92ff24422ffc8a49055247e3c0c36e830516ea48848ac86d90c4a0f9436d8a6b1ac2422c55d8ad925f9366613e8d989b3f37dc37185dd0db23e0479d90c50db637146cf8df70d661b647c08f3b218a1b8c9918e111736469436d8dc50c4a) (ReplayFast.packedGroup 6 0x2de44aa812912562aec96d8aa914d6407c6b0834b1dd9433e18485590c4a04d433890cf18f22ebc0999349249e35d41a58d6b25252f2609b8139062e0c645e45309a49a47e26ead1bd1baa063c0988197025e065436e930900920c247128d3118322f2416e80e521aa439a60cc6dd061237548de8197026204bc71291a32612063c02481950db21b8c1f882750c4a1b6c1c285251cf230646ad8071014202726eacb790dc2290c51789dd10923b0448b90011dce1b7446f900b1f2e3b3c4aa8bb721f6358c48f91bd025224ac9848131025e1b8c79d86d9061238946ea86dd261246f409781330dc63cec36c867120be0c2402482751faa426c1f3924316e1375636d88cb1f3a375475b8fb9241e27945cb92091e820d2c53586e11aca3ddc86b8131025e38941848133145e18944ee857b21c2474c90591ad195628dc5258ad91822314a904c309009209d4312909b234608dc0f092851a7e3f2a984d309237a065c46f930916f21b846b28a43145e27744248ec1122e400477386dd20163e5c7678955176e43ec6b18edb123e46f4094892b1266331c90489e5172e3ddc7d48131025e0d2c18b86d9061234947128a6b217a461c86b8c6715b2363c608d17515513ea68de812912aa1b6481b885b145e1b845bc89dd109238146558a371f52319c36c834b237a04a44958955062e40dc5bc8a431a4a29ac608918723522ac45e28c56a6131b7498491bd22c20c2409781311c26389414682dd0dba06540c78f8b008e4be486a53098db21b7437191bd22c21b0498489f307ca40dc46f927510b628bc37089dd10923b0448b90011dce402c7cb8ecf123e18945bc8f3b0db623242928dc51e56409c56c92731ac629ac094892b262a4184663812f0262063c8ad85e721122aa4905912b172e04cc6fc5161a61227cc5bc86e11aca28bc4ee88491d82245c8008ee70dba237c8058f971d9e247c52191bd12aa04a40978131176e24ac71290fb233a24cc6638d63268242f476d8f77146e3ea46338a6b230e2b648b08aa91dd54c266b086d89973212436c885b206e32e2663c8df0dba1b6481b8cc697e73ee47ce90a0a353290c8d44b79a37a04cc5bc86e320763cea5bcc6d916f21b648de81351e761ca4098813317e61b8c984812f1c4a2fb478283031c4a0b6414691f8a06340c43454f058bba1894359857b1e0a33d483d83030d721afc1f3923305b211fc8738d69008a42a47e78c3326892fb68de81351e7604cc09486e30bba04bc0988e2517e61ca44aa86d922260f9429e863307a231ec5f68f5918d6353c1c684af095640a463292b925e2093c53592a91ff62f5c859827d1a8e10347e38e8697e71b645bc91bd026a3cec09986e326121b74098812f17e6384c146909a97e721247608917200227744aa8caf1dce1b7446f900b1f2e2edc87d86d9237a04d479d8133025204c4371812f0d6617747128d6113e64674495891f126640dc93a885b17e6482480889e5217a3b443198d711c260a44347869f0dc23b748568aa9145e28dc91d8ee506120b7456c90e7008e29ac86b8eeb1dea30447ce8ddf119603ac07390d5031634c25bccd610dbd4c262ee86b306964c248b84df79c260a3484d51e9a1ae2d546338d2f1552363a8ded1bd0db21b8c36083f123d237dc3728b790a42136c8719235175e15ec89c86de9bef47a436c91bd0dc637dc29084db23b64b248714df79bee3b825e8c6a109b61b0431285dd17a2439469a86910bee3d8a6fbd1bd1bee1b8c36c8c0d2076079c18183f10d82455413a84e3259a47a40d686251a06372c797891710921b648f486e3237a37dc60690dd119632c448f903b22aa463c495893313ba3b048008ee71f2e3b3c2718a6b259a0fc436086250bce323c7018ad913e644ec46e8eb71bda43ec5d383cb1b712e9e4ee919d145e358c7d68ba69e5f3cbc703911b232235747988c450c7e390c6d28e25221e0a3473a8b77174630f2703c1e7060609d43128c8f17a2380c7038f0716ee369c622847f1e2e3cf4873918b22622e549a34f31a236079c3128d7518763cc482d8c69240a389483480ad1f7a3f5c3bc92f69abb446c36084e3035a18942bd8d5d2266169423f92f7226241d2606c3f10c4a1b84606931d212a0ecc31f8d749f03457c7834c47988e3e047415155a59a1b646fb91bd23d21b8c36089dd10923b0442d903722aa138c81d90dd119632c48cf8cbb1d2637f47658ecf249e28bc8378917204e29ac6b086df13e635cc6fb91bd0dc61b0436c83f123d24b34271915520de06b442490dd1196467c7608cb11d26216c81b8cbb1bfa27747658ecf122e409c8268d05249e1b843128d031e5e3c1c721910f1ac21b7c81c8bd9188a27cc81d8a2f1b0e36746388fb302be05740b8927924b22aa47128d23233a49bc92086df14d62aec9a58ff715b2460a6b9c92b1bda43ec8ce8d631f5a2b645d3c6e11bf22e9c554504d9ac227cc36f86250d820fc4535853b09c6455483781ad249e28bc370903b209a27742f390031ae634d47018e5118be2b6431b915d15522aec18181e725722ddc7f990bb088e482c93c90fb233a358c9968fad248224ac8bd8c4ca0df138c1f886c10a4235348378cc919e60ec490c517d8af645f47998d2517b23ff4901524f8ba64d249275183a2b24cb2966c6d9237a47a437190dd0db5)) (q (ReplayFast.packedGroup 6 0x1a843128cff0d66334c5e98f069ddb0f94776534b84024d2a642c04903ce0c0c13a862523aa468c64282d91f6a086c2bd90e721a216dc7e7859c9fc74d140f383030db209d47e98d61255a3f8c8ea8c852556408c6d3918b0126026404b82f51f1a38648924fe38db21b8c1f281e704ea4d143508625237a04d45d7820122d210b42188fe31ec60dec7838cd3067e46245c2934ba69638925e8cbd10db21b8c1f286250bba18cc8198f5297a32ffc8de8129268a1b8c37286a1237a04d45e8834b2332334c82c86b10d5e31d25e8c6e11aca4ab44aa8aa90dca2f8c9a286e315761b6456c853d0dc235945218d6113e60f9496b903710b629ac51791bd026a27744248ec117a23a9466089551d26449c8149121176e43ec8ce8d631db632cc69c8b97248230245038a0920a244f465d85c51ebe232c35886af18b246c2956c6d90dc60f949a286c125592f8e9a286e50dc62aec36c8ad90a7a0f9496b8fd3155246f409a8be31cb640a48cc867f17ed2ffe4248ec10dba237c8058e931d96277436c93450dca2f444aa8caf0d421b8c51791bd026a2ffc83681bf22424c345db90fb1ac63ca436e86e517a206fc986906d230a0c2446f86a10dc604d49068f0f20921acc8468cd3052237ac70980e3170e067a787cf9d0dca1b8c55d804917a22554554862514d628bc37089dd1486359413a8f0f1db649348048f411c4a15ec6c190e10b6e474c79b8ee911962e349098c09172e34e486b91b515a23afc8398ebd15b23792794c6db070a19c423a852d1e523d9c8eb8dbd0aae38547154bff8db21b749a286e517a225544248ec111be402c7498ecb06121a8455486e30c4a29ac51786e113ba216c93a903707ca358496b904b13e637f47678bb721f646746b18bff0db21b8c36e93450dca2f441848aa91a3241246fd8ad921b1346636e8309237a3d4c68c813b027a3f347128fb49a331b749a286e50dc62aa4786895515b2321a5ffc6db070a316429690a317fe2b6468c844b089240a495b8abb1dba40247748ebb20e63af46f28ad1236a435c69c85dd176a2f4c35f8f07210239948248d209a73290c6b28f7697a31b8c5e88f0c9ea71b6437183e50dca18949a291bd026a17745e98f531e0e34e2776d1bd0e564d1436c8079008a02747e7844d1fc54d2e5ce934a9f9b1cac7e68f8ea68b4d1436f8d610db14d1636c86e31e7646f49a285d30d3e3bb41f886c116fa35f2776cf3b268a1a7c2ac86e30db218948de8133025e04c471283031dda2fec77682751e761b8c9a285d3237a04cc09a830303ce04bc0988e250d3e2de48fc8237051a3f2c16c82431fce43ca5fdcbfb1b362de41a591f9051a0b626bec1350266065c6be4b799ac21b62776cf3b0dc63bb49a285d3237a04cc09a812906062aec56c812f0262389449588491d82245c80089dd12aa32bc34f85590db218945bc8ee710b640dc1f2853d26924a0c36d88cb2252467c65c90271bfa37b471b90fb13ca46544248ec1122e40044ee8955195e46f4094892b1dce1b6479d86e31dda4d142ac813526924a0c36d91291bfa40dc42d88cb204e467c6f690fb197214f41f2813315762b645bc8d6114d6366c1a586b90d7e4c8455490c9186a30dc3178bcf1eea4c628cad1752686476451691951f0e2aa45cb8a6b1b3635841a590bd22ee408c92f8d791a8a40a43069046a633411c81452838c4a45149415345a68a4c646ea91bd025e065c0988e25060647e414682d8a68b1b8c98c86d91e7637548de857b04ea18940ca812f032e04c471281e706060b649a290e6a6334c644f98a6b1e761b8c77691bd025e04c47128129125621247608917200227744aa8caf16f2375413a86e11aca28bc5218ee70db2079c181913b23f2311c5bb88dd1bb608dc6e0828d123e3e5c8c88fcb155239d44998bb720ce34fc8dc918d21f627945cb8d6313f63b7c7bb900921ae2b6416f8eeb1fa2461c6e490bd243e483c6268eb71e5a232a98ccd610db14d1602290a91f9e086c2db93449bab1b64371903710b63bb45bc88491d82245c8008ee71e7646f409a89dd1baa1b0498c88cb2252467c8138dfd1d9e1b0409a93190db628bc48b89dd026604a40978197026224ac7128ded22fa43ec4f98d63233a3eb45358e2512562b6436086e1260a2aa46fc4dd586062de43708d651486255436c8d6113e646f4094892b122e3bb479d86e3026604bc0988e2515b229ac6ea9129126628bc4ee88491d823b9c6fe8bb7233a4d047bb9001195e43ec6b18edb21ae319c29e917515523bac8c38abb217a32e465f88cb183a37148a28fff06961ae435f8f2d187632cc81490bb07123fca6ead1bd025224ac4248ec1122e40044ee8caf02661b6481b885b16f21b846b28a431dce1b6c46492692142387c8cf8cbb204e32e47cb89e5157636a479590bd2686476478191871db63762776c6dd1dda012413a8f3b1baa156437185d30db218948de81350612433c6e783f10d82380c5e48d0f1fa2079c94250cf8dba37543718f3b237a1b6486786da9b9f373c09781311c4a37dc89d834b0af6427e84f8d9a9ddb1b6437183e51e7637542ac85d30dba18948de81350612433c36d8bc91dda1b049578e031aae457c9274eeda37a1b7418486d91e761b8c6ea90cf0db62f2456c8f9d07ca174c48b88491d82237c805891f0c4a) (ReplayFast.packedGroup 6 0x48848a450a5861a2b2485282ab18b5489e3718ec70d7e1ae42e9869f07ca46cc925863509ca11ac2d392270d1e36d487690650d5e4a7461f52d59ac21b626e8cdd10db61b8c96a895510923b0436e88df20163a4c73d89171f2e2edc48f885b24ea1b6481b8bf31ba21b6c7ce81291256331c465926b13ce4d0c92b8f031d8a43f48ec8a431da23b7c5358abb230e2b646334dd18db240dc46f927510b625544248ec10dba402c7498e7b122e3e5c5db8ec5123e2ffc094812f026224ac4998dd121fa3bf49038ce320224d0c8128e0513cd3bf636e8bff1be63bf2903c6df13e2481a77ece7b11be49d436e88491d82402c48b891f12aa04a449589331ba21b6481b885b1d263e5c5db8f3b15762aa477e88c91c0a279c9a186e314d60f9492b8ed11eee290c4aa88491d821b7446f900b1d2639ec48b8f97176e49d448f8129125624cc6e8885b0db240dc77e8e0513ce4d0c92b8ed11dbe3c0c37183e514d623245548131025e3cec55d8bff19c62b6476a86211eca3c848738047215e497c6338df52052420c88f9227207a34b27bbc6df0c6a489c56c8ed524be18847909028a4af2ffc36c8d6124ad3b5636c83e513ce4d0c81b885b148621243708a2f1aca3b5476d8f7724be31fc6338df51f2a322c8c3525f94863b7c659925f1eee42e47cd91eb17ca419c6f34dfb840e086a77ec6d91dfa2ffc83e86dc9dfb358436f52d58ba634da73dc6dd17fe39ec1a592d50dca37ce182827d1be534de5ff86d9204a1b8c31092e4a5ab1b7496a86db0db239ec1a586e307ca0c145ff8df304fa2f9c33892ef0db21b6c23a852d0d42135493b92d7070a34dc61f4c7f945e1b845218bff18fe1b6296ac6dd060a2ffc73d834b0db24d346b086de98ff4d0c76a8d3918ce32cc8c3902924ae18d491351cda39a38f2909cf150dc13ade4aa8c091c96488461e4e7b89aa39ec36e8bff0db235845f44e7b92aa212476086dd11be402c7498ecb1cf61b6c7ce88cb1d6e484c6fe8bb718fe2ffc53586e3060a2b6455d86d910b640dc6b083e525aa1b7c4f9920125ae304c7078efd269a406c6fd926f0dca2aa41488f571cb2336c8174e7b8dba25545ff86d91cf635845f44e7b8db21b8c3128a6b0dba0c1456c88491d82237c8058e931d962aec5ff885b24ea40dc6b08e7b1a1a0f9482586df13e61b8451783b725ae37f477e81e703ea2edc3728aa91d5231fc90086a12052358c9968b5718120cf40648d291c45319e86b8c67196d334e3508f0719a532de65b932716a92ffe5ff86df1ac21b625ffcbff268a427c73d86daa13f1b8c84f91bd032e2ffc9a29331232e4a5c7ad5331a68a1b645ff909f07e246f40cb81350dca1aac09986c12661427e8de8129213d458e768925ea13f1b8c8de8133213e2ffc9a291bd026a458c5e986a505221b948b88f5aa13f46f484f872d028605048a7509f8db246f409a934517fe0c0c37185d30d4a079c84f90cb069643cc82c90f9067e46648ba8b8b26954666371934523321b92865cabb21961b6437193450dca3d5c6b28aa9237a04d45ff8ad914d61a944aa89dd125621247608e0d196a32bc84f83bb0c5239ec29e8d61203e0f947f188cb13e61ae435f8f5d1d2e2f8c6588c0912663304749912113ca466c814934313f643ec8088cd7243e281c5049051227a4a9c2e284731ebe13c42948d1c97172e2c92e509fa37a04a48de8133213e4b6c5ff86e50ab2427c36e8309268a46f409a86d90dc6437c8b18cff1f0237aa86fd3450db21b945ff86e30ba6437c84f8ad91eae2aa41a586dd061225546438267230a09d49268e2519094b6e1a590caa13f46f436c934517fe04cc314909f0dba1b8c2e983e525b5427e37286e3213e366c5ea92c89d2f212465886d9233e3a5a5ffcbff026646f25ffcbff025246f25ffc6e3268a2ffc7488bd097ff2f4437186e117fe47d413a8dc10db218948de813b027a3e3c8688e251dd947d69a286d90dc647d449588491d82383465a8bff0dc22f446e08d65148629ac51791bd13ba2aec6978e7717a20c0c3708dc1237a45d41008f8a9cef1b6c4648fd324d2437470f8aab1d26448456c89551cee3b3c5db834b21f6358c76d8cb31a722e5c60492131d6e04bc84d88dca3eb2ffc3708bd10db246f48fa8b9d1b821b740248309037e371c698827503ce3584984920504ca2dfa5ffcbff025246f25ffc6e317a246f45ff834b032e477c78e8bd104fa0c0c8ef8bff237a1b641a5819712aa1b8c31283e51a060bbc5b491691cd63ab46c090bf060609f41778b690db24d1431291bd026a1a84933916f22ea2e1482250bf955642fc29e86d907ca4d1429690a31ffe109c6798eb308fe1a0c80250bf9196216c535934515b242fa78ece772689477e36c89dd268a2ffc8de834b032e255442d8849206e1b7475288df24ea412c6048a2f12563b047068cb5195e3a4c8908bb721f6358c5cb86e317a2477c0c6830905de0d141a1862514d61b8413e81e71bae2da478e8d81244a0cfc9568aab0dc20d2c56c8df0a55b499c6e14bff97a22ffc95693450dc629ac13e8f5b19992ffe9a286dd1e1a2f4486591de970b2e149a54bd18dc61b945e98bd1268a1b945ff86e30d421b848de8135231e3ed41a5919919a6416435886af18e93ed63728bff0dc23f8c5e84bd3a37a04d49a285dd0db2)))) (q (q (ReplayFast.packedGroup 6 0x387c82a8f699ed2461a7cfc6d91f3e358436f4f9f94d62b644248ec1175e376c749885b0db240dc9818dfd1d9625545db8ecd11ba49d43708d65145e40245218abb17fe079c90e8aa91f3e1b8c26a86d91d4a305436d830317fe07d47df8f1b0bce1b8435082f71aae4ccc8128d4d243a1894604900d22d23fa42c68591239130264aa88491d822ebc6ed8e9310b61b6481b93031bfa2edc3718a6b1d4a27cc5178ecb1d9a48046b18c1511962ffc90e8aa915b223743708abb125630247f6932d251a37d47b889fa9f3f498487e8fed1ac634e49968edb23d2461c5648acb05a6198c7cf8df510b61b6481b88492606237493a9261122e1b8c1f2853d1fb6312480786251a0641548d688cb197e3ffc4958f2d22f6420a7b4c9e724ad305626a8d4d0d422ffc0fa830320121b642969145182a3ffc6794c15a1fe305478d8f071ed20b7c1bc905c9d4b358436c5261922e1b6481b885b109249845c74baf97fe2ebc1a58ea51be61b92752c6d91d4a358436f4ea5a01214f45d7834b10923b0436c903710b63a947498ecb12aa28bc3708a4315762ffc0f3830d0dc61e1435c86bf267e0f9456c907d155207d453586db11922f9c8d191cf1bfa2edc7668e3d214243f47f68d631dbe34e46598ac915963e7c3318fdb19de429c8e94e3d8db60f9429e86a109aa14b423a8e3d25de1a3c93b8d07185e2fc41bf84b11b7a3dac628865b0de23f8431790649fdb3fb45ab4baf97fe2ebc36d921310923b0436c903710b63a947499009175e1b6c4658e971bfa3b2c4aa8bb71d9a2ffc5358ca91f3a14f437083050dc60f9456c8a2f1576482c36f89f32402079c90e81f52036358c55490a71f72482c5ff86df243a28bc4248ec10db240dc42d8ea51d2640245d786db11963a5c6fe8ecb12aa2edc76692011ac641f453586e315b22ffc36f81f50db60bdc6ab84d51e32179c37086a1266645bc6e18305214e2aa44f990090a7a1b641f28955145e2aec96b91d3265a2d5c6048eb709e64d3c8068b6524fd3ee67dc8e4b16ae33649968ac923a645641558389088e411c8dd91c0a4ff49fc661520b9ac21b625d7c6e3175e40248a2853d060a2b644248ec10db240dc42d8ea51d26255451786e115762ffc1f2920b0db20f948a2853d1a6631b431a8ddca4171b7c4f98e0f03ce48740fa8aa9214e29ac67791d324161b6437090091fa61b6429684d50d422ffc0fa81e707ca451429e830505ee4afc6ab8f1b1b8645bc9998cf30d621abc6dd838d06f218247f88e311cf2099466c8fe1018219a48e6520b922e482c48f8f971d8a2edc76b8d63265a2d5c850918d12663ffc4958cf324424b849789020975f2ebc3724cef87120dfc82392df19dd402636e900917fe2fa46b086d8a013402478686c10dc53c3636e90091e1a3cec61e8bff0db21b8c71386df1d8e0a4498f4c3da01230f436086e2987b30f436e8baf97fe48745d786de987b1b7456c8aa90db2402481b88df24ea216c4248f0d17fe29ac61e86d92012149453586e30dba0c1456c8aa9145e1b841f1903711be49d442d88491d82402c7498f0d122e3e5c48f8f3b1d962aec5ff84e320e2125c24a8cf31ede40c435886af25a21b7c4f990a71b1240e436e86e11e260c145de90251bc23c240c992bb1bae08ec5ae4d899192362437186d911e223cc2669123193d36266d48d891bb23b349008b5716c2460a61ec6db1196392c7468f9d1ac237628c1cd63230537664f98a2f0dc23b048058e93122e3e5c48f8ecb14862aec6d48d891d9a48045ab8d631dbe34e49968dd915922b2c8c382d3187a403a968c5390dc60f8c9688635191e34f48014c3da37230f47579221125537861478de0a4ab1b8c31085d324a93786062812f1bc1402636e900917fe2fa46b086d8a013402436e8d5f201248745ff4d5f8dbe2ebe36c8bff0dc60c14176827d05be2ebc6af5009a0121b6c96a834b1cf63cec36e8bff0db22fcc3718ec70ba6188414892e5257d2fce4aa88491d821b7446f900b1d2639ec48b8f97176e247c42d92750db240dc5f990090db63e74465922f13ce4d0c76290fd23b22aa496a834b1e76290c55d8bff0dc228bc6b291351db634e47728a6b24ae461c86b9229155e3c8c55f91a91d1a47c48ac91d3207a48845ee892b1f063fb66b089f2a0132aa436c90091ac21b7a804d2d5069639ec36c8f3b0dc6407c8048d610db1402653586e1145e212436e89551cf63b0446f900b122e247c42d92750db240dc5f98e931f2e2edc4f98b571a72435c76290fd1ac6290c6b28edb20120c340f392d506963cec55d8bff03ea0d0c1a29137214e2b6499691e91fda36dc8e99159230e2f345ed9221201e47148a452d58db24b5436e8c5b0db641f45ff52d59ac21b7a62dc6dd17fe37cc62d8aa925aa1b7418681e715521b6437183e514d637444aa88491d82237c8058e931cf6245c7cb8bb71d8a247c42d9275206e2fcc87e8f3b15762ffc3108ad920fa3c840fa867117ce47dc16c902305e6489c4f9913718264044852914913ce495c8b152d594d625544248ec10dba237c8058e931cf6245c7cb8bb71d8a247c42d92750db240dc5f990fd1e76290c55d8bff0dc228bc6b28d631db62b6496a89f316ae34e46338cb3230e37d4807922f20fa232262dc6d91ac21b7a8a4c8c9122e237c36e922f1c0a) (q (ReplayFast.packedGroup 5 0xbb490e86df0c6a40cc16d4c8f8dc62ebc64786db0db240248a292b910923b048f989171dce40245d78c8f24d23e5c36c903710b6232465d86db1c3e467c6d490011d9a43744aa90a121fa45148f383e50c423c845ff85d325ca3c4c6b28a43236627cc60990111db6354c1a5901ea57346cc36f4d5393e6304c5358bff243a2aa418181e712aa402470f8ad90db240dc42d8baf1092475493d8d53257232e4755892b11ba0cf409480c903724af47dd8b8925d14ae618181e720122aec5ff86d925722ddc94c8e2f237246b44f3900f1e0632cc814837f25bd323e5ff86d90ba6188497283e50d3e0bdc812834b191e1b7c6ab90fea3e740245d784d520b21b6c3718fa188ea135436c8fa10a06451429691e7077618841f291f321860de42258da1247a3c1c75986b90d7e43c47bc8c2d0cd240d282cc69f17fe1b6417b86e30ba618841f28d3725ca40cc82c86351aae1b7a5d7cbaf1dc1415e372827d05da07547898dcb20ae0ca472a8f27016e052c0a48147028a418c69d808f19c23a2c0d283431f212ebe5d786e117fe079c13a8c6d06961b8c789830303ea47546e58e9f187201146fd90a898db1b845d7900918da2ffc36c86e31b96437436d8dff83ea0c0c6ff4c6d8dc22ebc13a900917fe1b6418181f5257231b45ff8baf0dc21b8c26a921d0dca1a848b78c150db531b679d8dcb1b4e31b436d8dff9bfe439c7df4c6d8dc618d41f2853d228a31b46798ddd200e323a6d3c1f506063c4c13a81e71b4e450463491371f16088404c8093012e38640d291890662434a8b7cbff03ea0c0c13a81e705ee37fc16f8d5721ce45bc91c4baf8db22ebc6b086de975f2ffc90e8aa90dca1b845d786e3207207d41818ad925d6079c804853b0db20f8c55d84e321b61b6c46590251f7e065c0c482911926409c6b086d8a04f409c7468e4aa04f409c495833d1f664b8487390531f92336482d8ff1223646fc78b84f3172636546d6502791ba1b6481b884910b6245c8138ec119623a4c7658e971bfa32a453586e11aca28bc5218ded19723b349008d631db632847f68d39265a47a46c28f689927324c24d906e9b0b2b2456582d31b09392e0fa83030dc23c4c36d81e71c96378466c92bb047604c40348e611cba44bc1e9806f1fde49fa6c2cac9159637d43318d84975f1b645d78d610dbd2ebe5d786e5243a2ffa5d7c8491d822ebc6ed8e9310b61b6481b93031bfa3b2c4aa8bb71d9a237493a86e11aca28bc8048a4315762ffc56c8a6b1f3e0d2c97186d924c23e7c1a586d920122ffc181934d1fa549866b086dea5c74b8c930830321fa3fb49a68d631a721b6c4648edb18ce) (ReplayFast.packedGroup 4 0x40944648cb11d261b6481b885b233e412c6fe8ecb12aa2edc766830323aa48745548ad9175e17745358a2f0dc21acc7078abb0dba237c7a68f4f051a408c9768917171e3fb487e8d631dba429c6b086d8a14f27cc8538fcd125638144f39257146e48ec6148c671bea45648d38ef499ff1acc26a8cff19a53f3636e8fcd202d4bb626a92ec976b1b645da8baf9dc22ebc92586e317fe1b640f3830303ea48743728fa106963b1c92a8d57041245027d0cbff24963e8436c8baf20122ffc90e86e503ea409436d914523653e8618181e703ea45041049022a4972ebc36c86e30ba6492c5d78fa11dce0d2c36c86e3203e3cea773c8491d823e8448b8ee720122ebc37185d31a6e49a47cb90010db240dc42d88c919761b6c70f919f1b523b3431083e51e422ffc18192e51e76323c5168a4323ce451486e91b312aa27cc79590a116ae358c76f8d53051a0b62925c6df0af6492a7d0c6d9175e2ffc7d086e5243a1b7c37185d30af6492a7d0cbaf20123e843714c8f991e2ffc5d786d91bfe1b9479d921d0dbe389c82b4dff9dc22ebc6478bff0dc63c4c6e590090db237fc36d90dd21a20d2c92a8da6a1a307d4181827523aa0b748688c39008a35bc1038d829f4313547d090590db5323e3718c8f0dca2ebc5ff86d90ba6188497283e504fa))) (q (q (ReplayFast.packedGroup 3 0x487636c921d1ac21b7a90ecbff243a2ed4371521da43a1b925dacbff176a0d2c0fa90250db63d348a28baf0db23b0487b83e518c13d365ff8bb5069607d45d786d91d8243dc34f85cf0d661b747a6868f09ca18cc1f2927a9d832ffc760921d0dc93b063708bb506962ffc7608dcb1e264342760c8491d822ffc5da834b0dc607d481288c919623a4c76586db243a2aa456c86bf0d7229ac51786e112aa2ebc55d86d910b6467c81b83d107ca412c6fe8bb71d9a47548898e1f18f64acc900838d2176358c67f8b8f1fda30a451b900f0ce20e1482a8cdd11ba4bfc25684b11d0d47564248ec117fe2ed41a586e303ea) (ReplayFast.packedGroup 2 0x3c5481d86e2a62f2dcc1a5921d175e2ffc36e93170dca0c1413e82ed0dc62ffc36c83f119120b7a98bcb7306961b6490e84db175e2ffc3509317060a0a4431e863f209e322495f82df0db63f4423a902d092e43a2816d02d21d12dce371921d0d822ebc5ff86d907e2322426d8b731eca454c36e90dd0db5)) (q (ReplayFast.packedGroup 1 0xb625d7cbaf0dc62dcc79d903b24392dce90e8baf0db22dcc1a593170dc20eec35290eb0dc60fc466285f51ce54c5e36c921d262e349c36d8bff175e) (ReplayFast.packedGroup 0 0xbaf21621b643708baf18362ffc14583470dc618849728ee10606))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8044000002000008000008000000000000880048000000820040010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8044000002000008000008000000000000880048000000820040010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8044000002000008000008000000000000880048000000820040010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 42, 53, 59, 87, 90, 103, 107, 159, 183, 205, 230, 234, 243] 0x8044000002000008000008000000000000880048000000820040010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
