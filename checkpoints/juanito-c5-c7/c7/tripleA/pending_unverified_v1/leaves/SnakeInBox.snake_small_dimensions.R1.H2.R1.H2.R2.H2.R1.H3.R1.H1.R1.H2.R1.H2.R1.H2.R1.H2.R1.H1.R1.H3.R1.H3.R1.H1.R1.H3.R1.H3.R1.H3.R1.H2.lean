import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1ba35469895)) (.fork (leaf 0xde1ac3184b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023f4788e1)) (.fork (leaf 0x11519b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc3785f) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11c808)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x19a32c2684b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x15a2344280d) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x123816)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xe21bc34851) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb21240c809)) (.fork (leaf 0x1822844e821) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x12a22442883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xc6585308)) (leaf 0x1fe3045f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1de39c718a7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x2023e4788e9)) (.fork (leaf 0x1e2304588ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b124a)) (leaf 0x360680c918c31044048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1f23646b899)) (.fork (leaf 0xe21bc3582f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x73)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc74871)) (.fork (leaf 0x1021f43c841) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbfd7823a)) (leaf 0x1f23045c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1ca38c51863)) (.fork (leaf 0x1021e43b875) (leaf 0x130830))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x16a2944a885)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x13225449885) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd7da834e)) (leaf 0x1ae32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1fa3846e85d)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a29451885) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x13222443885) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb215424819) (leaf 0xcd593242)) (leaf 0x1822fc5c841)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x133836))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xb45612c0)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1722844c819) (leaf 0x140850))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xe05b9370)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 4 4 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 11 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 1 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1c436865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x42004)) (.fork (leaf 0x1ba2744a88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c2374688a1)) (.fork (leaf 0xfe1e43b837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1021e438869)) (.fork (leaf 0x1d62b45588b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xd55a3344)) (leaf 0x1ca33462885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e21c436831) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x19e23c2780f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3105209411821441004) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1f23a472869)) (.fork (leaf 0x1fa1f43d875) (leaf 0x10960b264))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16e27c4b817) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xde5b524c)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 10 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 13 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1c236464859)) (.fork (leaf 0x1de1fc3886f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1e234458871)) (.fork (leaf 0x10e21441803) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc2d7e23c)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea394718a5)) (.fork (leaf 0x1f21e43a859) (leaf 0x131832))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1de2c45788f) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1aa2644a885) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xd9dac356)) (leaf 0x1d2344648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xf21d432835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x10613f) (leaf 0xfa1d41e835)) (.fork (leaf 0x1ca2d452885) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x1962ac4788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd0d9a244)) (leaf 0x1822c450841)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1fe2043f87b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xb7567236)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x13a26c4981b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1d21c434829) (leaf 0xe35bf24e)) (leaf 0x1e238468851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 11 7 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 2 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e4788c1)) (.fork (leaf 0x1ba2744d895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbbd70238)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x10a175) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1b634c2d853)) (.fork (leaf 0x15a2ac5182b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1a22c44888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd45a1340)) (leaf 0x1aa32462885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c436869) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0xba1340e80d)) (.fork (leaf 0x1c230450821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14a25446885) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc8589310)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021f43d875) (leaf 0x1328b4))) (.fork (.fork (leaf 0x107147) (leaf 0x119882)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xdd5b324a)) (leaf 0x19a32c4584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 3 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 10 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 0 1 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1be2844f88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23b4688b1)) (.fork (leaf 0x104181) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11e80c)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1f21e43b859) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca12422805) (leaf 0x202384608a1)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a25449885) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd8daa352)) (leaf 0x38c3986b0ce19031c61086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe21a418829)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f23d474879)) (.fork (leaf 0x115189) (leaf 0x124641274))) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xcf597242)) (leaf 0x2023045f841)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x10c611420))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb65652c8)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x13e2744d893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12789e)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(bitC h 63 0 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 11 5 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 1 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1da1c43684d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x43)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x1021fc3c841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11d88a)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x19231444885)) (.fork (leaf 0x1131ab) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x10f1fb)) (.fork (leaf 0x1a626c49883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10c15d) (leaf 0xd65a5348)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c428831) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x13a2540e815)) (.fork (leaf 0x1c62ac51883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x18e23c44887) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xcbd90240)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1fa2043e85d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11a804)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1722644b895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xdf5b736c)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 7 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f236464859)) (.fork (leaf 0x1de1fc37867) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x9211404805)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x14624c42883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xc458123c)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1d239c718c7)) (.fork (leaf 0xfe1f43d83b) (leaf 0x105603404))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1de2bc5388f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x13a25442815) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda19431825) (leaf 0xdb5af24a)) (leaf 0x1d234464849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c237c6785f)) (.fork (leaf 0xfa1d432835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x15a24446885) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd259d244)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb8d6a2d2)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc708c1)) (.fork (leaf 0x1b62744d81b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1288a0)) (leaf 0x1ae34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 9 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ea35469895)) (.fork (leaf 0xf61ac3182b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023f4708c1)) (.fork (leaf 0x1422744d88d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbad6e238)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x105175) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15a2744680d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd3da0246)) (leaf 0x19a32462885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f636c698cb)) (.fork (leaf 0xe21bc28831) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd212414809)) (.fork (leaf 0x1c230450899) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x12a23444885) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc758730c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1f23c4748e7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x107607262))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1e22c456891) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x115195) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xdcdb224a)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 10 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1c437867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x7f07e)) (.fork (leaf 0x14227c4d88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1021e438841) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc0d7a2f2)) (leaf 0x1f23045c899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ce38c51863)) (.fork (leaf 0x1f21e43b875) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1722dc4c897)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x13a25449885) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xd85a9350)) (leaf 0x1ce32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1422741081d)) (.fork (leaf 0x16a29451885) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19226444885) (leaf 0x13a844))) (.fork (.fork (leaf 0xf216424819) (leaf 0xce595242)) (leaf 0x1822fc58841)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1fa1f43685d) (leaf 0x10be10266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb55632c4)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x17226444819) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe0dba372)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 11 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 1 4 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 76 [68, 92, 12] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1c43684d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x5b036)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1021fc3e841) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbdd742e6)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x400708de1b034050060)) (.fork (leaf 0xf21dc2b837) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1021fc3886f)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1a625c49883) (leaf 0x13c848))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xd5da4346)) (leaf 0x1aa31442845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e220438869) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x420740c815)) (.fork (leaf 0x1c629c51883) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xcad8e240)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1f23c474869)) (.fork (leaf 0x1021f43a85d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x16e25c43817) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdedb636a)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 7 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 13 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1f23846c859)) (.fork (leaf 0x1de1c43782f) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10a20c02803)) (.fork (leaf 0x1c22844f89d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x14622c42883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc3d8023c)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3a4738e3)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x104e02262))) (.fork (.fork (leaf 0xca15422805) (leaf 0x2023fc608bf)) (.fork (leaf 0x17e2bc5588f) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16a2744a885) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12589a)) (leaf 0x1d2344648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1ea1e43a835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x820fc1e83b)) (.fork (leaf 0x16e29c51887) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1f23a45c879)) (.fork (leaf 0x15a23445885) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xd1d9c244)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1fe2043f877) (leaf 0x10de14426))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023fc788e1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142854))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0xe45c124e)) (leaf 0x1151d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 9 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 14 7 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1b235c69897)) (.fork (leaf 0xe21b43584d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e4708c1)) (.fork (leaf 0x1422744a81d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbc571238)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c23746c8d1)) (.fork (leaf 0xfe1e43b867) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1ce38c33863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1a626c4a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd4da2342)) (leaf 0x19231442845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1021c436851) (leaf 0xf35df258))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23dc5b877)) (.fork (leaf 0x18a2944a885) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x120890)) (leaf 0x1fe3045f89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1fa2043e87b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb212423845) (leaf 0xb0d5a2b2)) (leaf 0x1131b1))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x16e25c49887) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12681c)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 3 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 10 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1c43784f) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1be27c4d88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23a4688b1)) (.fork (leaf 0x12621c42883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xc1d7c23c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1d2394718a5)) (.fork (leaf 0x1f22043c875) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x16a2744c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xd95ab354)) (leaf 0x1a2324638c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c237c6d85f)) (.fork (leaf 0xfa1e43a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2b452885) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1f23d46c879)) (.fork (leaf 0x15623c45883) (leaf 0x124e42482))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x122894)) (leaf 0x1822e458841)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1021fc3d877) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x11b806)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x13a26c4988b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xe25bd24e)) (leaf 0x1c234464891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 11 6 (by decide))⟩,(up h 100 [99, 98, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1f23846c8d7)) (.fork (leaf 0xfe1c43786b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x64048)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x114a27)) (.fork (leaf 0x2022043f871) (leaf 0x11562326a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbed7623a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x15a29446885)) (.fork (leaf 0x1da2c4568ab) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1141fb)) (.fork (leaf 0x1a62cc49883) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd75a7248)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x1c23746689d)) (.fork (leaf 0x1e21c428831) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x14226410819)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc748b9)) (.fork (leaf 0x14e25c47887) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x121892)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1131e9)) (.fork (leaf 0xfa1d43685d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb3d60234)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1b22844c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xdfdb836e)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 4 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 1 1 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021c43786d) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x9a11406805)) (.fork (leaf 0x1c22844e891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14621441803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc4d82302)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1aa2d44a885) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xea19431825) (leaf 0xdbdb024a)) (leaf 0x3a06c0d019231844048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1ea1f43a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x19231c24847)) (.fork (leaf 0x1ce2dc53827) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a27446885) (leaf 0x13b846))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xd2d9e244)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x10f617268))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb9d6c2d6)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023f47c8e1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xe5dc4250)) (leaf 0x10d1d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 12 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1ea354698c5)) (.fork (leaf 0xde1ac3182b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023f4788c1)) (.fork (leaf 0x1422744d895) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3b46686d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x11c888)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x103175) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xe21b42884d)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128649490))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x123896)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e21c437869) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844e821) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x18a25442883) (leaf 0x11d633270))) (.fork (.fork (leaf 0xba15429815) (leaf 0xc6d8630a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023f47c8f5)) (.fork (leaf 0x1822c456831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x114195) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xdc5b1360)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 12 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1f23646b859)) (.fork (leaf 0x1de1c43786b) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xf3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc58871)) (.fork (leaf 0x1021f438841) (leaf 0x11662526c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc057923a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1d639c71863)) (.fork (leaf 0xf21dc3a869) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1722d44c895)) (.fork (leaf 0x1da2c45688d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x16a2644a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xd85a9248)) (leaf 0x1ce32463887))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x820f41081d)) (.fork (leaf 0x15a29451825) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23dc5c879)) (.fork (leaf 0x19222443885) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcdd94242)) (leaf 0x1822fc588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb4d622c2)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1b22844c819) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xe0dba24c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 4 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 1 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1be35c69897)) (.fork (leaf 0xe21b43284d) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x4e01c)) (.fork (leaf 0x13a2544681d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1021fc3e871) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbd5732e4)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xf21dc33837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1021f43886d)) (.fork (leaf 0x1d62b45582b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1a626c4b893) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xd5da4246)) (leaf 0x19a31442845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021c434851) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1a624c29813)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1181f7)) (.fork (leaf 0x3105208c11021441004) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xca58d240)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xdedb624c)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1f23846c899)) (.fork (leaf 0x1de1c43784f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1201c02803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x12622c42883) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xc357f2fc)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1f22043c859) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x2023e4608b9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12581a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x10ca17) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1ca2d452825) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23a46c879)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x125e44486))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd159b244)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xb7d68236)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1762744d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xe3dc024e)) (leaf 0x3a03c0688ce19832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 9 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 14 6 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1c43686b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e478881)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1c237c688a1)) (.fork (leaf 0x10c175) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1ca38c32863)) (.fork (leaf 0x1762b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1a625c4a893) (leaf 0x12964b494))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246)) (leaf 0x1ca32462885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e21c436869) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x12223c0880f)) (.fork (leaf 0x1c629c528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x18a25446885) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x120810)) (leaf 0x1fe3045f8af)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1021f43d85d) (leaf 0x108609264))) (.fork (.fork (leaf 0x10c147) (leaf 0xb0559232)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xdd5b3364)) (leaf 0x1b632c4584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 0 1 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1c437867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b468871)) (.fork (leaf 0x106181) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11e88c)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021e43a859) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x13a2644a885) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd95ab248)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fe3846f8db)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1021c420831)) (.fork (leaf 0x16a2b452825) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x13623c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10c159) (leaf 0x122814)) (leaf 0x1822e4588a1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xb6d662ca)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xe1dbc24e)) (leaf 0x1e2384688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(bitC h 63 0 2 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 1 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 14 2 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1b43284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xc3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x10d1ef)) (.fork (leaf 0x1021fc38841) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbe57523a)) (leaf 0x1f23045c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x13a25446885)) (.fork (leaf 0x1622b4558a5) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x110a1f)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x124898)) (leaf 0x19e32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1e220438831) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x13225c0c817)) (.fork (leaf 0x1c62cc51883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23dc7a879)) (.fork (leaf 0x14e23c43883) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x121812)) (leaf 0x1171bf)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x10e1e9)) (.fork (leaf 0x1fa2043e83d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x11a884)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c4a819) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xdfdb824c)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 4 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x108a0f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11221404805)) (.fork (leaf 0x1c22844e899) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3e47a875)) (.fork (leaf 0x12621441803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x107145) (leaf 0x1c2374688cd)) (.fork (leaf 0x1de2fc5788f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xea19431845) (leaf 0xdb5af35c)) (leaf 0x3a06c0d019231044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe3846f89f)) (.fork (leaf 0xfa1d42a835) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xa213424845)) (.fork (leaf 0x1ce2dc53887) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a27446885) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xd259d338)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1fe2043f83f) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb956b2d4)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023f47c8f1)) (.fork (leaf 0x17626c4981b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xe55c3250)) (leaf 0x3a43c86d0d61a834c61092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 12 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 9 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 2 (by decide))⟩,(low h 105 [106, 107, 109, 97, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd618c2582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e4788e1)) (.fork (leaf 0x13a26c4a88d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbb56f238)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x108175) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15a2ac5188b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x15e23c4580f) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd45a1246)) (leaf 0x19a32462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1f636c6989b)) (.fork (leaf 0x1e21c437831) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11e22c0780b)) (.fork (leaf 0x1c230450891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3e47b877)) (.fork (leaf 0x14a25444885) (leaf 0x11de34466))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc7d8830e)) (leaf 0x1fe3045f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x104a07) (leaf 0x10760740c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x119802)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe3ec778df)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xdcdb2362)) (leaf 0x1b63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1f23846c8d5)) (.fork (leaf 0xe21bc3384f) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x17e2844f88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23b474871)) (.fork (leaf 0x3004004087e0f81e030040) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1f22043c877) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1822e450899)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x16a2744a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xd8daa248)) (leaf 0x19231c43847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1c628c31823)) (.fork (leaf 0x16a2b452885) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1f23d4748b9)) (.fork (leaf 0x3103205409812022443008) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xced96242)) (leaf 0x1822fc50841)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1fa1f43683d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb5d642c6)) (leaf 0x16e2cc49833))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd219424829) (leaf 0x12781e)) (leaf 0x1e2384688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(low h 64 [63, 62, 60, 48, 32, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 1 5 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1ee35c69897)) (.fork (leaf 0x1da1f43886d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x60040)) (.fork (leaf 0x1ba2744681d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1021fc3c871) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11d80a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x400708de1b834050060)) (.fork (leaf 0xfe1dc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x2023fc4087f)) (.fork (leaf 0x10f1ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x10ea1b)) (.fork (leaf 0x1a62cc4b893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10915d) (leaf 0xd65a5246)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1e21c434851) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1322540c815)) (.fork (leaf 0x1c62cc558a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x12e23c44887) (leaf 0x139842))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xcb58f240)) (leaf 0x37c3f8600bf1742b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23a464869)) (.fork (leaf 0x1fa2043e875) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xb355f2bc)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xdf5b724c)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 10 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 7 6 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1f236464899)) (.fork (leaf 0x1de1fc3786b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x5209404805)) (.fork (leaf 0x1c23045089f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x11621441803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xc3d802fe)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfe1f43d86b) (leaf 0x105603262))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1c2364688c9)) (.fork (leaf 0x1de2bc5588f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1aa2744a885) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xdadae24a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xfa1d432855) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x16e29c51827) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1f23645c879)) (.fork (leaf 0x19a2b44688b) (leaf 0x126645488))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd1d9c336)) (leaf 0x400608be1782c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1fe2043f86f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb85692d0)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023fc788c1)) (.fork (leaf 0x1762744d81b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d21a424829) (leaf 0x128820)) (leaf 0x1aa34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 12 2 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 9 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1be35c698c7)) (.fork (leaf 0x1da1c43686b) (leaf 0x129822))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4708c1)) (.fork (leaf 0x1422744681d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfe1e43b857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1d638c35863)) (.fork (leaf 0x1762b45582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1a625449883) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xd55a3246)) (leaf 0x1aa33462885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c436831) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x15e23c1780f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3105209411822042804) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc958b240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xb155b2b4)) (leaf 0x1161b1))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16e25c49817) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12689c)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [53, 56, 118] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 7 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1c236464899)) (.fork (leaf 0xfe1c43782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1e23a468871)) (.fork (leaf 0x14621c42883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc257d23c)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1f21e43a869) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1622bc5588f) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16a2644a885) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd9dac248)) (leaf 0x1d2324638c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21d432855) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a29442825) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23d45c879)) (.fork (leaf 0x15626c4788b) (leaf 0x125643274))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd0599244)) (leaf 0x1822e450841)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x11b886)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1762744d893) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xe2dbe24e)) (leaf 0x1c234464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 9 2 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x6604c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1021f43c871) (leaf 0x115623444))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbf57723a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x106a0b) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x19a31446885)) (.fork (leaf 0x1622b45288d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1161fb)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xd7da8248)) (leaf 0x1ae32463887))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3846e89d)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23dc74879)) (.fork (leaf 0x3185309611021c41006) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xccd92242)) (leaf 0x1822fc5c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1161e9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb4561234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1422644a819) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xe05b924c)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 2 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1be36c698cb)) (.fork (leaf 0xe21bc36831) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x11e21c07807)) (.fork (leaf 0x1c23045089d) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x10ea1b) (leaf 0x138840))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xc5d84306)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1de39c718c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x106605408))) (.fork (.fork (leaf 0xce12423807) (leaf 0x2023fc708df)) (.fork (leaf 0x1822c456891) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdbdb035e)) (leaf 0x3a06c0c918c31044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x116a2b)) (.fork (leaf 0xea1942a835) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xe21a428849)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x19a2b446885) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd2d9e33a)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xba56d2d8)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f47c8c1)) (.fork (leaf 0x11419b) (leaf 0x143856))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xe5dc4386)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 15 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dac5b68b6316a62d0c5988b29165603d43038a129da7429484c909b213a428476d9097213e3b4c8518b7916122e4c58f8bad16662e3c5a28b7516aa2d92852d0a5212e2d9a852d0a51db62d5a852d0a1214a2d1a850d09d21422cda84ed09d21362c8284ed099213a2c3a84cd0a921322bd2854caed20d22bba851d0a31735429e85390971db64294850909b213a2ebc5d88b9b213e2e4c7698b7916ce2d5c5a38b3716422c34851cb0114862c0a769cb9b16d6295c5b6509f97362e0452d8b82a14f429c85090a5212e3b6c84d9099172e2e645c08b83213e2c8459b8b4716ae2d9c5bc8b7b16d62d945aa8b4516662c7c7698af5161202bc5804ed395da3b4c577509fa13a42645868b0f16062bd47cf8aeea14f429c84b8edb214a428484d909d213242545be8b7f16d62d9c5ab8b47166a2cdc5948b21161a2c3c5808af700222b6456f50a1a1364284591509b962e41ac58c50a7a12e429c5b4509796b641d45ae50a79db6429c5ac4edb969641b45a650a7a14a429c5a450a5a14a428459c8b3b16522c8c58b8edb1631429e85390a51679429e8539097164d429e853909b1629429e853909f15fd429e85390a315d5429e7628ec315ad429684b90a11649425e84d90971625426e84f909b15f9427e851909f15d1428e7618ec115a9428684b909d1621425e84d909715f5426e84f909b15cd427e7608ebf15a5427684b909915f1425e84d909715c9426e75f8ebd15a1426684b909515c5425e75e8ebb159d425675d8eb9159942468488e80a12739fc848ca211cf942168428d62a11f42146b0508da10a357a845d0851ab942268428d5aa10f3564842ca191aad420e0048a8f001542060048a8d001541fe0048a8b001541f60028a89000d41ee0028a87000d41e60028a85000d41de0048a67001541d60028a53000d41ce0008a51000541c60008a4f000541be0008a4d000541b60008a4b000541ae0008a47000541a60008a3f0005419e5118a1b146141965108a19145d418e50d8a231459418650c8a211455417e478800aa0bb23bc005505b91da002a82cc8eb0015415e474800aa0ab239c005505391ca002a828c8e30015413e470800aa09b230c005504b9182002a824c8bf0015411e45e800aa08b22ec00550439172002a820c8b7001540fe45a800aa07b22c4005503b915e002a81cc8ad001540de455800aa06b22a40055033914e002a818c00b114a0022817c00b11460022816c00b11420022815c847000d40a64228006a04f210c00350259082001a811c83f000d408641e8006a03f20ec003501d902e001a80dc815000d40664098006a02f20440035015901e001a809c80d000d40464058006a01f2024003500d900a001a805c803000d40264008006a00f1ffc00350058ff6001a801c0070ff20012800c0070fee00127ffc7df00053ff63ee80029ff71f6c0014ff98fb2000a7fbc7d700053fd635d80029fe71ae40014ff18d6e000a7f7c6b500053fb635980029fd71ac40014fe98d5e000a7f3c65b00153f9632c800a9fc7195c0054fe18caa002a7efc65300153f76328800a9fb7193c0054fd98c9a002a7ebc64b00153f5631980029fa718c40014fd18c5e000a7e7c62d00053f3631580029f9718a40014fc98c4e000a7e3c62500053f162ce80069f87166c0034fc18b32001a7dfc597000d3ef62ca80069f77164c0034fb98b22001a7dbc58f000d3ed62c680069f67162c0034fb18b12000a7d7c0030b0e00027d6c57100053eae2b780029f5315b40014fa78ad6000a7d2c55d00053e8e2ad80029f4315640014f9f8aae000a7cec40700113e6e20280089f33100c0044f97880200227cac3ff00113e4e1fe80089f230fec0044f8f87f200227c6c3d300113e2e1e880089f130f3c0044f87879a00227c2c3cb00113e0e1e480089f030f1c0044f7f878a00227bec3c300113dee1df80089ef30ef40044f77877600227bac3b900113dce1db80089ee30ed40044f6f876600227b6c0090762002a7b5c009075e002a7b4c009075a002a7b3c0090756002a7b2c37d00093d8e1bd80049ec30de40024f5f86ee00127aec37500093d6e1b980049eb30dc40024f5786de00127aac36d00093d4e1ac80049ea30d5c0024f4f86aa00127a6c35300093d2e1a880049e930d3c0024f47869a00127a2c34b00093d0e1a480049e830d140024f3f8686001279ec34100093cee19f80049e730cf40024f378676001279ac0050672001a799c005066e001a798c005066a001a797c0050666001a796c0050662001a795c005065e001a794c31f00013c9e18e80009e4b0c6c0004f2386320002790c31700013c7e18a80009e3b0c4c0004f1b8622000278cc1ab00013c5e0d480009e2b069c0004f13834a0002788c13f00113c3e09e80089e1b04ec0044f0b82720022784c13700113c1e09a80089e0b04cc0044f0382620022780c11d00013bfe08d80009dfb04640004efb822e000277cc11500013bde08980009deb01c40024ef380de0012778c06d00093bbe03580049ddb01a40024eeb80ca0002774c06300013b9e03080009dcb017c0004ee3800201740014ee1808e000276fc04500013b7602180009db701040004ed9807e000276bc03d00013b5601d80009da7009c0004ed1804a0002767c02300013b3601080009d97007c0004ec9803a) (ReplayFast.packedGroup 6 0x6c48bf516f944a27a4413916ea03f240c20c8a1ea2ff0fac8bf8a25203e26248bc9067142a461c36a918d144a27a449c8a15128a418c8098985207e41148be89dca027289450a9013201e1c2c82589dca31b2854512901f131245fc8bc9067210227a449c8945104e261446488c5143a463401b8186a31b28944f48939006e061478191898292051c8328a1123123e3c22f8327065a287c2bf890110b6462e3c787cca313119c207840d0816287c42d89b4a0373e4c7cc8466a30f28944f48939142a2514388870f209619f482289dd031a261480c866b2306418c80386f4a2f328944f48939142a251483b86d322f21c443878fd72306461c0c68187146e052450886f50b7a418c80c9013203600dc01c89dd130a287486288d308ce11848c487ef143e1e143e0518787ea0fcc4c28a1d202620a4831501fa2fe28944f48939142a25144f089e3203e287c8c390670da645e4388870f1fae40648c1918b07ea0fcc4c2882d1439462e0c68187146e284437a85bd10d6418a8c4ca830826431423051879212244c1f5918588ce2a0c230501f942a25144f4901f127224044df51839f661bd280fc939142a407c431917d2096419c3698fd70e1e1bd480c91819f66418a8bfca2513d224e450a8945130e278c483904f121a0fac23384611506287c42d89bea2fb2854388870b0daa401680c9062a2eb45cc51289e9127228544a2897f130245d40d88a2513d228544a289e3200a27828bdc86b20c5401655c8a1d006e2ae450e83f7207e403c50a8945030a061c781917920ce420c483890d11b2119c46d8f750a7e41943fe816b104e21ac80286d50e2145e650a86d30cee1c428baca15128a24e44f4897f13022ae450e898922ea0d9c1fb803722f209dc0938185142619ac413881d20c61b542d386f4a2f303240d8917783be06128baca151056208483186d50b8e1c3a8b9ca2513d224e450a894504fa14944bf89811572287451289e9142a251441a8833104e20748b989e110d6418c36a870f0b9e00dc0655173942a262483186d50e1e173c01b80caa2e301fc509516fa0c645b6435916b931227828b4c7210e2e285c1278a14a2cf093c13290e2a2cb1a1c3489066a2c70a4453a828ea2c321ac4278898a2bf25344a38a15093a28928aec391071a224c8adc7e5143d456603f81e4a2af160c50f51558cd2197c8335153927226ea8a8c02f010a03228a7c46d08ea26ea8a6c63f1426015403e8104a29728944c389ed13c6413c4dd5149906a20cc41680c9228f00dc50e51458f420b0450e51438a1a28928a0d08120c944fe2858a24a27b285c0948772a2771dcc50b513992fe2b044be513785b2287289aca1703620a5a899ceb71d8d44c675a8ec6a18343046ef512fa1823772896d0c11bb544ae8608dd8a17f42fc64f5129a17e3272893d0bf1935449685f8c98a24742fc64b5121a17e3252853d0a7186542be8578c1aa23f42bc60c511da15e305a88dd0af182944668578c12a15742ac5f95117a1562fc288ad0ab17dd444e8558beca22342ac5f550a5a14a2f82887d0a517bd42868508bc2a21b42845e0509da13a2e32885d09d171542f685e8b70a21342f45b75097a12e2d82883d09716bd3b6e76d8b50a20b3b6c5a75099a1322d0285bd0b7165d440e85b8b2ca137426c58e5101a1362c6a854d0a915e543fe8548af0a12b425457050fda12a2b7a87dceb9159543e65118994a1ef288c4a850059436288c80250f594361ea2879ca19058d43c650c82c4a1df286415c50ed94320ada875d0091096418a874c893112a402455e9062a1cf275c21284990a194396508801314660052871c77b142d438600d8a10a1bf082c50a50dd849e082a86dca211276120286cc72321af24e44bc50d58e3a434e4a2897aa1a3285c1238294a19f027c03f835d019d433615082cea197217c4da50c9927224ec0f550c7931626da862c42308564192861c07f03d543066ea90731bad42fe648907119253b4e65881c5196542968508bc7214a3b4a85cc0a10146285483085d720f2418a850d09d214242e2852d0a1214a2e5284ed0bd213a2dca850d09d21422dda85ecb6b16da42ee0418a130b72021c50850b997222e9c5d4909f1715427684e909716c5427684e8edb16a5427684c909d1685426685b9099166142de5948b2b216342c42c28a12a163015c2c08a10a14f42bc8538c1ca15f303c83b8c10a14f429c85290a118162fdc85a90af17562e4c5ca8b8116ea02b45b550afa156429c84c909d1db6428484b8c0b216a30345f990b317be2f148578b31168642c45a98b6316ed42d65fc8bf714ba2e6a859cbf917ee2f345328bcea163426484e8edb212e2fe45fb8bc5178e2ecc5da8ba7172242bc5988b4316a62d8c5b98b6b16da03b43018a12a15f2ed45d98bf917ee2ca459580ef0c0a284a853d0ab214e2fd2855cbe720de2fa2853d0a7214242945f18be5179a2f3c8558b75172a3b4c5e290ad976629845da4ed39da62eaa855cbcf179a2dac52c8b6ca14b42848528b7aa143428484b8b64a143428476d8b54a14342748508b44a14f4264853509da13242745995099a132426c58f5099a13242a484a8b0916162c045818af315be2b6451d8adaa14f429c84e90a1214a425c76d8bcb1da62eac5e48bb517662ccc5a28b5516ca2dec5ca8b7516ee)) (q (ReplayFast.packedGroup 6 0x44345da8bb3221e2f345308bcea63732840da8ca2a6334c6450b8d3104ae34ba98ccd3124f634ba98bcdf520f237da98ad315143e216c70f5315a62a284c70f838f1c394c5670f88671c394c4e722907f1c8d4c4672b92d11ca94c3e72e90831cbd4c3674d925b1d314c2e741893b1d094c26745915f1d194c1e0dc81eaa60b41948e983d908c14c0e2d09062a603474c8a14fa39f523e8c51452ffa2be251489f52fd82d2057c51352fb9aca1e1c6b352f99afa35fc3d3879b14514bde49c897ea5eb0064007800d144d4bce0178184a5e3025404d8a26a5df4a4c92852b7929625fa799ca131e6a3ccc7978241256d4bb69418186a5d71c3c50a52e98526285a973d07d20c54b9636b81c914294b8e7548eaca5c31e7c3cb9216a5bf21944db52dd9dea4182967c07f259d4b6e0ac8155144d4b6615f8a26a5af4a0c0c652d582b605ac83252d383ca07bc23d81bd20c14b269648a249efb118c7be845ea5a30fbc46b8a1ca59f00dc06452cd8a9e2842965c255049e095c5128a152593251495f52c7a2be4afa962c955257d4b0e1688a39226d4b0684d90b6a57f278c51252bd9aca1e4c6b352bb8f0a284295cc1b903dd4ade509928720c201ec08552a5a54a4a8295ad28720c2070c11852b3942648f4084808d250d4ac62e385c920c54abe4a289e6a55b0154045923ca557279451252a9838205040f352a7928625fa952ca1f153e1f4a951ca2513be2ac44f252a18f9e287a94fc9df14494a7691e808b142149ee132927aa537118c22f8f951efa419294cc47508da26e294bc7eb11254a5650f8309147a0c3a949c747037228528abc415082e455c3525291942a1c445528708a51f1dec3bf812d05354a3623e84af23194a2e3f18877112d4a2603c81eaa50f03740719060a50b20cc8af897ea50705940ab9064a503287c21f91d31eee0c1293fc1b903d949f612e826d142e49ee3a48a14a4f3024403b80d2a4ef262c4f49152a4eb27ec4c15273940623ec4da527181d203ac830500f912e403c44950ef943a28443c68f4121de436c15d843b090d49be50f83051db20c3a936c15d02c6289a935c7410ef149a650a92510416026c0ae8a26a4cf284c0838a5502114996508855515321542931ca1300aa041a930c7e70fe2497e1828a1ea4bb1884509525b931a130c5125259860e287a92bc10f1425495679b924ca4a718fc509525184122852927c6d10dae08d2926ca1f055e0c12925c391071a224c3f38a1ea4931b043bf5247944a27cc4a2874713c549161508304a487209440d9062a483284c30f8a9b0c3948fe4698978a47b0414509523b943e23cc82d87d2a473199436c86f4a46f28944c5874113da278a91ac2cf143948ce484890720cd48c6449889510b221c4831522f840e2852916c90d1226419a915c5eb0be628a2914cfcf10de28a2913c583244b240435252238fd61fbc22f5221942e283c90fc6c10ee548764498abf1135486e361921987d6061a90bc6bd0d7e28a290ac2550529481e3619206a4270c9c22f5211942a09b48fe520f91ae061a906d1d308cd482e47e86c10d4948260d8920787e2061a902c143029a474a7b8c1871ee20f648325203927227f44bc5201907247fe1b38a1ca3fb081450a51fb93de4352869c9f121a547e65088a3d23ef005c50851f5927247ce4329194a3d347a470151e7a3ce39428f8d1e91c0947be8f48e06a3db479c72951eb9426213c2fa861ca3d337fc83d8e00a3cf39348408e4ea0271a3480951e5831e29a40c4519da33a385a8f1d19d1c3147868ce8e1aa3bf39b42188e6ea3bb27fc8ec8978a3b7117c2318f6f23a5476649c893b03c9475e50986190c3a40347da9062a3ab41fc1e051d3884a107483251d18e821dea8e7c5a70b76418a8e6c20d1429472e38e8723233e28528e4c6a50d5a415480951c788da07928e2c7f10fd60b5c50e5199944a141c8cc842520c9470e46b8188a383285c31c8772a37f11a45348462a37b285c31f8a0d0ee546ee50e83ed064e46e616a8a1ca36f18fc506885d236b1f9444951b385a628728d8c36106b641828d7c73d0ef546b646a8188a35744e44bc90411196419a8d4c5131449469e50b89f3234b1d1c3bd51a3944a3d0c7a3850aa1af27fc86b51a1909a215c831519f837207ba8cece1320fa38528bcca130c92191406791790215466e12c829aa333141c7ca850aa32f216c8cac9011369464e43a9062a323050c0ab818e9fe328944f189e11fe23ffc514518f93c22892809c68520cd46364be8ac512f1461e0278049144d46264f8883312fd45d651289dd204a278a8b9c255049e29d412b916922e645d28bbc185030e3c0c8c1cf8720c945be40e916ea2f33d3c7aa9060a2e745cc0d88a2513d224e450a894522f225fc4c0881d22de40e48c15179944a27a449c8a15128a45e44658985105a20748b78a1d230619cc8bfc3f322fd45e683f8a2513d224e450a894522f2261446888cf207245dc50e9183006e28940c281871e063e1c86289dd13c64094438918920c5460e50a86d523061c3a8bcca25127228544a2882d103a45bc50e86d507d21c3c8c1867322ff00dc0c25177927223444679037206625cc2338461143a2a0c1968a1f10b6224c3e690b1136a13942c1857f14262844096803322ee04128bad16904ae093c12a917322ea) (q (ReplayFast.packedGroup 6 0x4476601911ca237300488e530fa61e446a88ccbfd223544168829118a61f44145ff511797ba445a9bdcbdb222d44565ec9114a2272f5c88a530ba616444a888cbd3222544168829110a6172f54882d105176d428e8828bbaa13b4274851510ba216428a882d10517394dce5d09105a20a2e12960d105171142a685492c0a2633ac489853099d6644c287fcac721fd4dc656490fea12342449b85093a1264c22848d09126e5424e849930aa6ff4dfc9bd5313a6264c3a9bfd37f26f94c4e9899310a6ff4dfc8f65313a626479a9bfce4326fd4c4e7209312a70b4e149c05387a70e4e0a98bd31726294e169c291e0a70f4e1c8f15317a62e46729c2d3851c214e1e9c38e0ea62f4c5c7065385a70a47ba9c3d38723e14c5e98b91e8a70b37cc9c253879be24e1a98bcdef262d421e6a19086a71b4e349bb538fa71e4e229c8d39127154e8e9d1939ea74b4e9498c539da73a342c9d053a799ca4e9a85fd0bf26f144a68949398a24f449c9cd5125a24a4eb2891d123275d4c6e98d8c7b224144665fd9118a2232f448885099a13242f2882d1052211426684c9096a20b44148835099a1323b6a882d105167e440c5829100a1ff43fc87d8adca2673abc8998eab1d523a9c8988eb3152e3ac28bcc63f22f14a3e9479404a6774cec509535783e64d5a940c44525014d76336935ca46345849184f719ee2063a94ec58325394cde11d9336a69b16b49a6533584aa4cd2a2cd26b142d4a36968928ca35f46bc50b50e7a4fa439aa2bd0bb0b7d515685d85c0a8a742c402c4fa3a5a223628a6c64922993fb67f68fa2a12b425450950fda1fa284a877cf7721dd47e68fc90e0a8a341f41bf544fa0ea01caa26d0730641512e8418408a893141c51254478ef2285aa22c77d142d510e3bb8a16a8831dd450b543f8616287aa1ec2d1143950ee4ee8a24a873276c5125437802a2842a1ac70b142950ce3848a14a8631c4c50a542f8e222852a16c70d142950ae30d8a12a85341cc3f05427a0d615caa12c7d1143d508e83e8848a84341dc32e541fa0ea167a85cc0932171507683d8818a8371efc50e5419a0d2157aa0bd06f023d50562848a24a827141451254118a1e2892a07c7c31439503683f88b2a817154450850f7a2be43da836d06d00cd50261488a16a80f0a6450b5405852e285aa01c28f142d500614a8a16a7ff187450953fd8c32284a9fdc55514214fe62a98a10a7ef042c50953f5821a284a9f9c309143d4fc683c8346a7df0c3c50f53ed861a287a9f5c10714254fa60098a10a7cf1f0450e53e58f7a28729f1c7bb14394ef682c93bca7c3284c42f863f0c3d4f7e0df86e314294f7642f90b711254f6e4db89c711394f661938a1ca7af285c50693d2a7ab284c1c69266a7a7285c31f8778a7a342c42bd86a3142626d403f838f24794f3e3e68a1ea79b1fac49953cb93fa24e44da53c9943e0c1c182832921494f1e048809f20c14f1683c8806a78728741b290cd864e00c486653c1931628927aecf551eba4a529dfc917122a28a29ded04b26654eee1f58184a77342041ea53b7927627f486553b5a1020f6424b83d4a0e341c40d653b39402432a9d8d0b10afe0c12854d0a9160d4c6e98d8ca4a75f4c6c65353ada63632a29d5ccfb19fd4ea667d8d00a74f33ec67e53a59a4234929d1cd211a4d4e866908d22a6334c6469a539fa63234da9ced3191a654c5e98b8df8a62b4c547105313a6263922988d3111cb14c3e9878e60a6174c2c7435309a6123a3a986d30d1d394e6e98d8caaa7334c6c656539799f6340a9caccfb1a094e4e67d8d06a7233484694538f9a4234aa9c6cd211a594e2e98c8d38a7134c6469d5387a62e37ea9c2d3171bf94e0e98a8e22a7034c54712537fa626392a9bed3111cb54dee9878e62a6f34c6c6575377a63234f29bad30d1d3d42be8578c2ea6e74c2c7445371a6123a429b7d0af1861429e8538c48a6db1b04361845ea6d71a4c3449066a6d305040a49064a6cf117c23383231e32289a9b2cf531e8e033a9b1c8330e3a25fa9b0c437087241929afcf55074641829aec78b11ee22ca9adc5350a5e28a29acc03700721eea9abc09f03f24d569438234a6a7034c0f9818ea6a311f42368978a69f284c1c280e302154d3685d85b501924d2e0178a10a66327ac9985349811a07aa9a3c6710cca419a9a2c07d01914d0e0938667142200cc03e80c8a53b284c858857f25394d064a28a24a67f022483050dda1ba285299ec21703d94cee44b86190c3a409c8e75339830a05248bb5337849e0a5a99ac24f04ae289450a894513c14cce7ee9066a66321ac44b532fa0b2419a996c4b914494cae093932980fe0322993d1c71e0e07aa992d0b10d494c8e03d9060a4c31f9c93093218542287a98fc5ef0bea418a98ec25b0ea62852887ca1f07064a54852c2dd05ca289a87ecf591eca043284acf551ec2043285ac12d0c86284a855c24b2441426e34286aaa16f18fc321828ea16726fc4da898d09d5428e8518ba2a14f429c857d0af2166427485e90971db6426485b909b21522c1c58090ab180e2fdc88580b1170142ce85990a12156301c85a8ba2a16742ac6049117180e42cc5ed50a3a146427c8858ba4a147428c8548b07213642dc84c8edb212e42f484f8b86a15342a484a90fb15922b1c87e8ad9146a2b6a855d0ab214a) (ReplayFast.packedGroup 6 0x28743f794e4aa734a4c13290deaa6f474c8629246aa6b0a7c8ea55338362148c14d5531865648c281dd03b12f154be14e93f0a5874b0c50e552d864e1192a95c93d10aa1e3c9e25529a2f63f5aa93ca130af654962d593fcaa4745ec44c5521a3723d1491a551f87da10548ad8a1caa3b289493e9448aa3740648745519a4fa2892a8bcc6126d6317aa8ac57722ca1a9aa89d4a52951544650e832724694bb651b814d25d9543e2d085b122f53bb650a84bd037249fc0f7847908f64a0c8e690df1dda3d4c830550d8072061aa85c039028205249418f70aa130a2489d5507960200e458155059cde431473654f99b5a36aca7c87c51451540e96888d3030a00dc50e5501986e059c61a54c588ee531296cc2bd25b145ee438917aa45b41dc91654ff817e07baa7ecf8320c952f6355909b297953ee5da80e5176553e66d687c91b5553de6bf82c11af953d6806906329e73edc7dc9420a9e349447c591cc9faf226455d8894a48b491450f52338cc219b49194fdb9fb63f5ca1750059f764012a77cfdf286953b694191fca9d7251497554e99fb21a34a6f54e783de06347859182a9cb28742b294e38f0a4f8aa6fc8c929bd53860dd81eea9bf233c83354dd9fca419a981c5b12605536e99690e2a58b247c96254d9a2ee28dc0c654d79cde48b473654d5886a41c2912c57f244941064bc904112fd534e48089bea9a320dc91f54cfa506437aa66c57f2415532e7a991cca9930f9c1ee9064a98f502c3c9926527f600e491a50a1a142236aa62c2a527e1530e15491d4a5fb36d4a5952dba5b64bf483254c1928223244bd54bf919225244be54bd8d1a419aa5dcdad0f8e36aaa5ccd8f1b165184a5a54b792822612a5acda31b3e36e46da912129674ebc6f48de728c63b6c71c9096a65b1d1c99654b1a5060632a57c033142152b601b83ed030952ae50b8523280552a644a901721d1529e7cb9176a94b488ca51c32d1439528650f885b0fd24f3aa4fcd991b6552766cc8daea75335ac6c05105a20a361a843cd6b1b0d4e269c49086a73b4e74843519da33a4ea2a4dcccd27514e9e8ce93a6a13333349d35381a70232da98dd31b196d47b68f68c64a61f313c6325311a3da31aa9becc4f18d544666128c3aa23b30946205111a2224472985d30b22314e868889118a7374e6c882d10527424e269c491efa3de46768ce91e3a3c64e069c091e7a3ce47b68f6937d26214cee807933aa6fb4df4985930ea6bb23349ae530ba1464c2a99bd337142d42a68549098a8cb42a4a32509da15242729b9d0a926e54e6e854939aa20b42a488253a1a1524e829c4d0a9271147be85491eea33b42a48ce51e3a152478a9c0d0a92701479e85491e6a3db42a48f65311a1524c429bed0a926f94c3e854930ea61742a498552c1a1524b02851d0a92145519e8549466a21742a488554998eba254aa4bc87f0c01525643f85c4a92721fc2b4549190fe1fd2a47c91d11b9523648e8698a9172474366548993362662a43c99b0d2d52161398398a90709cc1b5548184e60b2aa3fc273091551f61d48396a8f70ea4055547988760b22a3bc43b034551d621d8170a8e710ec02d547188760aeaa37c49f090951b624f816ea8d7131c2415469932e246a850c9970f55427684e90a0a6e742745de5467a13a519a885d10b26e551968859464a5834b045dc5099a1322ee2a33d2c1177d4dce9b98bbea8cb42645df50a3a132428a9bad3751d49424673a9090a20739cc848537fa6fe39aa84bd0971cd54e169c29102a8c74e147185109a21238c2860cdbf218142f66df90bca8c336f485e545f9b26369aa2ecd911b4d516e6c98da8a10b42146bd538da10a35e29ccd3991af14e4e9c9938ca6334e4c98c5377a6ee4c6287dccc519b944066638cdea6f7331466f50bf98ea42fa88bcc77217d478663b91e0a14f429c62e510da21a445a850d0a126f54b069608b9ea13342645cf5373a1324dca883cea71d5943fe56c90fea6e32b649b85313a62639a29c3d387220d440e9c38e329db74e1c7165317a62e38aa883d3171c5d426684c8b86a13b426484e52c1a1324b029bace9726e94c3674a930ca12339ec84850939cf2424a9bfce3f26fd425e71e937ea70b37b49c251099bd64e12860cdd3218142f66e890c0a25f373c89751219b9a44ba896cdcb22594ebe6e4912ca257371c89553ad9b8a44aa9cdd39b1b0544168828d6ca73744146b450859aaa42129cccd532109423e6a8908ea6f3353c847508d9a9a4232844cd4b2119422e6a4908aa7434e8484450879a8a4222882d105210d4e868828d46a71b347c9c653199a3a4e329c7cd1b271d4e7e68c938ea723345c9c8538b9a2a4e429d1cd1327454e9668893a2a7134e249d2539d9a1a4e92882d10527394e268828d0ea72733e49c9537799ee4e4a9caccf5272947a66799394a72f33c49cb51f199de4e5a9d4cced27514eae67593a8a3df47bc9d553a799ce4eaa882d105274d47be6749105a20a332a8cecccf220b441465a51e3a20a32e285fcc8d217d478664790bea253322c8945315991244a2893cc87224d4e0e6429126a24b320c8925123990244929c0d38122454c6e63e9122a20b441498d538198fe44168828c62a3cf319c882d105189947b66289105a20a30e2988cc3d220b4414611537da20a309a88fcc05223d)))) (q (q (ReplayFast.packedGroup 6 0x14cc29686230c7a28a2a34c14b0d4a1a9c7f481471422052450a885f136e26244c390c7142e06c49ed90c5277a1fb43f194330d8e1b2c364948728d2246481890810d2a4da47d4840d24ca56ecac981830bae034a7d6ca1d0fca1e14abc889d0faa4f8c31a863d10ee3eb42b18a28abb7285401b83ed2aba061cac194330b9e175c83155d990be289498e81b1126e268412792bf231e285443b886b10e221ec8bd92fd217601fc04295af142218f42bd942b1f8640147f9c5ed2866412c7f995a30cea28a297eca151202287c48291d92192052c0a0814702921b9c50890c50af6564ca968a1d24ca14e47de95a3209650ca93aca1300fe432410a93f6a6bb41fc9ae55b1918a25244c055b9942e06c4adc88fb2b62093c8659403142a284c28d8a25128a01fc799914927ee49d407188d32b7a2872adcca172b6e432c8cb8905049e287c50a95b904fa4bf2adcc1b12906287441693dd24464b44ae7c979155e260aa41c3ed24254bf650b81b12b6e432c47a890511fe465c50f885f049e28544dc94030a36289498e9571131225148b9825304a24bf4a4190bb010a56bc50886350c7a15eca158ed925a2571cae78a1d29be198493295d50a6a14bc438943b113a4efcadc55cf944a287c01b94ad064e052c0a081492b7e56ec15195cf2875571e50a8a25128a25c4a9fd16f1f8654fa76cca25128a260cacc882d111205040a48a1d28764314a96c3ed2a59520e50a8a25128a4bf450f81b12292260c96895c329ce520c8368a271db22874a6f90772b8e21c4aeb8a110cc25752aebc14725e55756508857b2b2650ac9328fc12ba93b6650f8037295a0c9c0a493f3294e1192a41c1b1142a28944a2914913064b44a7395c325fa287c8589483144e012c76c8ed51dae284411881c10386571c43e95d728a21984ae894df1439571e5128a1f28762274add832b0292571c93755d794224524438887d2b265144ae88a1d29be499429c95d5a0c6574e3c493c4aba300dc8d880c8a90742c450a8a25128a45244c195c325a2287c0d880511dca0ca45089209030a032406984651f0e560c781816d029605247a495bb02ea56fca1d94831e7221c41b49593054650acae7d3c5281657367e0917aa5fb287c0d8807f2292260c96895c329ce42fc08880df144e41b6194803520d942fe0268053144d539e50f83232b3a119420f842726d2539cae3cf7703c956de50b81b11d264c247508a13024e500c28d8a25220e4dd4adb8a1519c22514ae395c500fe31e48a4898312fe4b44ae18c4b217d57164c589baa17f285c509812717ee541c5e7909d223e4dbc8538717199201fc91e93f71daa3be40d891491c16500c28d8a252b96399c73b8e351a822e6c684825129f63b4c10a8f330436038c9b981eb03de317cade9113029605040a38149217e28746ca90ef22363084a8290fb1aca30b4614958522064ddc9cc8c47188a314c62d8c5718d231c46369123262a4e0c65d8cc1197a334466c8cd5275647a48f893a5273e4e2c8459379211235bc6ba8d731b16517c6c78da51b3e36ec86095c510b65722ae2ca13024e01fc91e81b1143e370cae29121089a0bcc6f08dab25f9572e713887d1c5157260a38a1121621f943c293cf06060bec0298465144e107c2139368ab8f146c50a8905120228944a28a13024e06c403f9149130625fc96887172b8657165098a1f024e01fc91e805300aa4fdc76a8ef904a2085479980e3144e07acade90ef2b39570e01592092b833b3c06955bf88ca529c9f755bda3624b3a87bc6e521ed56ee4e390c5113a56e61958464ab6f093c50b55b5a6d606e411b53ed9f224fb2ad9d0b10d4956c647d81272766284aad7ca13217602149fe95ad8af62842ad5d17b231d55f642f957cab532584aab55a7942e501c5359400ab4b285c09390d114d6501aad1c8f511fe419aad0c941130555f64c4957cab3f4c7451252e78bae4b9c83055838cfa560aac2d3732226446c6149584ab3b287c19184651e4a4fbaacdd005286556664c1882d295a2872acbc9432341505e1ce9416ab2b36b41738daaa1ef14e4a1054998eb6526487b55938b4a16dc8315591943e55b4aba8a7b24b1563e29c9264ab1b3d34928558b930e419aabdd57b20c5562661b92d51869561e6c58d9f1b7644846f49463212e38e476d8de7275e36d46db8dad1b56366c1738d8520c235fc1618d7ca00b409c8025585987e447461b93a10dee2e0c85455838cee419aac0c785279d55fe3c29358aafb169c2dd956f239d55ee8bd8943231d55e63f2882d112555dea94881d20c555d650f93f324be0a74ab64f1ba4b2497c7708f1b144d55ce83093c7037a4942ab8c98b13714c7e40e8827263d55be40e9522aadb026c04a90a5278d4d8673793611cd955ae9f89060aad306e48648235011249c2ab3ca1320c64c7c2d2925caacb216c50f556384aa2892ab0c82d252d557e213841f20c955760678a4101a5556e04f835b019d556640e897b202e2262aabc9c31131555686d946f0a55554e29c941eaaa306e4864554f8bf217c4831554da09e4b22aa4c5e92a913efea1a8fbf285d552e6b282a31acd55262f68a28aa8f146ca025543a1764ff27dccfb92a8555168139062aa873ecc9755541942a252c80c9434aa7f3eec975553da75e38e46f38edaaa77284c94393f6a9cb) (ReplayFast.packedGroup 6 0x38d450a807f2292382c4308b9b1cee51cc0e082150426070c7d3925718be42c45248c71143e370498a92bd0f1e33049cc93cf294233643f28de123d228746cb939f006e56f4a569379030e3d5c0a581491aea560c6d58c212a0a517c61b94612b0a440c6218c5318ae31a46379123270632ec65f8cd119aa4eac8f893a52716422c8448d731ade363c6c594b4a8e739dc6848ce119923b4c6258bf72a0e2f3c84e911f26de284ca7d93732226446c6168c4718b6429c63c911721f64ddc71a95d7142a01fc5cd81eb03de3cf47bc814b0282541486d8c212206121c2449585185251cca3a947728fa314c6228c5718e631bc98a9383198232f466c8cd523d247c49cf938b26f242248428d771eb60e0c524925720da086c06e80df144e317cae883232abe31a46ca90ef1bc21194891945f1aca0c0420682f1197635c46e193691b5633446c794612756368c9d29587211635ba7adca1510c20e547ad925704623b5ca298ee5030e560c0b690811ed64dac0d0500198f24b44aeb8a11142a312c509807f10c240047d395c911a6231450e90670dca576a7d3ca1300fe08540e292572bb642c45248a1d2b03287c3f29580ab9339dc83a8d0919c233247698bf72a0e2f3c84e911f26de284ca7d93732226446c6168c4718b6429c88b90fb26ee399c71a8a1500fe45247058b9b03d607bc79e8f7902960504a8290db1842440c2449585185251eca3e8c53188a315c6398c6f262a4e0c6608cbd19b233548f491f1273e4e2c9bc9089210a35dcae483831492574492b906d1b2a43bc10d80df28be359462f8a271ae231a41918d8f224637846d18cbb19a24eac9d2908b1ade362c6cf8dbb2182557c2328301081a370cac39368ab9341d450a8a1300fe218450f83951e623d6c92b82311dae572450e955d0b9e029aacac1b125a209441299173142601fc093901f124e240450f83831492495c836821501ba037c51381eb2ba20c8c87784651e4a50fa7ddc8611371412e2bd86a6a51306f4944554d944a261caa654b3a10e36846dd9121275236746db94b2ab7356e48259547942e06c4aa3504bab72412cacc8a25142e569cad2812f10be432c4db95af23b226240a38a110af649049fe8fb52add566650b88fb1202241450f81b12b4e5694a02812f0a36289442f95af2afa24dc8ec89a10282051c0a48a110af649049fe8fb52a4645ec4ab882d25562874862952caafb217cad789b92afa42c42bd8a11028e00bc9f482a1143a20b444c89c313064b44aeb557d90be26e44c493fd27fe3ed4abe956f1422051c0f781b9142a2514aeb92d12b3155beac985b72add412eadc8a171426049cad3559bab660154aa4c667142156e650b95b904aa2892adcca1704aa56e2a9fd16f26d54f6e93885f129af41ec831516fa1024da28ebd1d7200645ba93ac14b028e56b435255b9942e4c74adc927529ae23ec49b89350362217c4db824f130e262450a89451fda04bc09395612b5e28748ec83ed0296051c508857b27b649027f6ca15128a285c0d8885f11f624e449b89351276500c22a95d7142215ec7f690bb00fe50aca9f9549029648cc0f6818d28760714ac1959aaa93575c9ed8a1d0fd64994ae6889ca7b7285401b81872b061a94491943b22f640147e194329fdb28442bd8a15128a23ec49b893523b243240a581c50d4a1a9caed86c512462874a1d887710e221ec8bd959324ca3ef47f69432a9af285c509812700fe432410a93f6a4eb56e450b9275025e049c509885f2b5e47640a38a110af64ff42d2916f04aa28927edc7350d4d57664808905143e0cac8df516f90be24dc98e952312ae09548b75275942e06c4a01851b144a49d44a2824f142949d650b81b12b72500c28d8a25263a49d442f8937126a57644db824f218e261c4c48fad12ce4ccc85d807f01120214ad78a110c6a18f42bd942b29262874a6f8fdb29154cce4b3893523b243240a58147038a2844a17857b208a4ccc3534fad9272285c0d894030a36289442f90c71da634241278ce1142a26dc4c489871d263a84984910726ea4c745fb8e77199224dc49a893b2a0e35045cd8fad217601fc0448079010a56bc5e68a110c6a18f484e857b223e50ac9b7953f21a6312c8539493143a3654a45814b0cc2307c0f6906729ae30ac1098215038a440c6238c5f1766316c63893732b0a47848898c5321f6446c63493771852311462b8c6f2252449c6608cbd19b233548f491f1273e4e2c9bc9089210a35dca2f93db287621dc8bd9005286619e433d9548a7b7382c6708a15136e262473395cb1c6a4f6c488890f209641243f287ef186e50cc6bf8a1f1b8637847dd8d8d20c6368c83d85d30bae42f48308a29170256547d38db926e244848f38de9224a442465d909719a238e49d58edb274a379c84593af1ae636d46c48d9ea91728442bd8a2524ca3f047d3906322f641eca1d92710bfa17fca4586a51fd61b1aa49ca15142e06c401b83ed295a061c0a595830d4a1a9c7f48fab0d8e1b3c3659493290e51a48338fe51fc64994a1993fb1f3e159aa34d03121021a540cf9368aa7f25aca9f4fad942e06c4a01851b144a217c4db8989130e093c98e8939126e24d449d91d921924524954814b028e084c0e28a110af61a943538fe92bb628747d68a1f28d250ec43b887110f645ecac992651f82)) (q (ReplayFast.packedGroup 6 0x53dca9e55c9926225b4449521387d2484a7b5ce6f245a39b2a31cd8f1b4636e489090bd1bd2518ca5c90971ade38e48458edb274a379c9d593af19a236d465d8d9f224636246348d7f1afa1e94a8b4ee591fe568c8b2867f145151ce71a9472a8a7378c3f78de0a78728741f493c2a45b48b48624ed79afe29f46be4f5b9aca0acc6b35085849e50029efccb127be32caa9ecd8528c6366c84b8db72a7951de5da85f7176552d67138e2923170e8c1cf9060a8e7572ca5c51b9970202845c150ed9b5a2a046d5547d90f618d444b5475a2f6225aacad5951f7551c69328fe50d4d528685886a6ab0b4dc429d90fea06f169480695daa003285c0d885252805565650b81270362285c29294029f4f051c0f25581943e15fcac050a19aca1e346b350f58f165032878d43d14f646caaedd17b2486227279acdad1b560bb41708a26a8f70f6c8324fe9806e3fa2823d29f208e463aa42c49524a152068bd929ea8ff42c44308fc29e6f1bc44da52099b0a366aa90c5cf21714efe239952eabab4dc429e90feab8f4a1cab44ff3ab661a947e1c61724793f2e78e8a269fff07bc1188f05033e3eb68a0936aa8673e648325229a47a29840884fcfaabe11a2ab4d25714924fda7e3c5cf20c53fa61b280c8ab330e0c1c49060aac7261cab1548b9ea24182a49c2ab27d156e67d9942c9e4f287419284652abe3c9c7bd91369f773eecadc8861142e524c49a8937291604bc0938a132b3256bc4db91d92192052c0a39275142215ec92093fd0d4e40ac7da95930e6a41747f48fab2ade41ec40e900f1f8e43e4ab488991f6207144a5899d29123f3c8029229291a1d64a34875720ce19d4a19548b9f76569aa49cfbb2b72218450b9493024e284cacc89b4a927285c7dd81b1280d3fb66d682eb1b55475e4e488989f8f28540dc95af21913cfe9e380cea6671d3c4a2942ea56b2e042e78b829db328549e39251093641829edc5f927b53eee50b82551f753f6e0a58147142215ec7ed9240aa9b262c4dc4fbbab7221847dd954d1db24ad499990bb1e7e0214ad78a110af650ac7e38a25136e261c4c48a17025e093c50a8945218e24dc49a931d036218f48eb8fed29262874a45866129bd4cce95a8a1710c2289476c824f142a251449c893b263a07940a38a11136e261c99991d7944a26dc4c389890af6285c1278a15128a4c748eb812f1fda3eb295aca1710c2289476c824f142a251498e812700fe26dc4c4898726663fb47d64ed9926e285c512931d10c2268476c92b521760214508824f25964cd450a89cf1ffe56bc2bd8fcb285640148bd863d1f863fca95ac9a1126e285c512931d11f606c412792b49db3268449b8a17144a4c7403f88fb0362093c95ad2cb266a273c435887125fa45eaabeccbd19a955367dd90cb142e06c45128fbb2a9a04bc09389012afa287aaa6ca172b7221847dd89b9144a262498e824f142a553480f81b1128a55c495a90bb1e7e03fc0428a112b5e23ec480857b0c6a18f450f942b1db24b44ae395d5143a537c330936f24ca50ec44e85350a5e1fbc9df8464abab42ec0428a110af650ac5128037295a54b4193814b028205240e69177218a3e64a1d823110e24f6c93895d5278a1e54a9052b590c226e45128989263a093c50a954d203e06c4ab8825104a645cc4a2914911fe23ec4808983143e4b44aeb8a110af64ad4abe86350c7a482450e94df0cc24dbca1d889d1ff61fbc3db87b508ca4fe448b935aa41306c45128a15128a45244c192d12bae2844ae18861006e52b4aae952d019248240a5814102923e1caaf90c51e6e3d24ac1816d287605d40b9887710e251fca40948528f6564caea90db072607ac79a81c5014e576c2ea93c50f2a46ec878904321ea42847d152b5a5a2575c508857b07060e2495a8a1d29be19849b78899113a18343db87b525994dbe50888712b26499429c95d322f54ad601b92cf295a0d6ca968149256a3e648bb4fbbab723eec509807f142e47640a38a11219224dc49a8127144a4c7443081b126de26841278989130e28544a28fa6a6df285c509807f024e21844db8a131202287c524821524ad3eee509807f142e049c51295b922923eec127898b1312261c50a894512fe260c6258a171426049c5fb9507179e427488f936f29f64dcc889911b185a311c62d92d122e63324769825104a634246708a15214e01fc8a48e0b144a572c7498ea12612441c9ba931d2b7235045cd81b12b86575c71a95951cce31e488b90fb26ee400483f88cb2072233c81b8e77184228746cb8d672b0a30a401b92cf295a0d6caae939918a631140c38f3702824a1c62b950524ae31cc63791032162292498a9383294237046608cbd1bc2336466a91e923e24e7c9c59379211235d46b8945f1b1e368c85e947121b607ac1098c5f256a31a47ab91231b5632ec6dc8cd122424eac6f493a528c6422c84b8d6f1c72362c76d8d9f1bce36d49d75471942a2184243848928e251d4a3d947d21da0e548dc8f351f1a029c37b816ca0034b44aeb8a11144a28544a295cb142601fc7498ea12612441c9ba8861200251cc49088d3125e50ec50e917b259e0d6c83c928724ae42c4524918b143d51ce6848ce119923b4c6258bf72a0e2f3c84e911f26de284ca7d93732226446c6168c4718b6429c63c911721f64ddc73395d71422) (q (ReplayFast.packedGroup 6 0x539ab23ca1500fe407c123869d0372035c93490df29ce059c36e9420a9ab240450f807f1f3e2184123885f247a015450880532c664fdc292851b14d651fc4d389ad1366593481992d1203e2574ae195b705021d843b6871b0e424afc50a94e7207e568c33095b501ae08a493694d5217d56deadb9406ac9b06c4b268901143e3e7c43082472c8e5924b25901f28060a6c419959f07d6520c22f8a1d0fde4f7442686450efe01fc44a86a30d4248f402a8a110aca4f9480a91a12606179c7de93faac9b5924b2382470362500c14d8719049e2852b25d2fd135a20cc4bc52fd83624bf2b24d64900fe591c7cf82471202218450f885f27ee48f4b1980530362240450f901f05363be41f593670056034c7679218ac93591c0d882471f3e01fc4d69403053645244bc871b049e2852b23c901143e3e7c42f89ad10c21494535901f048e01fc9fb923d2c66014c8a489791306457c5578a15049e569c39081b901ae07bc93490df02f6539ab22c18d148a063ab21c7410efd3c6e04d8095278e3d0478d56419dc2289ab1fc51b144a26b4b1ec94526c558be0de962eac774e1c9bf8e3b2b964c5a7cfc1b11f3d49161939245143d58e66b282ab1acd58de0a891d4ab6b4724ada86aca48b01549225635865a224ab19d23d1daa4fda7e7c3251f9d58c60d88f9eac5f0244928562d8e7a1dfab15d0b1247a4914ad656299e924182b13c0c901a63d24b12cef320c14c069808a24ac474dc429b90feaa6b05241f39534a0174fec9668fbd201645eab10d30f2635519e04581e4a13f287c830959905c64fca885d10b213e519ab0fca1105424fa2b0ed25914f64fcab0dd5912ab9585e9fc8fb725993e7e47d8f9eabe319144494f9f9f3e57c412389051066585ca0183eb2c33191498e5617848e57c47cf92fd120a20cca01829b0c8a01fc449931d2bb24b441f1897923ba26840a09537049e2852b0acf7d2866118ab09cecb144d58462318a7f08cd4c76a52845ea5fb1c94a0155ff976a17ec5d94f9fabe2091c29185250a3628944198f9f2c0e268449b95ff142a251486992fd263a1d1ca0352fd942a289497e918f208a21ac8bd95a325621b9497555ff848e57c45128f9f2c0e01fcaff4f9fabe2091c392871d280e093c50a518d82960524932922d2a5a287297eca251f7e56aab03c8332312581c4a28899142a19141279406ac074d6c85893f8ac0f46244e189b8abe323ec03f95f1082e581cb01846d22920fac22f824705363fa450e87ef1202287c1c684eb27ba0874ab4560391f6091cb0395f12c0601fc14d8417135e240450f838d229225e4968845f08ce570c19194a51e3242dcab4923d1df242fab03c5232be3580caf8807f048e581c14d88fb120a23fc4808a1f22924bf41f5845f08ce0cac19183291e324f74ab48ef9231a285412a8f9eac1f560ca174f9f80fe091c5128f9f128a26844c280df2b86289a8c6c24f05354bf603f960711f6240450f890511fe091c14d96032be2093c50a825529062874512894525fa3e7c4d0960b93022ae44bf4f9f944a26e492391d9029248b297ec46725a245248695607ac0657c403f8247050223ec47a890511fe24042928a1f0a3628948a49607142a1d1c869894525a225fc4d0893721924764923918f038a07040a490c510d621c48bd95c3285e119497e958306460ca4ab4822101ae037c7cf560780fe23ec8a4851b144a240450f8525120a57c41409603048e581cb05925b1342262c8c6897f25a2457c4a289c3037222740f890df046e0cac0a492832c1b3e64232560b937224e49835609938625faaffc9392bfd581e49d89b9231a25fc92d898b25a2457c4a289c3113a06e419590df24a208dc23293571f3211fc941560581ba038cae85603848e580c14d95f10e36093c50a54e182825382afcc8ff23921984ad156038a46091cb01829b2bf257c2b01c901143e23ec48295f10ede01fc12382810a4a146c51287210e36452450a8893065657fc4dc95fd24b6262c9688465037207bc11b81491f324a0cb00d3691f06437aaffc93b260d57f64dc95a9130557ee0158a26abf31c6c1278a14abef12840e790deabeb0e3450f559fa4fa567a81dd033207557ce4168a1cabe3091ca558247280e01fcaca925b1372085c86455ef870a0e2c9e355ed83f2061aaf5d051253d57a624990dea94b529444951e7837607a289ac94912f5572685893e8abcf1f8c43b889cab2b285c0d89594abcb15ec33386a4ab2b5654509885f1f765654af28a172bce04bcae495e1226a5774508802f028e4eea89ad5e1142e21c4512851904aa44d2ae4ca1d07e65724aeb8a10ab93284c4da8475025e2874ad7948703ca49d409789b50a4a57248f355e79f76285c29294029fb73f6c509547b87ca51eaaf2d5951426285c7dd81b12002240447d8525120a04bc50f948307d6217c50e9223105a224a96cd2d921e1578e7d9900d2a45578644b8ab71131577e512847123a6450c25184689f6b4ff47da93feabbb284c2bd924127fa409cac955bba7fa4ffc7da902724853e7e8388a26a90f284c2bd85b527f9479e50990cb08ea0d9442f83e9096a25b444995af065a4764864845f08c23c1c7ba8f8f29f954f60e081ecaae728541d1839f2ae553de6c78da3217a572c71a8d8b28e6367c6d68dab1b760bac89090651bd2) (ReplayFast.packedGroup 6 0x5a9c512851b2ca646fc20e9369231a08ec50990b72b5e47628c6c1272c7d5a9e47d96a7024e58faa33c14728cd5a9e49c893b2d4e50ae11d80851f4d5a9e50988fb120a24e449b893b135a26844d781b11202287c47f8a110af608ecb53886b22f621c4aee9593216a18ec31f942b2b2a501c7e08217259646340f656a79426578485a863f2d4d4f768e992830376437ab53c23b266a501ab4dc1b11202287c1958327143a5a6cb538a1527ba1494291851b144a27f4416894525ee4dbc4d69631127624dc90e889d142642d431d863f10d645ecaeb8a110af640dca158fc124ca08ec0a59407267a56529b7c8f511f6240450f8327143a5a9c50a93dd0a4a27f4416851b144a148cb4d832b0362573ca6f95d726de284caa5c1272c7d4dbe508866110be15ec4dc889d13124dba97bc71725ed4f764fe93dc9eb73d6caa58a10ad774e149c394099c72425a9eec8fb0362240450f8327143a0cac41693dd2812284c093963ea813217ca0453dd91f6240450f8327143a20b419581b114ea4f7450981272c7d5ae69dd8f7922ed5ade61b958318695ad6512898b2b555ace33586672d634d2c0c25345805e4d12b57c94913094bce90292f2ad5b138c23a89b8a813224cb5190b528115aa611e968aad4f5a9cb5456ab81be49b2b18c9fd135a224c85a9630ad5306c411d8901143e0c9c50e882d065627f4509885f112642d4b51824f280d5a9e47d89fd024e58fab52c8c92b41551e12c9546ad47217cb50c63f11255a7e42f89b8ad3b31840cf8c5ead37240450f8327143a20b44fe8453065606c4b4d8a1304764f72b4dc8fb13fa049cb1f564983621494b2456999f2a08da997d047265e4a7ab43c7e52d0d5a5e73b91df22055a566bf87a11af95a4e50a86d128615a46a028a6328115a3e0d8829aad1b089c9fb568b849e0a6aa7ec411081653f2b44c93b08da26d2b43c415143d5a169498741046d5a0e39e8741142a1244512511f88260f7c22f5117a7360f5c1ef906523a61034231539b88c2117c20991d2aa0f407c22f551b9f66546c44a55679e12460a8f5d1eb1426564cab3885927f955169ff8fb52a89408e811889cac774b442578978ac8f49f412c9446a83f507cb23963aa9ef507cb2394f6a967591ca0f94b2a8e7507cb239472a973591ca0f94b8a8c7507cb239462ab0f507cb239586a70f507c9c35001a002541c9cd51efa002541c8f751e3a002541c8f150a7a14e445a8f0d0a723c142a6a8390a8a8cb541ca3252c1aa0e4b02851d5072145442ea83910aa623541c8009310a23b400488e530baa0e4c2a84ed09d223d4dcea839372a20b4004a839104a33b4004a83919ca70b507c9c2537fac8e4dfa88cd0012231425eb239096a627591c9895109a83e442276dd41f1db54c5ea0f9316a3db541c80091eca74f4004a8393a6a713541c8009388a703541c8009380ad034004614567fa00230aa857d0af188d59f6509953b250e2184ab48a1f120256028dac85b236959ee39281c503724a4c50a894525624baab3cd15f094e25eab3bc14729595516449900f112e209caa256758cde053c5085673a4fa28943a39167142959c67ca94fcacdf4d3c83052f594220c8c17a82f925e959b60078a26acd728542498f8721bd59a60db86aaaccf091c03f93f6accb1a2c3408a28acc701541c6923cabeb42c42bf95f52479553649c954cacc34b44497931cacbf457c4a29142acbb2844435887126064fec96685e70f1e3ef48bd565b944a2514a1d51839f32460ab2cd5231449595eac98a10acab56045085653884a59461ec8466a84b12dc8325023a0465092a61c4792985527650b812729553f4e80c8fd320c621a451454c387c2530a895d3ad225643b4a4e564f9e0a4192b25c521082a06c4b24c3eb08bd456e1c6915aa9cf42ec858861127d544364c889b6a15b08ec93f50a7a15e312c853509daa0e42745e78bcd215a4432876cdc121da370aa0fce09106a382ab23ce67203e3992857d0af200340045088c21029e307a800cc210cde307a886d3732219428661b86771869552eaa590a114395936331865f03dd4bf623c9534ac7f091cb1f92fd03620a6a97ec2471f3e407cb1f92fd1202287c4d3886129aa5934968959f0362400422f84671066520c191832b1e3228749ee884d10ae191444a824f142a1c64958807f27ee48f477c8055217e28442b285e700564c0c99c9017083a108c95f55c3a09e4a7a97ec2472c7e535497e8f9f135a20cc4bf90412b46570c0d8829aab875354b1f8f9f10c220cc4808a1f048e4bf4b2692d1203e567c0d894832806117c50e832b27ba191403f877f112a51fc91e86a1202e01548d08a110b42563ab1fc07f1f3e407cb2694d50a4a146c5128901135a287c419884d10be2184b1f8a1514d64b44123947f247a0154508824f2b4e1c948c490411286568c8d093030cc214e4a0593fb24ca00e450e8185064e0a8c0a495be9f8742c47e154d5848e3e7c03f94d51202287c430964d25a2407c0d891490536117c195832927ba570c9fb95b7ac663be49b354d59202287c7cf824700fe51fc4d6886113665934968901f0a4a29ac28d8a2510be4fdc91e963300a6015450894d5229256dc4bf90410502457c4a289432b4628548d086610a72591c35681b91fc6437c92880d701ca0284936941f0b52))))) (q (q (q (ReplayFast.packedGroup 6 0x4e549cb945d273e4e2ca309379211235d46b88d8d1b12368c6cf8db91b6a44849d78de72812440c8c081b902ca08dc0c3825f04c600ac5139107084e4dd42308e93219e12b4259956aa3035b448c09430aceb1914324863f0c8e18dcb8988c925a2284c03f89ff232e287cb3a9715136a26ec43088572e2e035cb8c8413081a58a45088a9d0cce1984a6f905d20b61aa4361876304825b7c06f80e5031a07bc02992db25aa4a0c0e2907328622854b6890632db21734a13d427242d58a6509807f00aa5b7ab8cc9ff136a2184b3a807f232e287cb8c86611422454402a802f24aa4a5487080d31ec63bc4b14571993fe26d443089bb1192234c46792d129be5a3c82e8a252e2209047e186a8ae2f284c1209568ae2b59d4509807f143e2414ad186611422454402a802f2bae495487091e501a606bc0d98ef11d9a3d248309599221e03649fa571391a6232446792d1142601fc4ff9197143e20b442689b9136a496c4c49025120a5354ad18a25048255a406f80d701ba5c4cb8890e324fa570454a85171dca25fc330915f1422504c8a892ad1e865662ae0c45f08d25bf40d781b3085a10945139369005657048f2571393fe1fbc44e4ee594265354871807f048255a406e8a25152a145c44e897f0fc61edc3d8915f28263b9485896df2b323d0c7a780ce9dcb568c35695b51fba3f947728a150e065062b88c6c326da5c3e54a8464a043454c81089b4ae1b12448a156dfadbe284ab85d15f095225fab84d36d2e0f4b441f58978ae0b1e14b0b57039fba537ab80cf6907c64e6ab7ec41d2df95bfe0a4814123a64c14b7ec40d237d5bee6ca8ed727515be66db912f225a5bc2b7bc2412a75439650882b521c950de2178a26a30f2854958942ca1cb284c50890e50092013c8c3926d00524792872d3f5142243949f49437005a3b7451356f5a1621a92b79c21522855bc6b4b94531bce5022b77d375220d53be50a894529de53aa78cca1f00a6013450a846527de56747cb926d2672437c9178ec91e3242fab76ca1301160154b6f54b791ea568ca6f94b6ad1b284c120968d03d55bae96883eb12f55ba6a9b8a14adcf1b0ca4156e5883a4ce2b71d12f2812379c896d3af225a43b46d85225828e052c9128a10adc31b0c1f68460adbf4fd452f923cadbb06648a056db928620844bf54eba9d62852b6cc5330a5a485a959ca1304824aca956d2ad14255b5e508814700aa00cc150808b27d156367a7958cad1f568c83389871375487e504921eaa4f284c31c9526aac7558c11d968eadab3bbc83056d3ad661a9ab68d42f203a50c27d0d3e31f42503ab67c85f136d5b364c18aab12f55b2e09781272a895b267c58f87228550ae509863f28555b1e9e391b101955b164f695c4ad8742c402a86a50cda2842b60ca13247a495c1c59286ad7f23ecb1f56bda2be07dca16533d8b4e18fca9150378136027c0488095143e56648878055249a4f1ab33ca13024e599ab18c85f11314dbe42f8a12a16f0c9c1f48468a857217c9fe537fa8c236e48908de91b6a4ebc6f393851b624eb46f2938726fe38d471c5093a7ba119a848ce7721224dd489991071d46477c9868e7121254506a8b969d228158869d293a31a124264abe9620a007424c71b93131ce1581e5c080931705580688d9680ac6f0f7c23896369f77091cad251cb824e04bc9ff569fa78e4942afec2111a1158de1589636aa6b0acc508557d98c21a3c62f5215847648529efd39f271e34248f893df2af950266f493851db65022b24d6491afd5a9e509863b2a4d5a6e4fe969aac931e946be569b91f62414b4d96492d4e54d4afe969f2396217cb1f8a12a39723ec482969b2c925a9ca9a95fd2d3e58fc47d95350a36289429196a71372496c482969b2c9257f4b4f81b1239608ec7dd54919fce537a7fbc7b120863fdc7d187f32922237a85ac81d104e418a8e5ca130c7e472caab90b4a397284c31f95af229142d6509863f1132260c43895dd25a2575c508569f8a460a0c14681271f76284c92d969eabfb23eca9a851b144a148cb5389052d36592441995fd050642d40938a1310be555c8e5897eabfb23eca9a89052d36592441996a70a36289429181b12bfa5804b039556abfb20cc4bf93630e4a57f450a56078c761784509823d2c0d580647d885f2c7e284aaabd5571371460e0a081491f32460cb0051cb9426217ca938a11028e02148e555fd849e08eca03553591f624140d88901143e520c50e882d2a6a23ec0d8969b120a117c1f192d1120246fc7be96a72c92573c4c1915f2bfa400a9eeca15083a4f72801ca15047606e412790dd24a205ec05681eeabfb573c50a898312f206c43908127025e284c42f9487142200bc8c891d3218a41945128f972b5257f494a92cb09d25012a9ac1b12a6a400c5128945142a463611d968aa00754d48af88fb03625a6c482845f07c646fc20e91d320ee568c4a48a1504b24a0c0dd90deaa6b23ec0d8969b120a117c9688901143e520c50e96a72c9220b44c156a791f624140d88901143e5a9c50e94832a5a2a54512969b2c9224e44d789a1135a24dc49d953511fe48b480181272c7d400e1f681b11426400c31d863f006e4ce47ca823b1f75400e512893b0362400c40e8957255659dc8c65003aa462264801942b231b577450856a791f62414b4d89ad0362) (ReplayFast.packedGroup 6 0x5992b9cd31307d6575ab9bd25b04694aee01b92bb14395cd6b9a8a14a57700e401792bb25995cd62eb92eaae6700e49665731a0c24f1c05194eaae5f01fcaae8ef32b795cb650992cf06c200dc03f8f492aba09349a792872b7a3bcc11a572b84925c9ab94c36101120e1ca9755f58af657d2abfc18f2c8a063450e92d1105a55fab93c1b1295559fe04994eaa84b034c7a496d4a64b4c94b605449a892505424b9424a8c74beca314f199e32497a7f9c8611fe55986b308892a15f42bc62d509da13a59fab92cb81170646e4a908a14ae4721bc4398a28ae4319bc0a98a10a8d304a45098641025e285a97ac32925e955be2d2956ea98f531c508533d8b764cf2817d02f28d13bb625d8eecabeb57d450955bb910256eaacdd3132b3556a64e095a8aa731d1ca9c52c592ca4b12b86d70d14495c463609710adcf1b04b735215a42a285ab70c6c12dc1487e90f8a16acc7598c50954c38822530aa4ec24d293941b60d9906cab5f01fcad753bf86be4efa999d3331429576647d95d8aa57209ca9553b5884a4ed2b8ac0892e2958de2099636ac7724ecb1d5547aa8e285ab48d691142d3eee7dd8a16a5fb106c97e55b3a62656caab4d56914255756aea8a10a5cb4b9411b540da81a419ab77d1032ddd5c7e92d89bcadf7366c6ce96fb1b2d5c764a18984ae3740444c0570d84c65c32b8cd41514e650428c9c86d23253b462be93fca5f73d6c97d8a1ea3eb27fc8fa51a9957225fc4a291a8adef5bdc5095615ac2a08c2ad6c07f010a5c5cad68a12ae2f42ec03f942a9db7117c9b68edaa12324ec268925b13754c4e3618edb836e285a9d4ca170c8a478e50b873d288d472642f93f6a8a705f40695101a5a2234ca834ed3a2be3b4a8f0d25b13713b4e92d89c522355a0650b86450e4a44ea79cc7190efd446e512927d227d495650b871922231d1ca234f63943e216cac04ee5a32e287a85cd1a11369570636181b1227555ae65881c5196553560a4847f055a4752b14d70b24a1571e50982412b8d59d6512913f152a504a7a4c0c91e92034ab89c6450c9218fc32386372e26232446988cf25a2284c03f89ff232e287c41696752c5221841c18389137226d4a6a95a3048255a494393652ad62894af395c10d861af43b186a32bae28449ad92652172270c44e87b50f6e4fe285cc07f12fe433c1ae94ef1f7242e4067569f942a06e4b4f55c1a1c6469cb3992932d3e2852ab5ca1300fe0e241209569250e4d9406b80dd01be5354482925b10c24b44b88956b2b82438c54a89cd1dca4d7ca0956298c7e284c03f89ff232e287c3249629048255a2b14c63f1426191432486470c6e59d4b148f6301ee27fc46488cf1d4220b48cb92d111a64444512968f143e42c492a8a1100fe3ccc07180d72b7a365488d878d1e7200e401593f91fca14bc29a86ad242e1b0c8398465217e3c5c2109680a2371914324863f13fe465cb149255142223244678ea1105a191c31b92d111a659d47b19111144a5a3caea8a1f142642c49f7911b08ca56747cb9339005642fc78b968188524da40c6511b8c8a19245fb909d2cfe42bc6258c5b119e2324a8b8c7118f24c5431f8bcf2216444c88d9681188a315c636938319863b4c65e8cdb23c244045cd8a1329f64b049d0911d18a631a48918cbb19ae4e549c989ff2d1e572c4699453232e287c7ad807f1b8618dc32393091d421b0c0d891c90d5a469c69f8d090cfe45947ee8a1519c64e649cf92f9186e46e49d391f128ba4de48f1939d271635d466993a9211236349d58d711b464e9471a8d89217a422c6cf8d6f1b763614a5991211b3637a46db949f275e4eb46f38de51db64c5c71c8e372626424474990cf2cfa5c561b1847327e144465fb909d2cfe42bc6258c5b2a2e31c450f8a1318f24c5402690b124aa28448f08f5b00fe370c5e78b9b26125c44b7a91c90d5a5354ad18d090cfe459469f956b21c657547ee8fe51da60904a7d8f3325f2442c9608c37198255a488993a12222310c88080e301ae4464b408c572b7a57049878c3f18da365454a85172636314c9c18e3508ca3a4c4bf8c69197a06bc8af89d72246336c9718cbb26324dd466b8cd327324e549cb945d273e4e2c9bc90891aea35c46c68d891b46367c85e8dbb22425c540698f3927de5c5c8348ecf1da228a40c493b926d212fc7f694131b6a21e49d78e292de15c5e02990bf1e6a3c8c6da8e27275e5bc2b8aca1f00a642c45088dc3007200ac9fc90bf1e6a1e346da93ef275e3c8c71396f09ec7284c03f96deae1f5c3c22f556bae2249f487154eda9da285279cc0c901a63ce4ab55255942601fc50f915100aa00bc92a929527ea034c7b1956b9e925b52b14c9ff232e287c31f86492c5227fc48289b5110a38a471a8857232e287c4dd96750c8a192431f86470c6e5c4c509807f1b865b7c50886450c922fdc84e967f215e312c62d88cf1192545c63888d318f24c5492d840d082624148f094531cee4b447ad8a1300fe2f3c5cd89ff26123a848588053009a5bd417982ff0d4e1b0c3b886bd0ec636ac809905d22ca4dac69f8d0929be4be4769824129f63ccc83b95d528e23f8c7ee8cc12ad24dcca829065258230dc88080e301ae444c9d09111188656f488c968118ae36549878c3f18da4c6c629938318d232f48918cdb19764c6466b8cd32732)) (q (ReplayFast.packedGroup 6 0x117c23395b72bea528c20e955f143e289477c87851286218481190629df358cc77c93f6aa931194a5194a89df33be49365519942a06349419083030a457c3909251278e575c508934727c216f4a8c53e194221bd47f395f524c9546683e915f2eee16a45099063070a250c9fb96d52ce959ce23e846d0e4259144bf915f2c7646a40ea81e12efa542492880b103095e1ea2c9787288d5916b2291a908da1c840ea81e103c611f4b39925122be582c50e94ad2a1220ccbc65673a4025df441980ceac8b591451291a9142a1c8453881d508f6078cb39977d03f207eca9c93c721ba4f4c9a75673a3522854236872103aa07840f1847d2ce6457c0ff960b143a20cc9009519006e0322a8cc7212a125462b39c1d52352437cb228a25142a1344538847b03c659cc11a93c726ae41f40758a13103a473c9f05673942a20cc9e3907d24021c848a49469016251649959672ac8b46a450a84d114e207540f0847b03c611e428996452a925d940fc972d278e49f48a44f158b521bd293ed07d24fa59ce509881d263e473c9f0527d8e425424a348513024e51648a1882d083a5e4450e572d846e08d4ab396d50a215d9650a872124a25df4b2385e32ec95526b2291a9142a11b439081e308fa457c0ff960b143a20cc900975cac8b46a423681d503c2078c23e882d143a59148a48a1514e61c84a849518ac8b1c8486f97792c8946a6268846d0e4229c40ea81e108f6078c23c847d2352552450e960b22be251451285132e5a1cf493e911b2ce608dc11a965f2602559c78a81971df610b48e188371062033a8e1c72112f258ec8e1818d036600ac513572dae5a11b423e87212a922874b058945144a144c4a5915f2352134453881d503c211ec0f1847922f220c44bc963b21d6597c98095332346438c9898185031a575c05a95671e1a284433382370da21bd4bbb8a13269e4184943944ea1d720c428987212ef206140c695d71d9600e401a8a110cce57d487592cd2ef64fec37a87890f6a287c7e290632b6e213cb5050eb90625ddc2d485bd20c656dc50f87850fca43ac81155b7942655a41c684152b6d45e6236847d0e42552450e960b128a289428991a914e245e4abf86452f1555fe3228255288d45e60f191a90192033cb969549143a1344236872114e207540f0847b08f211f48af894512962894289882d12f258ec4679151006a28448bc97791dfa07f40c697532afe504420e842d2ace4b6cb49979710c25d3c31f80df14255e5eb19863f10be5d3ab49c2312d26173c04980a320c241f483187890b7a4f14430885927ed55fe41685132daa140c233841509ba287c8db93f6a2f3289428980cf0e425e2cb3a93012a6618fcb6a917921c6284c11a93f72ad20244049931322b6287cb49815b2afd5e4e2da93470de95cb6aa48a1d08da1c8423e882d247d59ce512873d24fa446cb6a8234aa9355248d484d10e420784b39972d262652b2b96c72121c606c4a5656738c7e1d8c39e96730c8a5cb2aa4d1a909a21c8453881d503c25524bc997972ef252b2bcbc2370e7a148cbc5579383c211e4bc995672f2e4c4cb225797aa9246a4390877f2b3e29c4a99579592f200dc8d65793aa9246a4268846d0e4229c40ea81e108f6078c23e97930efe4c4c8a4978eaf271c84acf87470e7a08d451285152cbe50544bf96d510665572aa4d1a90e4207840f1913b26264524bc751a98e420784a8491a9143a0fb401b8184af1f58ecbc756d59ec23d3cb6a51a98e4254240f091a9031a20b4b1d51a9905a11b439095092efa51a42688a7103aa078423c847d12f258ec4bf9785119e46a40c2915f2cbe252cba993012ace055c11b86d10e7a50c4aa48fb321d25a1eb439222aa931bd40179548aa33437c0c6915f25a22602a84d46926265422bbec7212ee25df4a8c5791a5065912bc7c03703095e36067925124025c2abc5c77f288e4c4c14d5789942a49b486f922f04be02945135787af0608d2b3fd3c72cfe5cc2bc2c94513e625fabc1c26524fa28543a98a24af0300bc06456c380aa284485895f92d86404c354577f824e44f2bbec72113e65dc43a9826514295deeaeb954925755d4eba992d4aef309ec989967321c55dde2da802f14215dd640f882310425dce9678a1caee351a413f9446aedf28948d0894310e24aaaaa1c71b129625eaad6d369296147d6502885b136d5dae2088413143e5dac50991f51ee60524ad6863f2a8556b653695ad03c950de2169436aed727fc2088149203e01fcbb589b504824762bb6c71b235d5dae209885b143d550e50991f510ca160caa181e8aed30624bb3c1f301a55d7e20983e30292407c227975eaecb4804067576394da07a2bafca1f10b65d7ab2ac02f006e5952bb0c58327f95d7ea5695d72cab595450e54a38fde528ab55c1b9048208d477d96aaaebb00dc0664f4da3a64c047a69414aeb723ec4dd532383724c1c9a49322aeb31684b6b561d943e3e4c7ce961caeaf4e6c8e98a8308cd5d560e081f0aea7420cac15751a2764c4c9dd5749a1625d22ba7c8932d0e4c72ba6ca0522755d2e80f86a69feb3fd4514560fac1e2852ba4c86702024ff2ba3c2391f3608d2ba2c51714495d0e6cb8ed71b295d0636096f4ae7f21344c489b6ae7b284c03f83632ded5cee50992b32b320e2403d95c69f4328747d0940f0f32) (q (ReplayFast.packedGroup 6 0x6e4bddc07f03dd5ee69688464af6f05248ac5441a4f65102bdac1b921855ece7a38f5322be01fcbae80cd143a473cbd8c82d1305532ea6590dea47f20b491f51ef9c6a572cb715623a14e427485792fb2f3255ac6389315198233649b991132c02311462b8c6d270632f466a9395273e4de46ba8c3f18a631a48918cbb19a24e5c9c590891ae23b5c87d9319271a517c50890a927424464987931b29364e948458d6f1b16367c6dd90c12dc6366c6c2908725f24e74b1191eeaf5f51a432290cf2e755eb66c297ab9b365b8abd4c5172ead5b8eadb96e2a2574f748a1549fa93e44aabd3d09d2f3255ac97d95b71886315c6369383197a33548f894652226580461f8c5318d2448c65d8cd127564e448448d711a1253ec9d290a921164e846b791191b164c3c6cf931b1b764264860939d210e366cb71cdb72dc55e960e197a381ba08d2bd0c9ad1f3d4af6858857f2e76287a7add56b2756526c670931b2a02446498750f1a1e22872b32d0130f465992853d0af18f2429a857d09d189642ba97dd2fb143a3d6c95e8a1eabe7407ca4195f2af3f06148c8947aaf3b21c4874526ba4d6285abcdc0390309427684e979997f251a45fb5639a8ca444c88a8bcd29f642a295ed2bd2c722842bcbd01f26394ba68b992e8adf3367c6c28dbb1b364304b7c5693ad2e4dd2abfd01720c55a86bab8a24aef7389c8c98e28a1d731e49c14ed79b1e368c6d28d951dae36228bcccd523e1470e41791b4aa6b1e34a9a527d881610448325765a9465a8a811c57b0cda1a92bb0ca1310ca5d8277ccf6d1ece441c9ba950522053f663528fd90d5156de6f194a31bc159a60cf8236ad97407c4da57938fca28727f1c93b08da26d279bd7211e6e0792a81c7b128395e5650a8dad1b563fb417082ed20ca4bc4a785547a4e24902a45c9fd11395506aa08fbf20c5471638d9784a7db4fb492f552f86c20e24a97503da07a2a74a5e503d8d521a9481e9012a0a326d482889b8a2734c4c34f869b0d425b4a8e7c8d3006e2872b94c47b2e5145c6858857b22e248f29a3c0851f4d3e066c293af1b4236d2924c741249142168428a16a3ff20c48ff528d940a26d2bbbc6c10efd57b605a95eca4035a6c865567394262174bb053e1a7c2284cb398a17024e4802990ca17266e501450a825526422892900d6732e56285a816c4bb046d4f869f096732e56285ab0fd0b10af652bea57961ea7c3217c9f09469205a287cb398a1714e2480429181b1082a5014a418a1d105a5ddc946857b024e4ff2946d673142e0784508802f030a4a3412a8a24aeef59cc50b846d205a287c20a85230362520c50e882d27c251a40f081e308f211f4bbb85bb0b4e16d40c2818f23f24b449468f811e1a25f4512906523a6476c8af84b72822528c8c9889aa40340b450f9673142e078423d81e3240211f423681e308f607845389673142e40b450f93e1268e28548e79139128a289428a82552809473ea3492012626281c91f89791126287449280372bca587cb6b90b12b661bbc9fe5201a8d2049c4169487143a284401982a12c3e47e485893fd0b5a4804bae8a07103a3bc4aa291cf238a41f4a455347a7c251a48168a1f2ce6285c2368a7103c211ec0f1847908fa4d1c29181b12a8e1054a418a25143a27c4416966112f14d1e503934712f25e54a815347a8d2049c416881d1066287441a975d268e4f1c83e91ceaf2b48fc4bc9041143a5e5401b9283210645548d58fe32f26587c85895b3124a5b2a7f1cfe311f659a29f0d673142e1c5c50a852303624cda9a3ca0727fa55848588a1d006e521cb0f564d8fce224a816d02d2ce6285c0d8949ca64327c4b1e552993e254a2bc7c82d143940b6816978f0dd621742c193fcaf1f5e3c816967308da29c423e93212c9a160c42e93fca683093c12a9341142959362c18a1710ba4ffcb26852303625012b26d64d2d9625e4aac8887239e40ac99a564d93e209545125321a05a59cc50b81e125a206c42c193212eee0612990c85d27f95e3eb39972b142d40b6b398a1728d25caab39ca0d2ce540ce9ed8230aa3328548e68a73245d59b64a490129d9b28448708ecd2cd946a67778234ac8b28947b684b72601415635290550d5959ceb39847d08da1c84b22897f22be41044bc91a9142a134453881d508f6078c23c951926265de486f928302fa420c8198a1d119e57048aa95b5216218fc5099257247a19141c29424a06746a450a847903aa11f423687212c8a25fc8af95192ef2437c941908302fa494498996732082134453881e103c640cc816978f22aa56d485895f50b06284499093e8af1f11f423681e303c229c439096452ce654640ea91a912fe457cbbc925121be05f450a84792506420c819902d26264104268978f21625934ada578f942654640ea847d08da1c84b22897f22be46a4bbc8a1524a259cc538847b03c648f41c293c6a0674c4c820897920ce40e481995c10d4a56ccafa93e921c228441508ef1143e160c94e8a13070a1914ade55198e4259140f095192f1e2872a8cd1a9142a11e423687212c8a58ec0f0818d2506420c0c28ecb2ce611f44bf904112f2134453881d508f6078c46994df08165464aeb803514224d1c9f097770b5216f4adb84d50a263be4512841f128645ec232906329460c8c44e884b143d56de941840b02ae) (ReplayFast.packedGroup 6 0x2a8c12290d9942e27cc49c96db20c6262442689b8a23f285cc0e85af14225f3450f8aa30b46447c322913b262643641c68513082a491449c8a1d106e582c4bc92d12a265c4286cca170c8a2a8c90f981d1272447c55197cd143e16bc5088a170c8a44ec98985b30b4620cc86c897f25a252a4b6594a323425c3c4a5840d08262854941920f2dae2872907c02f241d604e4c794dea23f27fc50b581d8b46607451285b3217616b4be68a1f0b5e284488f981313fa015429281b12ea260a4430812724795d46a3486452805604ec098a75223d6076c098255223f447cc098a1724f62a8c3229446a23f27fc50b5813a17616bc50898132f9a287c2d18aa31272447c4fd85ad00aa6074419966328d25d4450e8147295d604e85d85ad2f9a287c2d78a1100aa60742d18aa3223e20cc4fd893911f626d4430923d28d25d44b6b8a1caea3234c3f594a913095b2e4dc957f1131447e2d785a30b662a8cbe6981d223e14940d881270535447e50f911f2d96285c20a851f13fe0facba8845ea23f4c4cba656cb87d6285c4ff8a11143e0154bd5864526265b2c28b8a2510664954a91917b142a2184c02981ead97285c4ff8645288e5eac98983eb1272284450f80552d962184ba8845f2a0e447cc0f840d1376285492d873d24aa28940179812b03b08f4c0e8aa32fae285ac0ec5af14225f3450f8055154616cc2d1981d0a4a2a4428b8a17144a5d3441989fd0c8a49548bd952326262854c028861303d607611e8a1713fe16bcbe68a1f154616cc2d183eb303a139cb40975126d960761f58a1713fe24e42d797cd143e2a8c2d985a32d024c4cb6588612d02284450f8055303a5d4650b9681262619141f58a11300a2a0c8bd8467005e28949029750b03b285c322931307d6287c508981f142a4954c0e8a24ad975b2ca94582b881a45dac14c8332a45609e4c489b8b04b285c32289f924a96086c108a16a48b491450f58238c8a590ac10c645244160566e18a1f1eda3fb49b09814ae9b5d3450b51d1942e27b48e85805a9460c9cc0d8894b03f287cc0f93f308ca497c7cb82b13009607e206841330096076360851707d64c4c508981d08ce481401793bab03b284428b840d1506104c230802f22ed54a69099619303720bc50e57cf85624fa2c0cd81926a95f36be681b12f9d590e4fc9642af9f5f3409385df2f9e5f341258523303628942d185b32a51606e12a829ab033071c83051efafc2422c6c497eb1b3e36146dd91eeafe32894208840b2fe154a64199528b02f28944f596b49e1f08cc7878234a3df366c8f75815a812440ac09d3052f923c240c558118822289493e84972601603e8438da125f6602e6dd980ab01b09a4513580ba1825b8aa22cab52889400e71c9002adf75bec50a5807ab6e4be490457cd942e5f3451289ed0b66168c42d86451066548abe6ca1715465f349688645140a470c50e83e91066435ac04c3ed14395f36be797cd048a285c5518645140a216c2d985a312026024c038939106626fc7eb957f12fd602692d8939137d601e2d78a11142e281432291c3143a2a8c89d80332626511c42d8513300e20ccb0c5807942e49ec28984110816601450a873d24aa5fc40a1818f1e133c247858236b00b4bb4a58580381be289ab49d69325c560069c594632fff4224bf057ad943a365497c97acae9b1914ba656f9943a3654b4a96f8affb27f48cb57ad9b3e5eb2bd5ca1713fe191489d57cb989631a489197ed19a24e5c7ad938b274a422484597e12fd65f2aa59d4b3210e5d0c6d097aa9d9b05dc76657fb90b64a329bfcc6118be06749bf57f9a2465fb2bfbd2e127cd5fd685493a0adbb3184b6e8c5eafe73d847b2911aafe34c042469064afdf422cbf550fba2be4c02b10ca7928214dfe0ca8a26ac03528c9e75475831a28dc90c50ab81ae495abe7c85b12024f2aa40d0c529022892be6d7cd15465f3c85582490c8a285abe7c8f910b64f2ab7dd06325625beabe6ca072f9945e6bf29178af9b5f34be782550fce16cc2d18a2510b651d2b7dc94f25d54bee97d96faaf335e64b0055b7ab6e4dfaab5d56b2c4153deadb94f6a9674becadb94b2a8e756dca3954b9ab6e52e2a31d56b2b6e518aac3d5b72b0d4006ab5979925f64002988d79926214c2ebcc930aa7435e649d0538da5f64e32882d56b2f324412843d2fb210d4676ab5979923394426adb9108a3db5e648f653a7af3255ac9d35389aad65e649c45399a5f64e629c0d7992ad64e0298dd56b2635429e853956b21f54deeab590a726f55fb6ab58cbaafd74bec6b757e9ab6e3792857d0af18e1427684e8c44afcf42bc63957e5aad632f2bf1d56b19815f8697d8d70afbf4bec6ba57ddab6e379abedd5b71bd15f6684e8c42af5736ecbd557cfaf9e285aabfd0252afd5f5e322921eafab231c50e57cd90b65f3450787e7106657c2be9c897201e409483157cf8c8a2a8c91057cdaf9a216cbe757d1a6263fcabe7ca170fce16cc2d197cf11f24f2aa3ad17b28ea177444e57cf8a2a28944fa917b10662272be6ca17024e5002be5cd8f28b65022be4cf051e0e08daa3ac9f528e9536ea6d8a16a67f01e499f4f818cda19848335409ab6e363c6c58da51b72448486094092972379cba18f80af8f15d451457c5a7de4964be1c323217d5f06191832924d95efe94194caaf7b)))) (q (q (ReplayFast.packedGroup 6 0x5164c218a1d07da00dca56933d030e53148ff80b30de64a4cb1454c582ba3c0c50e83ed048a2a4cbae8f2703e6289c06f8235099612ec25e9283298a4f1ac21d81f2f02049c2898a170a3e1c84549978f024e60a4a34882d22ba2894c238a170e420914a239503142a5df40908125267a1bccb0598432526457ca54954921be49443f28f1702ae02c450f9169307d607ebc081273052285cc0f977d0e4224e4bc798432f0e289454a906b143a00dc0c3960d143e54b4b01901f142a4f2c81091a1216a4adab06c9392ff941ae49c984328d220b4b0591b522be52a450f94a308ca407c209840d279646844a58a1529da4a0c803c0b1030d5e1e0938a170e425e3c49c9843305251a4a23977d2b2e540c50e94ad25265e1c8ff80b32c51607ebc081273052285ca34851707d6289449c9503142a607c50e917f06ca1c84bc358498122027c50f959930915e1ea3497cd024e60a4a818a15143a00dc0c390bb2eba4cf4c219787200e2074c165787824e60a4a349503142a07ccbc38a1d006e5e74a5192351ef65ff4c24d28302ae057450e80370242049450f95112c06103414e955f217e5642a81ca170e8e1c54a23581faf02145c49c83eb144a049cc148a1728d25df44168721094e46d4a2398430e8e5e7494994a32f0e4944c0f80a1142216f4c16917b1286540c4c25169ab3a557c7bd8184a0a747f4537922ea847486405891ccb03f287c1f58055303d5e1ea34886101fa03c44dc925b2f0d61168bd91a12bc15ac6430959920ea548a99ec02b02c6061ac23c60d308d53768bd9523113a1d8c3f287b50f6e287cb3190550d5a53749fc584baf4e440abc0d0bb2f02147c8a48523142e1c842898a2530522a4cbe6984b2aae136c26c978f267a24e4901923d27ee25fcbe696b121764524512933d269e039406b8eef143a611483c85bd26965092c22ca251272610c4a191a12bce42c4c22917b2a462624a11889d0c6e191c4df905329461f943da87b729be119450f983b00aa4a7c50893f90e964d6abc0d0bb13fa5e0496883eb229224e44bc8721142e08f48b49406af035e043908a17047a45a4a03554d8b522842bc0d3091d42612c85d97811d26452449c920312fe4104aa68a2525c6146c54a984926ea285c69f8ce320d5580ea9684132c0541ae51297cd1272610c85d91492a0246e48358a110b7a583442d8a1f274e287401b94ad2a5a061c7ba9603881a4a0a9d3c8cf2a2e4e9a835c02f24f23d240c292ed232e287cacc840d2dda3faebb2970ea74f312cbe68b9b2c725e6461f8c5318d25f6462b97e718de44a4bf190eb2fca336c9bd91e927264e64a7d90a91c6a2894b588939308642ec8a48a110b6a16f45e7977b2742446498791252fda335c8f8938f26f25f7c120960d10c246849fb969518f260d407180dd26365754ae88cd3274e36549d593a328ba36349c8908b211a368cbf597e11b165be2b06c939279626e480f957f2e1e528ca45554da1765e048a4893912fe5f34c21984b128660b48d090790b7a4f2caa689b91422407c92d89c3005e4d147a480d3030e061494395ed03e64bb4a45822f29465832bc0d7cd2d62612c85d85250a2e3fa450b8a25143a452449c84a709664cf4c2180c92f02033c01c80351422028404a85bd22f660b44a18985283a1ebc3cf87970f625e7444e86370c8e218442d8a1f1fd649ec3a3874b145241ac949926906465c4a7f5ca25305a250c8bd8a11142e438ca1d914b1fd6537cb0196dea5ef24048fa584ba1762854c2585230a26147cc148a25128a452497b515ba2b659bac25ca152176612c96883eb12721c5c4fe914912f161464a2960ab0972854be698493095613e3d987ad27f16136512929f287626244a79062b09728944f58a15217624e438b9149128a610c4bf89850a4a3fa42598a17143a5e0406787472296537c50894ef0b7a175cc165849a176146c28b8a1730521c5449c9149308625fc4a591a1136a26e480f970f29462274abf95d7309159be430889ca1b342ec86c90750b4e59ba86cd7cd21765e74306953b269e21849e3889d01a643648bd58498b7a2842c23c5a70b7618548bd95e0a06f00bc81b80d2aaaf00ac04d80d2a9a7216ca695597ac1620b4acb9556af1f4b441f6978f21ad3bbeaae8eef2ba161164a1984320c560de820983712fd610e2d49841abae2842767c02b019a3b3c0c3583fa17e289c06f9266b07b2874c188037053e45dac1dc433086a42fabe1d18508d206bcbe1583986ba0d8c94356b1ae422a84b5858379296568c85c58359192537cad190511376218482e94a12dbd60ce5508a10b063287401b9510b05f46142338a1f203e5feac16d1a1304e418aa94c42f085a42fabced79d11294db6442918ea67b217c99e52e797022e0c95a960725cd5f5ea5a90752ef560a65068a16ac8b3d9cb22581984c66062931c1bd2a31483e94191e4a48b49f490650d98b7a4d2a88fd113222a2f3ca3b90a8b03b4e8488c57cda17616b4be68a1f0b5e284402a981d223e09241c681272479447e88f90bb0b5a5f3450f85af14220154c0e823d024e48f288fd81d10c25a6c9e5581daf9a287c85d85af0b4616cc2d68aa3303a447c5128a1713e643641c68a1100aa10549228a1d106e483c32292632a4645ecc02924d250e41ec8d0520fb03a447c51285a30b66) (q (ReplayFast.packedGroup 6 0xc8c17b944b25b63dc4838802b2f8956e6bc090bb12763e9c508985b219207148ec8149126a40345128ea11d2627fc98492e326ea1b04b4b8a952626285438d83ed006e061cba995b9203e1134c37927b0e7a1d8c0e1987124b6089426084bf2d9e26dc8fa91b126d2218450f8f8d27d60bfc16d5871af0242ec86481c3201a47640a48a15126a5d4cc37844d203e0fb449d8fa7142207145128e350a3634fcc3888612a7e400c4168f632bc2224ca97918b0f7259e4b3a553fa03e5c8430980fb2a7d61c685d90c9038640348ec8149142a24d4ba9986f203e0fb449d8fa7142207145129871024a0484a2a90031ec654bc20693691f1605a40af9675307e0e6c1d09060a8ab407cb90861301e654fa801cce1199231e40a08149228242bc98a97e319b247a46258a152ea630dcbec8c5718da4e0c9ef93792fbe5f9466a91f11a124e2c84497e11b1e365c6d190a727264e64a2d94fb26e600dc85d893b1f4e40345cd8bcf22265e6461f8c5318d2448cbf68cd127564e9484597eb1b16367c6dd90c1200651543818b832f4e5decbeb8fb706c254bc9b8943d1b8244147c68d9b26d256dc7c88daaa8ab365c4bd942d1f665deca2a96e30b86366ca478d851f46410c6bf5003806e403449d90bb23fe255cbae943d285a3e347d9900326d25deca978f9130c561ce6d59408b0e3407cb90972f22e2038ca9fc6a704663e4ca9f586f838a4e9c8c0907d2e5d56e68069313142a1c6c4ff952d08ca287ca51890110b647d4952902923021d8c44997d312ae56e2c36d183046d61ae0f59293288d61a61f680372ed1619e93d874126aa532c798809f02f25a7c7a380ccb0cb3d249b28179245d618e6d58dc12811618630a91612add617e8d8975cb0b742ecbc0824d30b6135c983585da2c2564ac2dc513141a289450a87470e3625147dc90bb274e45244bf900d22f626948c758598e8e1c6c0f5893b238a4e9c8a458578c1a510a8bcd38322f16156a4f8dbb1b6e44b4bf491212fba5f6cb5d5261846a4d5407197b32d3d436613182352f46038c76c5843b02a561c832530da69e5742801cfb3014642d483e96249ea33d448785317a62e400c98651ada2be07d48d68982a9c71c6c8f1520b849a57d48a48a0d269e482c50f95691dde287446994e3142a06e498381ef127611ec4c19425278e457c0bc9052a9c7234c38d90d30a262892905d149049a482c3f3972129c645640f7847b2c4d538e01b8039239e538c50e58338b421c943229832af035e045059842afeb5fd488c5833a95225fa9bfcc4b142a5404bec8c572fce31bc89497e326f643acbf28cdb26324e6467191e9273e4de4bef8cd523e24e2c84497e11b1e516c9be91232fda33449d593a521165fac6c594091b4a603c6d68dab273a0bb4170909924da4c6c9878c5f26fe088c04d91ccb0a7285c390913aa97752eca045843b08623ecbc05847942e1c8487152e79706028c9735843b086611c2918a16b08f5e04c2198470e421b0429190e2b08f611cc2197812176614c3f38a1f071a60cc86c96df0b6a284420a9260a1b31c84a3481272441614ec23984330a65e02b12d62526a9614e39097cd006e42ec360977f30a61d1c50a9605048a3d248a48f2d21b1614e2898a24b08f610cc238523142d4e9ea348127288d611ec2397810d82610c390852321c55b3612296c0b08f5e0450e87eb0d82611c01c802f14222a84352854b11a620b49f15847af0228743f586c130865f3485d9847019247fc28f88d312665b3428989d11449611ebc086c10e425dfac21d843024e285c3909846ac1b51948899799187e314c634937d18c2446439a93a1176a42a2835c2df28955e1e82e872b1fde3f544e49488b08f610c093946924425e02aa4c86124cd45a64e495e0a21b21348865843af0223ecc2197810dd624e44da861510c25f3485d923f143a00dc8b480c91e920d84aa4516990b6287c30a88612176285cc1996deb0871bac85d97cd1fd22874bc09843142a1bcc8b48519144a611c11e978710c2216c91e8a1f11f6093cacd9833280d5e1e47d89b4a2d35e0447d86f3136a18544308a1721765e04bfd8a1f2dbe60ce02a98332e81552611e953aa9131d5487c94890eb1537643096f52dbd610ebc097cd3086285c49c823d2b2a496c47d89bab0871494c21515b9b2a28745cd8c4b23725404b115843af02145c51287470d82438ac14ca2522f66132bc0d781262629acc1498430dd65dfac21d78114d6285cc148459036606bc22793132f9a42ecc2185130a3e289439090e3237a469c50a824522924d3cb028a1d29821bcc4bf897913a62714467915b2dbe42c485d97cd048a4d3cb028a1d29a6287c81b959b142226cc55085a90b7a5372b02d55d01225742c21d78114d6285cc1484592f9a42ecc218721127257043069197143e581450a914924065c4c50e80372aba556c064809106c25664120953aac0b581450b5629905a5c4cae756059272465c50f860d0e425f3485d91492b9e5c4c50e82412c0a55a2c21c6eb308547be9be91232fda33449d593912ad642248f75843af0229ac50b98290a2e2894be6931321765de48718747094e12cc064817d2526437ac0fca1d07da60c48789569053a3d449435781af9a42ecbc09469024e04940908a173052607c2898a252a065df43908a15288e) (ReplayFast.packedGroup 6 0x233ca8b8323217655a4bc091491c6a146c69f8a95142a07ac0f78f792e42050485090130d4e568c36f9479845a528c512822b01ba037c07280d7043e1cecb3a89a7113a462c1d1838930de5cea850cce12f02332485790bb03de31e498a97e319b247a4b9081eb143a233c8cb8a1f2ad2370c96895d714222f3c50a8c4b1a1253ec06e80e301ae60d49cf90a126f25f7ca8d8e271c5252d427c84ef074621e443690791e7608dcb9d935b20c6033c0648ecf217e3ecc053803902f2064c05493f926d251e43d790f3277156e6512985b1d423a4c4ff930925c64dd4bc086c12d2e38d428d8d3f152a4c4c50a871b19c2332462590bb127640348ec90c9126a3e9c63c9721028205248a08a110d7a1afc85793152fc633648f495b9143a20b47b19427081a407c224844d26d2562484097d918ae31b49c193df26f25f7c9af927b0e7a1d143b18d09236a53ec6e18ff7179e512c27784c11c4e546a7fbc82d13fe46d435f86bd0c261694b5196312d9e1a9c3f1957f204a41748b2897b2b26419c90b8ff70f6e40647ee935b2831512e0e194fb1a1231e485793152fc633648f48c4b2b125f6462b8c6d27064f7c9bc97df2102407c6ca8a1d14222f3cac381250242512c1c18389296a546aa25cd0918f2512c11993eb26d65282a25cbcf29f6562462580df0442038ca8d8e271c520e9496d818720e200acc1f551b943a5f6462b8c6d27065f9466a91f127164224bf08ed71b2a4dcc8899799187e314c63491232fda33449d593a521165fac6c58d9f1b7642bc98a97e319b2429c8f493932732517c85e8b9b2c46518cbd697251b5a1f2c6d5535f943a3d8c6ca8d3f142a1c6c67089ff21764e9ca23860d0c6e55a477a82272b0f2f3c63c90af262a5f8c66c90a723d24e4c9cc97d918ae31b49c193df26f25f7ca2f97e519aa47c48408d0929f64e2c9b9908922265f84bcc8ed7187e314c63491232fda33449d593a521165fac6c58d9f1b764304c038389060252d46e19586b00f407c8b8923d0d4e0c0c17991651b8636acc035209a41256daa13d85b144a5e0485d893b1f4e2844adc8a1d1ec620b46ca86bf0d7a47640a08149126a45048648c791d423a4c4ff930925c64dd436096971c6a146c69f8a9526262e6c50a871b1992312ca1384ef1c4e4d7c39e87450ec63424a7d84bf26d256241ec84652946546cb518b83179e588a9afd0bb274e511c30682252ad1509e51295b9143a20b46ca9781217624ec7d38a1118f224d486491d9201a1b049898a150e3627fca13927b0ec64d7c2d296a32c62528c8c9970f2cea457cb75535f93fe285438d9313144a5e0485d8fa714223d8c93d87630e7a070c9af851b1a7e338466481410292450485793152fc633648f48d09273e4de4bef94fb26e620b48da8dc318962f3ca2591131dae5e64bf0909d2112315c9c58c6d22f14d7e512882d10c20e24af0889326be528cb3a970f25a259e2a25cbcf144a146c69f9781199205040a49141215e4c54bf18cd9214e33848f493932732285439e8d09273e4de4bef945f0ec61d1493d90bb1f4e28440e2972130b63a8474989ff26124b8c9ba96971c6a2a549898b9b0e36312ca258125024254fc96883d902f65bacb3c9369186a252438187012cea420c5c190672f4e38a4bbd83a510f243dc8b2936b242e41c4834983eaa7f04840928d0919c2312ca7d9373179e444cbcc909d18ae31b49c197e519aa47c49c590892fc242bc98a97e319b2429c8f4939327324e7c9bc97df28be38d450a90bb08ca528c191951b170642a49d0911d18a631a489197ed19a24eac9d2908b2fd6362c6cf953f2ea630dca1694a91f6e4dc48828d9b2b6e36b46d58fed05da4b6aa9fc121024a2f3c85793152fc6336485391e927264e64684939f26f25f7ca2f8c4b186a061cbd3802b01865f5cc1f93f120e20bdc1109266a8972f3c512851b1a7e05040a49141215e4c54bf18cd9214e33848f493932732285439e8d09273e4de4bef945f0e8a49ecb908e35152a4c4c5cd871b189655a491e96330442035c029986f2e1e4b441ec817b2dd659e49b48c3520e2252438187012cea420ca25906717060b7cbd3983f1c525dec834887921ee459490b5427944a5e0485d893b1f4e2844adc8a1d1ec643244ff851b142a1c6c9d394470c1a55a411397812176432450a871b13fe4e9c512893b1f4e2844adc8a1d1ec6146ca23860d2ad23bd48ec86c1152a4c4c7e594269ec7287c4808f629f972924acc956920da3d249b280df0442035c10a8179030600acb3a90711f961192a13cce12f02332463c90bb30b647640a08149126a450462589ff142a1c6c512851b288e18345e794fb26e6444cbcc909d18ae31b49c197e519aa47c469f90af262a5f8c66c90a723d24e4c9cc95b91b2a34249cf93792fbe517c31b93a7143a20b449d8fa7142243240e2900d1d423a4c98492e326ea1b04b4b8e35152a4c4c9fb9171247a58cc11080e501ae0854c3888f50d3a2404b5b8a1f1b8630fc029986f18a65c3c96883d902f659e49b490712cea3fb4a25980105be0bac714977b307e21e47db9069284d61c650a871b13fe4e9c9fb80d72c6648f48b8882d02920504b9093131ec61a9c029986f2e1e0f640c1817b2dd64da406990711292420ca25906705be3f74c1f809d286161be02982ef05f6))) (q (ReplayFast.packedGroup 6 0x53d4b908147029228448a085ab0b424c0cabf95592dd6461cb879753081a30d49039369006e031450e8d952b0d53d6bc09158acf349ec5128a950d824c4c38d89ff203e1a74350846525a20f641f196eb2cf2550c83289490e0212fcad1941310da53d2874d0a1127661c43228a1513fe5e0485d824103d65a0479c851b30df4a4c51250a1b0e220cc50a871b30b627fcb1e93632b9e410451290a10a364c4c968894b1066191438d89ff288e1bec380986f203e1a7435095a32e225084a518fb721d161be85c85a12bae2842850c9ff142a61c4b1e8a250a365a02adcd303142161c6c38978130b627fc50a871b2b7209045cd93091d423a4c6648c4b21765dfc8a491c52b9e25fc8208a2525c64b448af894b26ea465c50f8c791fb25a5c28d8a951c6a34fc8de913b21c646bc5e795690c8e18dc93d87430e061c0468480df01ba038c06b8b83186e53ec7778a1d1b2a58a4467844d08b20c8ca8b95d71422588c7138e29296a13bc44283a3071253544da973b257a568c8509077044261ba7ecc9ff24e65d6c47d88611f863f64354905d235561c612090bb2f0227fcadc8a150e365dfc8a4893b23b243247d39721038a28449128a1f30e22874b1f8a250a3646bc71a9854ac7f24d48068a150e3627fc4a2874721a6469c7dc942f11a658fc28d86ab277a60a2c2ad781199231e485d985b23b2050449a8149228242bc98a97e319b2429c67091e9272634249cf938d29f64dcc4ff8a150e3656e449d90c92e423e9c5089225143e61c46ca8a1d2efe370c8068b9b26123a847498c4b144a4b8c28d8a9526ea34fc8de913b21c64de45e795690c8e18dc93d87432fbe444c06f80e301ae0884112945f2f32427462b8c6d27065f9466a91f127164224bf08ed7217a5e1447d88f52d2e5adca8d8c3f2ef6314c7db92b518d24dc480091232fda33449d593a521165fac8828d8b1b36367cc2a5785944a5c8435296f5257a41b47a4936502f20604015941320e20e845135871aefe00dca97972f1e920e0c8b886a52d3646f4ae355b98482285438d89ff2b7225143a393a730e25e14b0591ff2ee561c650a871b30b627fcadc8747274e25147dc9781217624ec80691d9219224d47d3972102920714508942f2ea645248bd987121a6407c903973f006e418c0e18a1d20f63d8cacc91710d4e3f749de94df20ba4abac38ca150e3656e44a287472f0242ec86481c5285e24ec7d38a1123b25c8449a900d13fe4e9c7dc917b30e261348c793bd1342262435390630c2641ec95e5871af0242ec49d8fa7142247640a48a15126a1c6cadc89450e8e43240e2942f2ea627fc9d3914921a6481c01b8a1d1ec65bac8068fb922f61b0498984f10a362a5427d970f288e528c306948b2ad221844d6822130e156e698997811736285438d985b13fe4c247508e931992312c85d8a2525c6146c54a93751a7e38d436096972b7243cc80f8449089a5d7cbfd928d1376575c50f886120121854426925b081a2f3c63c86bd0d7e56248f681ef295a06140c681c5143a365401580351e164b54416960b2c5252fc83291812b9e457c38194e302be49ec3a288cf2cea2e0c684951729f6588c71483a5074e60fa8f6d313203e5fec50f86bf0d7a10344ff89bb24b64a34426861510c2370caeb8a251d423a4c98492e326ea1b04b4b8e351a7e338450a8cc921765c849b4908123da49ec39e87450ec6601c0e181cf2622287441695cf119e545ca255311944a00dca9781871f163e34b3a918b2772573c44a87b9287a46ec1ad82ff250e499a9dcd1ff105a43c2c03ccc918f2312c20695892fb2315cbf393152fc633648538ce123d24e4c9cc8d09273e4de4bef8615179e53ec9b991132f3230fc6298c6f21d65f9466a91f127164224bf08d8f28b6420498986bf0d7a575c5088861203e28945cd8a150e3642ec0f582372f4608d406f80e301ae5c9485493a122324df489197ed19a24eac9d2908b2fd6362c6d29381143a3654416960b1b3e573c8af88cf2cea545c9b5951b300e1a9c71481250a9615d42a28883074a21e49f3921725b61e9c9dc5381806e46c40c3975d1f163e34b3a82db1e825b528f6d01f251a2184bfd8a1f0e3627fc9d39447247a58a417f8a1d006e061c7c691baa1e756e4512985b1d423a4c4ff930925c64dd4bc086c12d2e38d428d8d3f152a4c4c5cd8a150e36338466490a7189643cc39e87631a1253ec9bb9399232e287c6e1952d143a3654416960b297e573cb83894b0e061c0446795d708ca2e0c61b9517294658e4bec90af2d4643a4bcc8c57179e3edc61f8c6d26e2314c89491ed27024c4487597e3224a4264bf28cd92fda4e7466a91e919a247c49cf93ab27164de49d290892fbe422cbf0945f2fd63b5c6c59087217a367c6cd8dbb1b6e44849d797db2fba4e1484b8e3918f24e1c800949f2fd143ceadc8a2530b63a8474989ff26124b8c9ba86c12d2e146c54a9313142a1c6c85d93a7288e452430686370c8e573c4bf904125a2457c4a595d708ca2844a5191970d7a287c9e8956906520c8c87981c5284e06140c6802b0d7a28544ff871b12fe252c8af822501be035c10a8a272cea0584a188fb321724684c1b869d0d422274a10887926b5509e0a081491f9755a477a8221044a037c06b82151f9661bc91e50f3944a465c50f8327143a) (q (ReplayFast.packedGroup 6 0x510c93d8234aab7616cb4d8d3f2f02332462590e92a025f6462b97e718f24c54bf18cd9214e615c6849319273242eca7088ff037207bc0a4914118da2e6c8dc96392f3230fc62990eb2fca33549ca939f26f25f7c63491232fda33449cb938b21125f846c7945b2a0a23ec73b901f23860c9c01b89ff232e370c71a93091d423a4caad94692efe0494a21871b24f6338c9d593a521165facb158a25220e572c9ba910328123fb4bca9283035e3dc2b15c1b907da5c3c0d781772a32437caba84ed216253a2aadd0bb037207bc0a497212ab65814b158f2d01c61ab4ae396790221615ec2d969b11f6407c8e1832707da5e0487489ff21765db4c2b886107060e244dc93c713165d7451291b12e1e06f40f781772a31615ec2d89ff2d365db4bc090e911f6407c8e1832707da42ec8cb985728d20494090944324f61d045128a952e1e06bcbb2972102ee06e4a8c90df013655d42768497216242fc9b486ad033e41aabb2c327006e5eec8f281bd03e6058cbae91b1214a4fcc9f790bf059a0e6ca265857ad365e0485d955b2c0a3cb4c34972130ae5bdac34d8692f75470e85d978130b643a44ff8a1d23864c1c0dc81ef2e42051c5089765136a26ec86590910d4a1aacb7a886120ba5b7c2a59469051a510c93d8237033e1a249b494df21025032bb2d78121d242ec8e181b903de05249838a1d30b627fcb4d976510c20e0c1c489b9278e436c92d946f0a56149c13190d9303208d438d849b01be035c89d96292f82083abb2ca1d23863424bc08cc9189643a4a8097d918ae5f9c63c93152fc633645cd91b92c725e6461f8c5318de43acbf28cd5272a4e7cc2d969b1a7e4de4bef90bb29c206e40f7814911fe450463491232fda33449cb938b21125f8476b90a726324e346ca945f11f639dca829307028e43bc508882d13fe465c71a93091d423a4cbb294692efe1c6c67193b1144a441cae5986126ea2f3cc2553b1ad3651a4a21927b11fe407c0a38a11029206e4803925f276203bca74823909da3e6ca67500782420494a51845908a60c8cb51933d307e05748035765943a470c68497811992312c87495012fb2315cbf38c79262a5f8c66c8b9b237258e4bcc8c3f18a631bc87597e519aa4e549cf985b2d3634fc9bc97df217653840dc81ef029223fc8a08c6922465fb4668939727164224bf08ed7214e4c649c68d9528be23ec73b901f2a0a4c1c0a390ef14225c8441689ff232e38d49848ea11d26555c8b886ad2eca01340299679179e55a49da8a25220e572c8e2937519c6612a9dac0d7029206e454a826329d213b411484bf26d24a0c9da820f20e24bc479097c4a0e306bc83854e9ae421ab40dc82372b6a45be0cf916eaecb48f4bb2925ea3872874416985b21765e0487489ff232e470c4da89bb2b8a432c430925b144a146cbb694e928d20494090944324f61cac35486ab30e242c4a739721142200bc51281e52f7606f48f291f927d207cc0ae81f502c63b747bb82af144e53b4b3a97c1081a0e8484f54e990c2287485d923d1f864ab4b7a96c30d522844a74854d0a8e260c826941aa38743a4c2d89ff2d36470ca2e88611372262cbb6946128d21ccca215461944a0e0c1c493c72176034c0dc81792a315176bc090e923722e6ca32985b13fe5a6c8e1972130ae28744168d95232e370c71a945d28d20494090944329c61d04512946121621cb43565461828e407c8cb90bb24ce06e40f590ef24be496422c845306463b849369007a00e5462c2bc61330ae1ab2a2ed781028e2844b908cc918965404bec8c572fce31e498a97e319b2429cabe8c6d27065f9466a939527265a6c69f939911f64c247508e93217645c4afc86ad21022324b2493692b9e260ca2e8fed19c6457c4a0946123e24f7c51292e326f24dd4bef8d8d1b4636e48909857179e48f4b19911300a65e6461f8c5318d2448cbf68cd127564e4484497e11b12367c6da93af2de2389c71484f9074e0e940dc9268b0af1854c2b872b1371470ebc090e903725eeab3cd0bb0c2a03e44dc925b1ffd578e1468d3ea5b32184146828b1f861a94b9093532f75532650e803729c206e413181ef2f4608d411b972101c6035c06f8195033e53748d893692992049496c58718d52152435550a191f25fea874c24121d21b04bc090a1127642ec0f581c52626616c49a900d30e220cc3228a150e3627fcaf18a252cf2287c42d91c31fae2404af88a1d23ea528c1f690252e1e5d7c8ac814714221684abf9655230e5d4c0c355e39066191450a871b13fe25143a394eb1f7217248d095e2acf338d487486c11cee31e4bc090a1127642ec0f581c52626616c49a900d30e220cc3228a150e3633844ff93091d423a4c66490a718962894971851b23be2a549ba8d3f2752511c8818d0924f653ec954937726e64e64b3c8615109a216c5e78dc322265e6484e8c572fce4c54bf18cd923d24e7c9bc97df22b2051c0a48a11228216849818c6d2ef6550c4a59383230e5f94ba98cd5186a481c8f88c3f006e00ac01a80c518a628746ca956928be035c110980120e23cd2b3cd0a112765e0485d81eb30b627fc50a871b21d261c4512851b2752070c9548645288e1d147508e9326124b8c9ba86c11cee477c8818d3f1c6a1afc35e81c5262624d4806883319c2332462595f11132528cb3c89b7204a) (ReplayFast.packedGroup 6 0x287aa68d1c330b642ecbc090e90e4a20cc32294d113fe465c4bc897f143e4b44bac96d7295216ac2d887b92d9600dcc1986c111f65d6cacb987124b65322c19d5c1152a580eb018186ab2f191439289ff0d8223ecbad877f0e5661c2a68d1c30e4a43a4bc090bb29c2616c4ff8a1d106e191498381b9127658ec0f7814714221684a68959714495346392864513fe5344ae0814714220524b0588372c8e474c28d9833288e3d8ca51870508ca1034c3451c3a1765e0487491c312764c1a8e1d1c30d824c4c874978121765384c2d89ff270e26d44dd886124b65dbc1f68037295a4cf40c38149232e05749418a1f081a0c9ca9695bf2e22557ca53829d144a4fccb6290bf26ae0484aae576faf02332462590e92a025f6462b97e723722e6ca32985b13fe42ec9c389b50c2a2f3c8899799187e314c63791292fc633644dd925b23861b0473b94e126123a8474990a7143a365471a9197105a287cbb78a25220e5b14c2895cb26ea342467194fb037243ac98c91e927be42a40f78c792fca4e349d09721028e052466a9119142254148f8937d22064e2c891908f2fda5f7c668945f27564e9484697e11dae578c87a91412f4e34fc140876d046e53049b550f5919e43d2af1d7d918ae5f9ca3291132f3230fc6298c6f22525f8c66c90a71a124c648f490eb27be4e34bf28cd523e24e2c84797df28be31e463086a72f4e578c9e8576f943a20b4c2d90bb2f0243a44ff93871376496c4da886123865dbc98381b904c607bc11b9721028e43bca7986a720ba067c344986929be573aa79c1471422146c4ff9197143e20b485893d128d253cc38d960b0e0a511aa79c2630372287c80393ed30d15dbec2d89ff270e26ec39b851b1a7e5e046648c4b21d25404bec8c572fce46e45cd946530b627fc9c389b50c2a2f3c8899799187e314c63791292fc633644dd960d224e5f9466a93952ede31e489197ed19a24e5c9c793792fbe051c508972123861b047508e932612262c97193752d2e55f48cb8a1f143a38d46ca8e770d4e4f44a3494e319c64eac9c890892fc23b5ca7994fb04c66052a79c1b921d15dbebc090e903725eeabafc4492ebe103496b5387a3861b0498990e92f0242eca70985b13fe407cb4d869d0d42240450f938707da00dc19394ad2a5a061cb888149218a4ce47ca81672ace149c294946b2ede4c1c0dc90db046e0d840fc975caedf28944ff9237131625044dc976f29e6568a9c3d85b2d3634fcbc08cc9189643a4a8097d918ae5f9c8e18c79262a5f8c66c90a70d3a318463693832fca33549ca93932732240435088f5203e1b0473b91b9173642eca7089ff26123a847498a1d1b2a4e1c0a381491422541488f8d09260e58e49cf90ef2f324de461f97df18a6517c63491232fda33449cb938b21125f8476b8e35105a4b64512910730a2572c9ba8ce322065e9c5e7860d30c14b660dc81471422287c85d826325b261a425f8235046e436406b8f9d03260e2492c97c501de555a96cca1d105a27fc38d95cf2c1658eca6f894b0e0e1c1437f971121ee5084a2394a32342150c29785350a8218dc44e93e71ffa485ac28c71b30a1447e8749781217653849c381492a0a051c6ca8a1d30b65a6c69f8cc918965404bec8c572fce470c63c93152fc63364853869d18c231b49c197e519aa4e549c993991202370c3608e7723722e6c4ff93091d423a4c88f9799187e314c63491232fda33449cb938f26f25f7ca2f94fb037242a471a92d9144a441c4c598592b964dd44dc8ce3220618549d58bcf27224e8484491192fc255ac76b908b217a47bcbf596491b16603cad195d527114b6650e882d2f024e1c0a3985b217643a498390ef037228444808a1f203e470c360931313fe098c96c8f5b131613d4c2c89b924a2437c430809b012a05740bd8f192b3a0ca4c1f4f5b943a616cb4d8d3f2f02332462590e92a025f6462b97e7238631e498a97e319b21a746308c6d27065f9466a9395173646e488f9799187e314c63491232fda33449cb938f26f25f7ca7d90a9203e4e1c0a38a11105a4b645e793a11eb64e4484497e11dae615c1318a951c6a06e40a48d951202287c3608e77262642eca7089ff26123a8474992e326ea5a5cc0a871b29c6582c9d3962922be1bfca3c9568b02b54048dc90a927424464bec8c572fce4c54bf18cd9214e31b49c197e519aa4e549c9939928be05240a38dc3143e338cab5908b2fd6362c6cf98691fda6054adb93171b363edc8439371271161a60a493692506125c86f52d993fe185430696a32c6216942db89b9294655fcb8892d11305615e8748263105a5e040dc90bb260e616c4808a1f203e470c4ff875f0e7a1cccb05963b1372457cb8888610c2a494486f83290646401cb19809524d94c5e7138e292ef613e427990792ae54e1e874978103725eea899d4b520f25dea8e1d0bb2f0243a48e1893b260d447ea32911ea75b56dc6d89697275a4dd4bf4913325c64e1c75195cb262d470ec2d91c32ffa287a8e1d0e92f0242eca70985b13fe465c8e180372dae0c9cc2b89b5137661c443092d924b661a4a348125288649ec39581b903de08d411b97a3029203bc071961d032a46c49418f712eba113caba5869a2e261a4b9086a4b0af470c85d985b21d227fcb4d98570372556c43083831372581492d946901e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53ec06b80dd01ca037c96093a1223a314c63491232fda335c9ca96c51a124e7c9bc97df21d61d0cb5b87030df61c1437a8ce11992546caa99132a1d728540dc9268ad8b285cbb6822724d1482e47d913d2276285c905807f2d8953ce8468a1721c649ec89e82411d264c249718a25127624e4a798513152a3a84bd59375237a01fc875915903d65c8491286a5143e51fcab489b724b6035caf150eba37a2f3cc2d97ab00fe2e6c71a8e77127233248538935127644f469f8c79120243ac50f9569229245640f597210292050477a9141215e4c54bf18cd929f65ed4071822726e62854670972f1a12444cc3891e9143a365498c97992fb24e7c89a9399187e4de4ad18c592fbe5754636945f25824e0c9d097e52232335462a91f118d24e2c89190892fda5f846688ed727564e9484597eb26c23cac95e86ad1fca4992a79c8fb211a285c49c893b21c649ec89e8241144a5a048de920b00fe45640f59721244a1a9450f8a95216251fcab489b724b642acaf1c0df04425e12905ca172d0244f48de807f2bea1a94333920aa4c328540dc9260a11b28440458241142e4234390871b142a051c0dc81eea11b285c5088241144a44ec289908d2bc65ff44da8a1f10c24532af1ca11127624e4a33508d8a26285c89d8a111202287c875908f2dae2872847c82d12f24b44b8984592bad43ae49d893928cd5b16939888f1fb157de425885520c5565e42b95d2a70f18fc42f857b0c455d1646288cb226f3e04a5e5049a09228728a2c64525261dfa9f6d40703d6567cb6dc1c529d541ee1238127280d3d5e1158d08a9f342bc98a97e319b2429c8f4939327325f649b991132f3230fc62c8c6d27065f9466a91f127164224bf08d8f28b6314c63491232fda33449d593a521165fac6c594091b4a603c9ce909926364c3c88c93a1215253e45c05607a15e4c54bf18cd9214e47a49c993992fb253ec9b98bcf22265e6461f8c5918da4e0cbf28cd523e24e2c84497e11b1e516c6298c6922465fb466893ab274a422cbf58d8b1b4a603c9ce909926364c3c88c93a121522e045c1960701464a1c83093eb07063d5aa7ccb830ba21754a7c550fa19e470cb7b8a1f10c24652b7dd25b099a26ea981d3f12a75570e4c995c2a54f418c85a92a69eb345244bc5793a3fe0d94bc9889ca97726e4bd089b6a1570484855519da15e4c54bf197d926e6444cbcc8c3f18b231b49c197e519b62e6c96093a12232315463491232fda335c9ca939f26f25f7c987931b19a64e5c9c590892fc25024bf5908b274a4eac8ce91b919c161ce0e2942c9eaf37047ab9872a5cf2e045c192b52c0e4b9c2eb913320c654bc50f8dc129755ed612097b4ad7753744da5499a9321d52897d121225e43b46da5105afb640048828d9d1b6e44b4a4f97dd2fd25aea84ad09521fa59d2c21d8432cea3d947ac93f6b0873d547b093f6ac5f58bc50a5781a842419ac2dd85b142e148cc2d8a170a4a5e02b8fca17048e5654aa5971eaf03616c50b89fd2f02091c85d969b0a362894b9f9843260624ec80690c928ce071450885a1260e285438e96fb2f065692981c8332e7e285c12390bb137626d4ae291972c7a496c4308a1f142a538412793070372569c0f7823528d2051c0a480ef14221684981950f2f3a41ecb6d8943300a4d542ec89831e763d04a0e92d127da1ec48329145226d610e50b824721765654ad29091042e07aac2dd85b0a3e0904c21864530b65d1429293870e4a511a9c3d843270e2894c2d90bb2f021914acb8525304a28541f5974524f64a4c3a081ef03d6051c0a495f7127611cc50881772506465c2d085b1143e45ecc16840d300a41ec2328f9526a9565eba286c111f65dbc79c8a15233e4c1cb90893b2b2d5dbe3a0976eab7f438c5539442aedf5d1493d8747252628540f781eb2e420524afb90910d5659a494153878a2e616aad5c85b0fce57c27dcc82f252d610ec2d851f30855cd636088fb28861a94a3495f4b087616cba29842a993287c6e18f35281161c661b975318695d164f69744b087610c50a985b217661c4a648fe9274e1d1cba254c9b0e2610cbc0985b21760904a6497351276519c0f581c50a4a28745088f63142a28943a393a72176511c30695693072038c0678fb92e7e5484a754fb9a01a28944d0895b1f7256aab9ad85b0a4a5e04c2d9871299228941209197143e610c50a8747274e42eca23860d2ad260e406e80e3019e12b40f581c5128a5cc47dc973520f260b2a64c51730b561c6c21871b142951b66d68dab1fda0bb417092da9f0f0c9c0c38a25142a407cbac88f511fe557ca5393392ace3e547c38f172b0642fc9f9816d10c203c4a3689b904e2262c1378232ab1335f48f757cb9a12517c62597a72f963fb4ac4559791f61b0493986a528fe51a41469442a9a306e4120927b0e8e54e4c33969f098a4a0a8e1d0cf2b8d610ebc0985b217612b41209306a6c3370c85e93612206287ca5a98429f43444cbcc585b8482616a89ac8c9226943a68748fa0a81f116c22a95d6a0931fac9e69049281e43a654c93e4ac070fb4b01585ba1765e04c2d90e923865344acb893b260d565e5128725217627fcb6d81b903de051c50885a10b6260b2c19d5391f2a4a0ab65d5c52d3649aaa68d781217643a4a68893b260d52a62bf872b0d4d5d6680f89012a5a) (ReplayFast.packedGroup 6 0x1c6c50a932528d2510c93d874125263f2412097b52aa243240f7909110b65c840a4814730ce08dc50f86ab14223cec7a0819f26d24a0c84094f12a724dac0588f7f21ea5442992ca172f1a1c6c50a872100fe611c99282412aa251fc352972103725eeaaa8d5511369467e9b89104a64b136c26b946722b22844b9095f50d495e3650b807f308e53cc120913d21c65e3494990c9137627144bf960b23fe4b3c50e5865942a06e49a796f7278e6192919d23314215e36a799847049a01fc50b913d234e438c50a927b1f924a4c49c93e12f1a07c404f972124ea4c92790c7471e4228528e1ca170c8a1c7c9105847ad0253cc50b98470a3e470c8cf8a150e8e1c6c871519f942e53cc8cf9469227a510c55697332f69467e03f8a1729e60904bda919f1276128423984712a1e534431f9442a387470ca349852ae671d04120929324f62854250847308e254e4928969f250613149ab51c3a9e6469450a984700fe147c4808a1f30b63fa48678a1d048206e47bc8a1122d2199c95e91c306c611cc1c493f1019254d4b994f79828e454425581f0a2d328443338a170c7e217c2bd95e122d249943118871127e3f04c22506d80a641b28d2ca170e2a46928b4d44322d226e2c23ca1729e6611ca348a552886614c93d87411f924a4c12090c91ef22184078973713713de669f8a17308e44f438d8ce328d2614c66490a729e6510c3a08d0926ee4e6463c8c4b142a5404bec8c572fce4c54bf18cd923d24e7c9bc97df14aa0904a7088ff2f6a4a4cbdd8f79228231b49c197e519aa47c49c590892fc2363ca2d8b9b237258e4bcc8c3f18a631a489197ed19a24eac9d2908b2fd63dac7e48ea124f6049474989011b86287c47d8e77203e4c24a598a1d1b2e0c9ca7b962b2ddd52ce69f8a17308e44f438d8ce328d2614c66490a729e6510c3a08d0926ee4e6463c8c4b142a5404bec8c572fce4c54bf18cd923d24e7c9bc97df14aa0904a7088ff2f6a4a4cbdd8f79228231b49c197e519aa47c49c590892fc2363ca2d89011b862e6c8dc96392f3230fc6298c6922465fb466893ab274a422cbf58d8b1b4a42f47b5814721923f2475094fb2b9638d47498a1f11f639dc984882d2d4a568caea930b22324c3c98d9099273a52cc8819375220e13d49d894d1053a43bac23cd3f308e332463c8a171eb2312c38d8a152a025f6462b97e7262a5f8c66c90a719c647a49c9939929e601fc12094e111fe5ed40dc97bb1ef24504636938327be4de4bef97e519aa47c45cd91b92c725e6461f8c5318d2448cbf68cd127564e4484497e11b1e516c7b5893b29f642a447d97671422240488592c128863a847498dc3143e39dc98495cb0c7e45245e795692742037407191192c0a55ac50e8d9521163b5cb5297eb217a568c6c595d51b3e4e246dd912f210e4becbed8db7225a4424bee96c51a124004a4f97e9283e440c9ba910709f63b641c494e8ad8b262cafc947f1371443eaab802f01a6479404a815d143e015483693f51e36443c07097c0a583285403f927b0e824a4c12097b52ece5eec86494e910c23cf44dc925b30cd53a6b908a11048201fcc2d91710d5a53a492d89b92b43452442f93f701c63bbc50e92651fca5a3cc1a95a0a217285c7ac871b142a611c26b97b49eb3611ca79807f1202287c50b824121c644ec8d3927b25262854bda90c909ae5e3404f8091012a56647ac5847a9e601fc4808a1f11fe285cc2989390e42611c12091d1234e49ec9498a152f1a027c04880952b324acc8858f5980fe18fc8a48f592c664fdc4bf80e31dde457c50e95392f825c4a885c4cd09ae53a40f852b3a162183c9594f2189260594a9c4fc98e8e3f22bb3c07f028e00bc8f297672f753f2650a807f049a4a4c86197bb08f61324c335669848a49ec83084bd26a953ce512851729e542363548a9d0d55482e5569442a9e7289450b824129e61c8438d8a1500fe482c84696fb0372098c98397bb30d2135cb9089bb0d561cdcb34508d942e53cc390872500fe1c6c50a8cc9189642341208e9326124b8c5128d3f30b623ec47f8901143e370c2898ea11c6a4dd4b4b81b904c64c1cbdd9869097e56342bd8fc929d1563663c8a152a025f6462b97e7262a5f8c66c90a719c647a49c993990372098cc34969d18da4e0c9ef93792fbe5f9466a91f1173646e4b1c9799187e314c63491232fda33449d5939121125f846c7945b1fda53ec854807f179e4e8488c956b21165faca048e271c524c5c279958d2ae641d4acc8f3b1e413f2650b863f10be15ec311873128853c8663c8a152a025f6462b97e7262a5f8c66c90a719c647a49c993991b1e516c5cd91b929f642a41318bcf27424464ab5908b2fd650247138e2909e60e9c1d290df02f2058c0ae80c9024a60fa92fc037143e3cb41c48f3b1e825814bae82db24be4fbc090809b1e4242fa905ca1729e61c8438d8a1512765ed2a79d08d0482289489d913d29e6144c03f920b136a26ec447947f20821a94354905d1f01482ec2d908d142e289412094f32416144cbd5807f227a46f4bfe8a1f2ad2370c5e78e9326124b8c75093752d2e44ec3238b9b1c6a438c93d8fc91a7e31e447a88ff229225e4820897f2b46545c7c0915f215e610c98a8eef2fc6287484797131896575419183292216444cbcc909d18ae31b49c197e519b6)) (q (ReplayFast.packedGroup 6 0x312c35f86bd262634fc63c985b127624dc49a90c923b24aa4a3381c5038605245089871228242bc98a97e319b247a49cf93792fbe416450e83ed006e061cba994b50d4e581c50f8dc123ea216c81791ff12ae5d74a1685cf216a44cc81594f90c462f3a817ca172f7e611c7f586a70d82289428991f520ba496c42d83ed1a7e3424a488cc918f242bc98a97e319b247a49cf93792fbe0524c388a1129f62e6c28b8e9326124b8c75093752d2e38d462586bf0d7a616c7eb9025112643e4a518ff9133a52348178623179e53e489997d72db20d84a63502f848203947d58233205e4daab03ca1d006e0fb412083272a5a10349b490811f1a4daca1e91b101c6130411954b58afe287ca9794b52c0d416669f94911992429ca8d8ce1142e285439e8d0926ee4e6463c97bf308e1b0451285130a2e24d4120807f12764aa48ec8149228242bc98a97e319b247a49cf93792fbe312cc3897d918ae31b49c197e519aa47c49c590892fc2363ca2d9467142243240e1893729f61d143b18feb17363a4c98492e31d424dd4b4b8e350d7e1af4c2d882d1ec646d489a8dc32f5a54bca5a96070d4e4994a38916520ce416482e905f136e5b3c6d6884d179e467487f853b0a62418c90b972325c21f8ca14560798f242bc98a97e319b247a49cf93792fbe42c42bd9606af5b429c9bb939918f242bc98a97e319b247a49cf93792fbe312cbec8c5718da4e0cbf28cd523e24e2c84497e11b1e516c76b90bd14221b04b4b86bf0d7a3654bd686a724ca51c48b2906725f2417c6c48dad1b3e36e46da912f275e5bc47138e29226621e4b6c57ad9b2a31e462597d918ae31b49c197e519aa47c49c590892fc242bc98a97e319b247a49cf93792fbe3b5c50893730d7e1af42ba857b25f22f3c6c491131b3e5e646dd912f187e314c63491232fda33449d593a521165facbd68e271c5244cc43c92b52db2467aa8dcfeb292201fc50b97bf308e332451286c10a2e3a4c98492e30a263a849ba96971c6a2a5462593131a7e09040dc97b5257243249db9197143e370ca79958d143a1c14b0556b7acee28427f5d49100fe285cbdf98471992289436085171d264c2497185131d424dd4b4b8e35189634fcc2d86a31202287c6e18feb0ed61c6c50a8263048206e4bda92b9219261a4ac684bf10be188c4dc873901ca08d27f5ca172f7e611c3608a250a2e144c9898a952eb2287441689011b86287c34e8c6111fe23d4351949100fe3a4c98492e31d424dd4b4b8e3518961afc35e8d3f30b63fac50a8ce12d6e44d4ad197bb274e511c31b863f179e0904ab4951b2c16423cb14894b14224994a518fe70a6a14e42978fe1234250c444e95d31fa5546e071824129f6332463c90af262a5f8c66c91e92fb2315c636938327be4de4bef8a1d00fe24ec49b90c928ce089c50892651a1214e4bbd951aaf771b0428b97bf26262a54bac8a1d105a44d4ad186a30d3a407c35f86bd0ec61d1412097bb2e0e582caeb970f0e02252c50894a321ee468444957bbaf7e616c49d89ad28ce224c50892650fc64d6a7f5ca172f7e611c3608a250a2e144c9898a952eb228744168901143e1a7463086a3292201fc6648e9326124b8c75093752d2e38d435f86bd1a7e31e4c2d8feb274e511c83695570c6e18fc5e797bb226a568ca7d8263048206e4ab497672192037c06b80dd14224994b1497c10a720c8c8998a2722b63d5c83857bb942e5efcc2386c1144a511c31f85131202370c50f94911992145c749930925c63a849ba96971c6a312c69f824103725ed4ac697ba9fd7285cbdf98470d8228949898a952eb22874a4885171fd61c14b05893b2f693fae50b97bf308e1b0451285170a264c4c54a9759143a20b44808dc3143e407ca488cc91d264c249718ea126ea5a5c71a8c4b1a7e09040dc97b52f7658ec7f5958ca923285cbdf9847144a145c390978f2272285cbdf98470d82289428985171272465c50f872100fe5e3c54a931330b61bd4aeb8a112922454cb7d9007274e511c8a4906d21ae25fc91c8a150da61b54c1b5239a2be071449c8721144a1bfca798a1d2e260c8c91c826328265aac86f5239927248e4c0954f3806e580a803ca172f7e611c28985171272616c54a93130e425e3caeb949120421bd48038a150df61b54bafd0b512fd401e50b97bf308e1b0428b851330b62a5498987212f1e24e4aeb949122a61bd439396fb24f60714120823501ae037c8cb8a1f200e0784baf818d2f825c3a803ca172f7e611c36085170e42144c49c985b0dea071454a93132f1e575ca4891530e4e5bec12086fd21b249ec97293cb10c228448cb8a1f00fe07c4a979869143a10340cf882d2e1e1a9c80393d0a9231c8449c86f50d824c4c351975911ea287441692652922435abdfc51d13d228927c9ca15046e4d547c997beb08f5a04c23578da6d608dac23d8472e425e3403f94f31ef2090425681e49ef301fc8d286e90cce2854120913d142206e47bc5847af1a01fcc2394f3142e147c35586a52e660904bb7944321c651a4307896f2d755cce03f985b234a5ccc50a8fe9219e287412081b91ef228448b492bcae67469403f8a1728d244f4a2186ed24f61d049498f212e6609040f89369033e5bec11b54d1805603327e4c0912cd14c9685888610c2e5b7abc6d84729e6285c03f978d0e42) (q (ReplayFast.packedGroup 6 0x4cf4a568a170e424f1450e8a172f7e511ca2c927b097608d407197a301ae58148d8812529894f16a34863f269e5812ae1ca170e425efcc23950d1fd64c4cc2d882d2c165c1c8208979128644e4aeb88cf0dea570cb4786dd1fce42e43519264ab87616c50b97bf308e5434390882d2e0e4c4caeb8a112b861e2442b93c4ab87285cbdf9847049a01fcc2d950d0e4220b4b8391390dea07149f081f102921b042898a932626575c508960b22be3facc2895c3209e511c93d89d32a72225494194a3097661b4232504f942220b44bc88cf208251a43b195f524ca3f148278fe7254e45ec35394df13264cbaae1c721105a25e446790410e821b6c36c9013274e4a9c8bd94df2bea570cb69550d9fd6285cbdf950d0c8a4954a608a14a2db21dc3f18894a03b6114a91917b203a268c8c754c1927224ecbda52a981be066c11c5071943a54b4c18983d053a3e547cc9287045d402e191983eaa1b3fac50b97bf2a1a1d1c805871b288d40d62068464a017402c50b97bf308e3faca8694690c6e1dac49c903500fe332431f8bcf0e8e24ec62586c11cee1afc35e93131a7e4c24c2d8945126e24d48a496eb2bae2844838910729f6090495481e503d65c840a481c52a0a61c48a094eb285e5d4c0c38037143a36547b1956901c6089c68494c10966033c8b69520a9833a84ae58b9b18f25efc74994c126ea440c7f0973f256a38d4b114fe18d46568c7f09264a0e324e450b97bf308e54347f5807f201624ec27d84f70a2e41c40e2824103d541c63b5946900fe45244a2897b26265bacaeb8a11126a18fc31b874712761b04a75942f04823e94822985903ca5c840a49753030e00ac01a8037143a3d8cab480df01ae08848388a2720e60c8c90b970f22ca15d4ba5500b927224ecbda503580fe1d1c49d93132f7e616c28f8513049a6164a3381e5128a45240e28a112e4205244bd96eb2bea40d4bda94eb285e5d4c0c38039006e4fec8058a1d1fc2596c8c7905729bd543650a893b12725ed29ead0b10afe4f5450f551b806e091403e9279261957ae35186a114223cbeb6c92649e5b3cb479780812ba1413e7e28fe722f6419c82795ea9fd7285cbdf98470d824c4cc2d8a250a26145c54a8feb0c8a20cc392944724f6546c8cb970712fe25e450f950d27521c0c4a585e70482524403f95d70072481c50881851e061594b908149143a5eec193952d136a432cb7d90b9081a218483a90651f1a4c448dd943d039e0a741ad9354aa1b285cbdf98470d822894289951b30b62a5428b8feb0e4a20cc820897f232e287c50a950d137625e4b8392850c8a511c93d86bd2626575ca798a11143a159446785e71fa240740509499217248443958727131e3ef40b38f812f01543639288332e0e19143609313203e1a8435197592b465c4450e94a3300a224c80b91a12bae563eac78a10aa3701fca8d972104824762a8dca172f7e611c3608a250a2624e403f8935126e24ec7f587250c8a511c93d8833152a4c4cc2d951b27525eec3a282412f6a4aa486491d928ce07140e18149142256342f380390aca158450e83ed2a1a5d4ca1696071292287c42d8fd72a2a57c47fc9216ac0f28741f6814904820c9ca96840d2c0e41943538f8d237650f417e80c722e156362e485c7256246844db90251131546e49c893b2f6a28527f5ca25142e5efcc2386c10a2e3a4c98492e30a263a849ba96971c6a312c9898d3f18f22e6ca488cc900fe429c7f597210d361a84a568c61143a3654857882d262a5f8c66c951b232e26d44dd90cb143e370c4308857109a2f3cac6871b256a44d4ae7970728ca40e4aeb8185031a444c508802b006a5e647c0909d2106263c82d8c571a1236b463694fb04824c649c190a9257245649cc97e52742338466a911d23d247c4629939f27164de484497df2fc2517ca318e271c525f5c1d283a708fe60fc77192daab1b3facb90949100fe2854bd6c2412571546e7f5972100fe09048ec4feba92201fc50b97bf308e332451286c10a2e3a4c98492e30a263a849ba96971c6a312c69f8feb2a361c6c50a97ad232e432c50f8dc304825ed4ac692b8af5b524450b951b0e36285449d97b4aa373fac03f8a172f7e611c51285170a264c4cc2d951b274e511c8a4863f2f5a465c4da970712f2287c43095d704824c94799956901c656f450e947130695eb650b97bf308e2894a8d94470c7e18dc28b949100fe4e9c8a48feb19922e6c749930925c6144c75093751c6a4c4c69f985b127624dc49a94fb04825ed495490c923b2519c50a8ce1038a070c0a4987122825eb41f680372aba5cbc0c3907d2ea65b447e39430af5b284450e91351ec655a41138d092f5a370c8fa857f0d4e51c482e9066a56b4ad48318b810bae2e0aa8dcfeb292201fc50b97bf308e33245cd86c1144a145c749930925c6144c75093751c6a2a549898d3f30b649ec3b1951b142a338439e94fb048241648cb89b521965bec50f88612a2e0fb401b94ad064e54b40c3840d26d23e349dc897f129642e483a9311039e08d40719380aa2f465c6e1873d1a121d149898a1d105a582cb83904112f21c044a595d7119e30dc85c951720ea5eb282cd491142e546c50a873d048253ec684874519c25efcc23876324f63fac03f8cc91736289436085171d264c2497185131d424dd4b4b8e35152a) (ReplayFast.packedGroup 6 0x608e7f58939048e24ecc1194671421608ebdf8feb2d8e146cc11898b126a285438e90d3259240fcb4d903cb0475b1cc118feb048e093cad256fb8a463faabc8c08b028e5eb27b6cf6d02825e42bc6c24f03725e32c11c72530455e3635594bd2f19554625d9282a59328943a792c8ad8f3fac292807f1fd6091cb6381272f7e5544b4d96fb136a56544308fc32e425bb451291972292432c50f91c5255a285450886672f595bb628d8fea9f873fac09397bf2d8e5544b4d89b510c201fc1238fc330b61a9c28d8a25232e432c50f95691e665bb40718a112b42574487a8a1caaa3148c7f55485813e5212a57ca1100aa52ba9abc4bd26ad5b1e03f8feb048e5b1c989893b024e5efcc2d893922b207aca33972102920714aa8851b22925ed480e907b042e565280eca25142a251449a893714224c4c3b686bd0d7e1d943b896eb29d650bcba98fa5030e00e401b8a1d22da40747de85cb2f8e4feaaa8c5231fd55b1eb63893b1fd6049cbdf824700fe5a6c49c81e503d6519cb909275244a071450886ab0d4a287c8b8947f2ad20e0c4db8eef24b6417450e95952292146c2928a252aa24a4c50a89450e3625ecb81942ead8f148c7f556059e5a00dcb0280752d8d3faebdf98471fd65434ae192ef2f36285c360851f2f7e465c50f8a1d064e616cc128a150c8a0fac98993c322fe0d9401b94f32e420524c18843d294e0a8c93585e5259a42c435193f310c226d2935ca17288e5b2c1209832af37285cbdf984725de570c7f5872530b6285c1f59313304a285441786452f7e511cbcd927b2526129c9285833829205049498a1524f6460c11b967130654bbe50b97bf308e1b04c2d950d2b863fac977864524aa1c94a23927b142a4a4c8168a1d07da49ac98994ad006e05240c39283143a0fb450a9197250a287c928840d0172027c838502d942a1c9498988372c165c1c8af92512f37575c0508a110aca179a977ca170e4a1b0498997bf30b62a4c3228833304a4a148c494472e0e285493d874113a6225412294a308ca4bbcbcd81b9230640b4a8552efa4f6285441986450e4a179c05092eeab8754347f58a172f7e611c36093132b8628543a38f2107d6145c28f9197143e01fc89c8a1d22fe0d9401b8fe9064e05040a48ecf243643c40908f8d26d21034793952d08423e5c85f93f310c203f47c389b4a2735efc50b8feb2b8628543a391390e364e9a9e8c141038207ba89ccfeb2a1a570c790824122724f44b9084ad22b14f4650b97bf308e3faca8695c31e42147cc2d97390482465c50f8a1127a2565c93295cd095a616cbdf8a17308e3faca8695c3142a3c8428f973900fe090489c81eb038607148cb8a1f14224f443a395693072038c06480cf00724b343c6871b2e620e249f85139af7e611c50b8feb2a1a570c7908a152e72284403f851f232e287c28b83eb0e8e616c89c95030e2a1bd4a3486d51fd2090450e93d12b2e4994c16894f22963f9a790ca17142a1d1cbdf91c530a21c6c8ff8a1d274e4b3aae1d50d142e5efcc2386c1262601fcae183eb0a3e4cf48cb8f21143a52b41b280371fd25d740a4984924353c86ae18f21095a5ed2ae6c63f10be5784ae686229e43570c25697bf308e570c1f591392a1a3c847f55597904a565a790ca17048201fc0dc81f10d82147cbdf9197143e5ce450883eb2626616c41687212b2e1bd479090831fce499485886a327a215ecbd790ab24ee5becbbe950328464b9495491832f8240d27f3c82d1fce3f14a6f971d30593c8650b87210966090403f81b903e2052428f97bf232e287cb9c8a1130b64da49418f2124364f5c9d380392a1e433c9e892cd07121e3498155c380fe285cbdf98472a1a1b0498995c3218228741f694ad006e05240c3928302ba58e48cb8a1f064e1034b8785270a5251acbda925f21b558e6ae184d72f694306ae1807f21825c84bd650c1ab8601fcbd6985b2a1a20b48608a172f7e611c0a38a112b2e312ca808b9b237258e4bcc8c3f18a653ec85495c32f6a06e40a49197143e332403f86c126265a3c9bd8d9507da00dc19394f3152a10f499c84210a4e497caaa537baf7e3fac416916d142e611c0a3950d232e370c50f8ea12b96616c9bd885f276e58c4a91887b2bd54dee69f8c79142e5efcc238c4b2a025f6462b97e7262a5f8c66c937b1fd65434c288ce323d24e4c9cc8c6f27064f7c9bc97df28be38d4bf28cd523e2050436081492a0a3a4c73b931326122f3c9d0911926fa448cbf68cd127564e44ab5908921165f84bf58ed7217a52e499e96b1220e4dd4881940923de36b46d58fed1afa0bb4170936925063e247b890df245e00d412f92f0ad630904bdf84fb09ea61a486f9251081a057404f80952e1e5ac4194900aa9733a4c98492d107b205ec4c1936922be3fb486f94b904c63be2b47ca172f7e611c0a38a112a1a43048cb8a1f2b863fac41696a50d7e1af4c2d94690ed618dcb0589791286233cb4797b503ae4f44932958f26b64684af350c1ab86135cbda50bda17a43048768db8ab87570c50b872100fe5efcc23950d1fd61b049898a1d07da52b401b8141029207640e881e1030e057494193c5232e287c19394f32a5e10347ca955f28b251a431f96052aba41b4ab483832aea3b54978545983a2076403f8a172a06619ca2353c5943a0fb401b81872506)))) (q (q (ReplayFast.packedGroup 6 0x4cac10a9185005607ac2389120afc33fac12081b1024e500414d94032a965f8450894e504823faca0197e1142249ec9e883eb2b025a24946918503d6456479b8215029255a4862857b126e60a42d297db24c95396120863f2d1207ac10a95692b01422612093d107d63fac8448a170e321914ae0883329ca216c50f9255144a422cbdb97a8a9cb422450b87190c8a5704a7292551449539612093d11fd619141f5908b1f4e07940a497a923a6287c230982f2c6a28444b494e4a11724ec23891d3305d4226844908b10c2217c426885b10ae287c41981b11fd60fac8c292b10e320904ba893d1024e5004b33829b255a085493d8a11223207ac2f384710b424314c14508ba112049c38c81b104823fac7cf829b2d1645ac4da57e184825a247d3508984823fac0d88127280544661f591850072159499c911914393dee7bd92589f77285c12095951f760874b33516b84aa5e0c8b5571f84825654b8f8fbb042e4322b27c4952c9d5b6e7a69354a2d7289450a8945126e43248b596daac9f124c94397472c9e08e29cbd1b514395fb6a518892a24708cc7a69286afbf41d48c5540184aa0a6a8a6c86110b6453450f4ecda18a474cc1452e78b9e50b29c6cd97143a3424a7d93731f4230fc6298c692ff233449d593a52fde5f6463697e719b247a49cf947b214e4ddc9c6912719aa47c49c597ff1b1e516c9739112af3358d450e57e5905a25b450e83e9305d4486aaf8a27085244829b0c1bb037a4d82bf1c72b297544662069212a62b43148e992aaa2531c6c91f57e7afce44a2857d0af26294476bf39314a13b427462c57d9afb2315a9d0d3a122394c2e9859118a25344a4bf15315a62a5f8a893d1272fc94e0e9c197e4a22b4454bcc586bb0d6285ab14caa92c51537642f94dcae6b280cb9a583fb07e284a789cf131d99436686c8a14af8b5f1450f578baf165002a5bc9e9296d5d3e94b974eb0671d1cc19578f8e425e3aa24d44914495b1e50796c6b0d361a450a57f195265fc2c08ca9330213d367a68a24a49327dc924573d86ba5cf2776ca771dd94e569ca8a16ab572824ad54f6d9ed23db2bc3d0252f0d5db6bb68a16aeb323ecbac53d58af64f52a71d4e3142d42ae8558a12a56751a495952bd8af64af2b93d727142d56ee44495baa0a7414c50a506d824a41b2adfd5bf142d5c66b8c8a24aee349ecbb8572bae56285aa61c151298554ae2de952ab08f5efcc235379904e60b29cac73d21c5444e68490af262a5f8c66c94fb26e6444cbcc909d187e316463693832fca33549ca939f26f25f7c6298c6922465fb4668939727164224bf08d8f1b464eac9d2908b2fd6362c6cf8dbb225e429c98c939928be42f4bd391052b0a5dea8efc84d2562179abedcfc10c4544862109064afbb368c76b8d96a24b4494bf653af9b6a4ebcbee8db922425f6c8ef8e77275953ae0e2929329d545ae51285c7256245ec8b555ab906656aaa3dd3792fbd602e6cd980aad8f1b04b635585ab0a2842bcfcfed281146468c8979f28f64bb2be5cd09189653ec9b991132f32427462b97e7262a5f8c66c90a9274244746298c6f27065f9466a9395273e4de4bef91f127164224bf08d8f1b46429c98c9399143e370cbe556c78c8a1c6481f55e9942a4a0caf490649fd73fac29296c6b0473d44ae356c7ad8e3facc11907b142a5efc28d963d144941ee83d8feb2df65efcc1196c722de5a6c127824730b6146c512963d21964a147f881b9024e01fc7dd902d24a25fec05b80b9303e287a83dd6c70e4a3fac8b79313049e41eaad2c14725715fd663c956b29f65fd28b7cfeb0a363facbdf9823144a5becb63916f047a093cad291891fe23efc09395a69f7f26ec4e2877eab4b5b1c7f5823d049e1c94ad2558bab5226e28b7d69b1fd5608e7f598230a3628927a8ca1d06b63d4406a50d58aea1a2c3535823ad8e20ccbdf96c73046285486a96fb22de3facac58fbf2e7e049c989824700fe285449b92b10e3a24e449d90c92cf64fb2ac5ca152d8e1c7498989371fd61b0448f892d118a562c958886b109a522aac5c247126a5efc09394072b3e4b2ca77958ab04724e449d97b4a2df5b1c41996fb22de608cac697bf1fd651a4bd096c714d6285449b973f256224e4a348645142a1c74123893b00fe4fb2ac6cfeb14d63efcb638a150e3a3fac49c8247126e24ecbdf958d024e01fc864914527d93efe7f597bf2a95608eb6398232f7e45bc50a90d51fd624e4123893b28ce146c50888c511f628544a2871d126a24dc4908ff12596567c4c39829211a419c7ee8fbeb0475efcb63916f142a43547f59823124224bc96589a31125608ebdf96c722de285486a8feb2df624e4123893b28ce284446288fb30463fcc923503f8e8e1dfa7f9c4f12d8e285438e8feb1272091c49a893712765efc846958d26d608dc093807f22b20714b908ff329d6276444c5247af7e5b1c8b78a1521aa248449788931346491c7dd4ff1a8d21914ad3516f927224ecbda578d8d5606e4127978d22de08da7f7c87b10ee28a47f78ff0b0475b1c41996fb126e5b1c7f597bf3046146c81f910d2186285438e89450e9e4ac4b5a86e129d5430e7f58939048e24ec0dc90c2a07f3facbdf954ab047608c989898b2d8e3fac360903f142a47ec3a792c509f641ea81fcfeb1272091c49d81b92185) (q (ReplayFast.packedGroup 6 0x3e4a9bbca1f0292050450a81b904823faca8c826323a661a404a809b013e024420697472b325f0c0718f1aa23b06c469f8d092246338c6648a1518f25404bd68c4b2fb2447466c91e9273e51ec8539377273253ec9b98a1726260904983814902ee56fcb408b9b237242a488a8c3f18a631bc9c18cd523e24e2cbff8d8f28b63a4c49d91971b86287c0c081af03660504a82979114225c840dc8e771d423fac89895cb23ae218442f8bcf303a4df4bfc8cd127564e94bf7969128d20484a218e352f0660cc8e6979501365024c1f910306464dd48df9107081a61a2b48c0c91e924fdc79d9286a3af24ec4dc89b524b623fc844946923ae510a844c1b9048203247a48f3b250e4af47ff86acab7f285c49d8a1503720904239964f24f656fca2194690c7e543ab27ca152c9e437a891d123211209047f593d12d225c7c430885f10b63eec50f871b2cce223c8a48127105a511c50e874707da0c9c9cd8a24accf216c50f906d0e36217c430824127a23facb338a252eb20484bb8962302920f8cb80818d030a461478f8ecb085e60fabacc86110be216c50f9667144a1c6c12093d11fd655a4b6f80d72eb243248ec82150292588abaccfeb2b9e4b448c2841d2a5200ac99c54bb84823fac0939400accf1c6c1208feb238a1d1ca1790c9274e599c10a829aae3f422489196912e3e1c6c12093d11fd652ec41a9149105a209ca3493a7143a1d1c1f6975d006e52b45128187029208048e98461305e5d64a518957219224d44db81c52ea64b9cbe954bba112448cb48971f0e3609047f594bb285e28949c6814907c65dac0f781e523b25c3c0e1847f12fe465c4dc94a3143e496cb518893291651a48c59569042a4bfa9c6d08922465a44b8f94bb285e289469f871b04823fac9c694472f065eda9c6ca2504824f448e98ea121123a4c7f5913125c64dd4b4b871b22465a44a34863f271a461496883d92c76477483281eb2dfe10347e5538d8c7e2f3c5cd82411992287cbfe893b126e24d49838fa72dba61c46258ce118f228447b18e35271950be38d824127a23fac8e2874721a62514c2c893b23b224d49d3944725a207140dc8fa7029218fca178a112ea6061c01b8035005628747b19569230a037c06b9120a9775a44b8f871b04823fac093954b05365a2ca5d9401251a49ecab18a251276432449a90d3128a3e9c79b81c5042a4b44b07942f1422061c822965520ce55a47ee904aad2309049e88feb0e3a20ccba896911f3e213442d88572562287cb3d8a252332511cbc1962302920f8c8ec818512fe00e44a585e72bae56e2b11d1d32c465d5a8ccc2411fd60954093829aacf74714b3d90c8ac4328948e9962123313e7e38e969104823facba888331f3e4954a238a252f065edc1f1976b2c315ede9e891d32f6e24ec7d38a112e4a588e1ec96eb20ca12fcb2f572588c24614b1a93219ec628727cfc71d2d22049c1208feb1f3e0a6cb45916b25195a461208feb142e4cdcb48916b2641448e8448e9304823a847f59131262606c450b8d3f0e36469cb4090e3237a5704a849779144a4b8c5cd87430e8a2f3c323914926ea5a5cbf08a1f2ad2038c7778a1d1b2a448c4268885229a5c9471a8e292c4605248ee81ef23b25c4c112897f088a597ab11c8570e3654248a48c7904823424664962323ba4ae44678ce1189661c4b6e9112ac4731e4a7d972102ee5f446258c3520765b74b115123a1124c4c0d88a172d02090438d91bd2a125f8450f956901c63bbc50e91492ef257047f59123029247748ec9713088a5eda891c1b1142e1c6c12095092ad2038c7778a1d226a035c06f93d12626469c51297792b8229a47f591d32f6e24ec86491d91f4e071411082252e42060450891231e9a4c04bc280d307125cec959901f2b461ab4be18fdd013a5af2bdbc97f1372496cb2f57e1a44a4764bfe508984820fac9e890892fc2285cbdb900f1e62482c42d8a1f2f5228943a3871b274d3b8eaaf91211dc660fac15c3eb230a484c01b982ab07b461450e836524261034c1e520ba1123cc4a348241201e5f84bdb93d11fd6482cb9c8a111d92285c1f5871b30d62894bab91d31ec61184bf297989d930fac49d9689232e407c50f9483263a20b450e4f318482403cbf097b727a20fac7f58f3110c2217c42d96332dbe5cf49fb8a1f00a6033c06480d7230a3b24890500f829211c48ac4f319fd22874bf097b7142e09049e883eb1fd63cc431f900f1f4e456450881491ec65ea451287470e36511a807ca170c7e0fac84596892532289480f950713121d1c91194a52886403ca3e928b24865ce4b2b95ea9e633fa450e97e12f6e285c12093d107d63fac7988fa722b228440a48f63230a41b4ab480df01ae60e489094b780560322798cfeb127611cc84596892b02543c5128f3106ba1d1c0678945105a1c6ca5b80a3286a3f7cb3f57b7942e09049e88feb2626482cbed97b72f061d1c430885f2e7a4fdc064818122b207bc23895812fd708947a6520b942e51a4905977eaf6f285c989824127a23fac7f48a1d2fb65e0c55687472b8218fcbdb8fa722b228440c08f63019260e4ab457b788e24a64ac0925b1e995f6e50b871b21c5560649d8473232e571c50f57e1824e3fa450e97e103623fac12081270536094c9e883eb10c2217c42d96332dbe5cf4b338a1f00a6) (ReplayFast.packedGroup 6 0x24ec89195c5144a465c50f978308e2049c79c5783a62612c4252847308e224ec891979f1fd6465c50f9783142a4f9480f81b111f65a040d981af00fe4ca43a0927b144a4f74aec90b72a3a450c50e95731ebe20b444a94691e7d4ca6891979f2d0201fc80f893b232e287c25884731fd6510c871946912ea25dc99492cf219e033caab8f3f00722874ac080952ada0e0cbe2953527c6528caec952927e54f96891979f09625e0c49d9313094a11c47f58fe32122571451281b122a249ec9ee9142a2a3448cbcf96812886438ca3486370c8e2244447897522a24ca49678a110072287484693e327ca1e2cb32d6650f32404abc1d31303625db2ba0c0d3226f05f4a8c5581944a1d048429580a6bb2874824935d226d412650e88c72091543e1f596dd21153ce6bcf8645048e3fac8cd829b142a49ec79c86c107d65ea403f96dcaf3f5e7c0938a16ab67215c49b89b4adbb05040f78f0b03195e7e50b82471fd606c4a015693ad262892a82d50520ca5e7c8815199acba3f5a891c24122464664b6e95b311f61c6c50a81b92f2201fca8797b52f7a284486490912e420524946886110be1b04ba096df211a51a4a219783046e067c9b4928329e2437c0588f7f030d56ceb6e919922460904989871b142a06e4bc8807f2f6a5ef450890c92e4205dc91288fb24ea49cc84690912b665aec4309469024e0494933944301c65e0c8e68237032a114478d50858c7e510ab6ed19904823fac50b96dd0e3a28540939084a333448c47d9199142a448c12091c92dba01fcbda97bd12765c8494686c12efe53728e4d199142a448c12091c9201e01fcbc6c83303724c1c95c90c92e42608484889790d82232cbc6500fa392466450a97911422448c120807f142a06e49e8930708e2608484886c1049e08dc846819f2bd147268cc8a1504823fac50b81272109466689188fb233201fc8e491230d82466403f91c92246403c1208feb243e1dfcbbf978303620a6a807d00f233201fc8e4824127a24efc7f594690c7e452486995cf12f6477451290c922be5c840a497e129ba287c8e989b72ad2496cb79500fa33201fc8e482411fd6403c89d877f2efe5e0c0d8829aa01f01fca349149277e448c8cc807f28d23fa450e91c90c7e090480793d11fd64a3cbed97830e8e4f3449d946722b207ac50897211ec65d04ab497eb2e754f3650e93cd0c7e51a4939975b2d76453482b8a1120923e02947d19900fe472489193bf28d23fa450e93cd04823fac3b381b1251e52ec51292331276519c8ac8a112e425374a7252338c7e51a493996bb229a48ca8ccc8332332448cb639821144a06c4a5d5199a332285c49d82411fd601fc09397b522d643428ccd3bf130a25145129123304206c48cc53bfa77e448c3608241277e4c4c7f58a17024e500a9dfd3bf1276448c12094671422559c03f91592e4223ecbbf86a5257a473c7a4556780fe448cab396c7144a608447d92d1277e24ec322824128ce28440f29225143e5c8435282412efe52ecbe892bd03023ee47a853bfaace448c9df807f048223ec939975b27664284bbf8861143e5aeca3f93f7255a3ccc35480e314224174ae897d51f014efeab393bf1066448c120982100fe049c7ec53bfaace191489d807f2ace4b44891824111a6287409391cf24e64804bf08861143e4efcc1156dd80fe4722ab3ca17024e285c1208feb0362500ab27c127053551061279440a39309047f58a172b2a049c92d96bf21a2085c10e81eb127626f443091c8a53f221494f512380fe448aa7dcf8f22ed448e1208feb22462854bd693070282052449d94fb266e465c50f964f20da559c41a9149105a048450e83ed2eba520cc1795f33062026c17e90cb1dc5559eab39123142a0904983893b232e287c83697ad02920504bc881b92dba4b441f683d902f6260c877906522be103486f905304c2097c04d809f01225664be282df05d24bc2b6ed123142a53ecb27950f1a7e559c7498241260e24ec7f59337232e287c83691b917365eb40a081492a0a31e40dc8ce31cee3a848989757305e289488395cb26ea440c99e96dd251a432c84888611dc6035c1308234adbb287c7f58cc9203e23fca8394832dba528c6ca96a31c6a2f3cbe5550f9fd6049c8c65567ac9e448c50a8241260e24ec7f594fb266e465c50f97ad029205041f5982f2ace26d4af9950eaacf557c1f5893b232e287c8368a150482218442f90dd02424cf4771550f84824c1c23983eb1fd64cdc49d89b5203e541ca5194a52d4651a4a87564fa2462854120930712763faca7d9337232e287cbd6814902825d44b2788330e4a5c1ca239757305e60cc51250dd90be218449d9197143e28540dc82412b0258ccb6f93f7092a014c06b9788ac9f448c50a8feb29f64cdc120930712765eb40a481b9049e593c41987252c764a14c1790dd2ace5a64941564f9fd628548c681230256093c99b893b029205040dc824107d611ccaf4982f2c9e107c954926ca9f7448c50a97ad02820524a828c7904824c1c49d97912a0206e473b94fb26e634247508feb2262332498981b114d206cc0d78177142e34fc6259197143e370cadf8e932d022e6c8dc90a9222a30fc6299377144a441cae5911d26ea20d48a4882d103a4de4881946902422874c189585288638d4193829d26165e0cc1991bf26fe))) (q (ReplayFast.packedGroup 6 0x510c39595d7211a2842956d78322465e7c49d8feb255a407c47f88fb2d365db450a807f253e0524bd652d78a02140cab9529fb05e4a7cb29841d26d24b5a94fca250e82262c9169443253e26e2956d783224624ec79c92ad2eda285403f904702925eb2823c93b22463ce4bc192ad2d0201fc8a4976d142a571451289bb131e42448cb8a1f1fd6411cb0696d7259e5574ba2898322be57b4b4b9142ac1b4d74c205697883a10949b492830319411e891893b1e725e0c956976d142a5e7cb40807f2aae5714512928d10c2432c8489197143e3fac77d975703ae055c0c652ada2465714512979f251a21848659197143e3fac123919b255a2854508871b2c5a223c8b895cf20821a94354903920255e0e89181b12eda285403f978302925eb2bc1d783036234fc891976d19c63324abe88fb18f242bc66c91e9142a5404bcf904728d2312cbec8c6d270633548f8938f28f6510c3a08a251d423ce47498feb22624b8c9ba969724f65a0471a8121214e4e4c9cc8b9b2372519403f81af036623d480f893b232e370c50f960d2c3657648df8323064e28746ca882d28be225444996a310ae2f3c7d08c3f18a631a4bfc8cd127564e44bfa97ff2fde3b5c6c58d9f241249647b28bb327d642a40e595fd303a4c3c98d9099273a421c97d980f275e389ca3684ff21bd3d9650a8f651e36532401581630312073ca8c54c9944e532477097d71e825f1292cc82d144a287c49d971922860e8c1cf919322be125c83a898320c2537c79d8f4120ee496483282e925e25344513561b942a10748e9842526d24a0c90781bb01625462b06ca2528d2448c8cb8a1f1fd6218407e89b929c2264492d91d31e9a5764acc889320ea42d2823d783036234fc89188fb2eda5a0450a807f203e24ec8cb8f39208e58344dc886110be586c0a497acac373fac50a81b3035e01fc512961b1b2a338c6648c792afa2e6c8dc9465179e3e84a808c3f213a31b49c18cd523e2312c6298c692ff233449d593912ffe5fd4bf78d8b1b3e42bc66c91e9271e51ec50e8ed7214e4e4c9cc945f1d423a4c89892e326ea5a5c6e18a1f226e46fc7b49209247a4fd487e81cb1e365d02904d6c305de59246d592089ed3287c03f955704823beab06c93b1e725e0c80f81b111f6411c51291232eda2854bcf968100fe555c8a481af0366465c50f8feb134e496cb068f6929aa3ddc9b2961b143a4a04aec9719237e0c8cb51948aa5032854aab81af0366287c49d844525024fbcb6195292ada232413580d3130605f48af91fca6cb289450a979f2d0201fcaab81af0366287c7f58a4907064f1c06980cf02fa54640e581bd20c24d948d18f43242209aca089085088a10b4ab49641287d583679c893b2f06407c0d888fb208e448cbcf968100fe45248cb960d0e66421289bc07f035e06cc50a844523a640dc0dd90ef226d586eaab8a1f064e3cb4aae961b08d20254a94560d836234fcbb68ce3199255f447d8c79215e33648f48a152a02312cbec8c6d270633548f8938f28f6496c4d38ea11d263fac89892e326ea289403f9557214e4e4c9cc8b9b237206bc0d98e77203e287c5e7960d2ff233449d593912fea5ffcbf78d8f28b6581477d81d70396443c9b090ef226e5764b8c91bf0646522ea4583a7217e289cbe28ee127e944de0d781b3142a111420e842d24de4a0c9789518a6c30c9c01b96fd241d58166c78d8b1b4a01fc50a8a1f07120e0c71a9605278e36540699361226d411e891976d142a5e7c03f9149232e287c3a0898b210a510c4dc888510c2411c9ec81492f594f6650a82411fd6538491e91d32d8646fcb5293d8a08f218482396c32dbd5e0e891979f1276465c79c9091251a26ecae2886103625a04bb68a152f065644a348eeb0242510c93d872b00fe3fac223845d08a2423435586a92e32450c508972121625ecc0178f5d252a49340c490611e463c4aac8d1232f3e5a0403f976d142a26ec4c7928d10c257148cb8feb2292555c5128a1f036606bc223845d08a25c6481b8a1126ba3cb4b02955d2b220e741cd90beaf0706c449d912313765e0ca34873328855e0e0d891232eda285403f978302925eb2bc1d12303625db450a979f2d0201fcaab893b2196571494688612122465c50f82411df728947f594e1247a55a48e996c32e32420477d9065081a5f0a79ccf392f0611c449d91232f3e3fac8cb86c1143e60bcb65901f11fe541caf996e71e3e287403f908b144a4b243a0922d246e4e9a845c8f5127660bc238908b083a109483b95ad2b46537c50a89490e362612964c471144a262c916929925924372b65d6cb2f3e3fac49d978322463ce4360982f232e287c2388fe3229e57144c78a252116107421290772b5a4ce450a802f307a1c6ca718a11105a2244a6f898526b225243c59066ad975e7c7f5893b2f06448c79c86c1048e1db43b896cb144a01fca874f39af0611c4bcf91231fd63ce48a8901f11fe23ec2339093144a48b48e8923792c648da849d1232f3e3ce449d9197143e454447d906d203e3facbc184672eda28542528471212610bc93d9328a2a3448cbcf8f392eda24ec25884a508e23fac7f190912b8a4544512927b27ba450a79ccf3911f6552a79cc24722465e7c49d978309623fac8a795c5131e289479c932b00fe049c01b802f229228449ae950e9e73) (q (ReplayFast.packedGroup 6 0x1914392947f26260864b27547fa11a1a943bf947f2fc55f8679c935d048e01fc0f591231fd65f8498982192c9d5f8679c935d048e45640a481412e4201fc093914928ce284485f91231fd65f8493a86a5143e06c48b8947f2ad20e241c190c7284a3bbc512818320925d5a9aed1231e724d74a3494e32f6a2852ab2d5652e494d7679c91232f3e4d7439293a92f6a28529aed0bf22465e7c9ae90e9142a538c39e9395297a4434512898b218e25149b6510d828e28440a481412e424c4cbcf9123142a1cf438d807f229242fc88695b31fd6474c89a8a1d07da00dcb7081872eae60bca518a1f126a216c2bf9753113a1a9cb369540a26b051c508814902825c84989979f22461c6c03f9149217e3fac7b1975707d6060cb8391351e9224d480992bd0d4d52f679c824122b143a679c97b4accb5994874535d9e72448cbcf86c1272a5ed450a50498d561a34824935d126a52f285fc8fb2a96448c85f946929c6285479c97b4a4c728540489262a17f42fc4d088fb203e3ce4891979f1fd601fc8a48901143e3d9c9688a6907d60fb41f18a1d21421c6ca7193a921a644d431f8a252b465abc83b82412dfe54dc7e581eaa143428450a4f6780fe42fc4d088fb203e448cbcf8feb1ece4e5498984672d5e05040a49536ad5f09048ec4f679e725ed450a50a19e725ed285fcf3900fe452485f92d107d6573cbda8a14a17f448cbcf8f39232e287c47f88f500fe452447d901f1fd642fc38d939526261af4b7386a10d3a5c242338a1d294642847b396af20ee5d5c9e09536ad5f23d4ad194df2d5d3d9e9ca93132bae284450e94e30c8e1cf438d8f670292475499c81e9031a54d401c81c52c1e4d644af90f6a1433ce4bda50bf9e725ed450a51e78282479abc1d06d203e474cbab95d908d206bc0c0832301a63d24b5192f12b3258ca79ccfeb12763ce496884af2f060fb450e882d2b9e285485f8247049e593a85fc93b1e7212bc96883ed143a20b4ae78a15224642fc85095c5144a260c8af90911fd63dbcb0d8263228542861208f3921420fb46ca8d3f199212bc49d979f143a312c968882d2b9e2854a8097d9224658ec39290bf28d255f463697e719b2429c67191e927264e648dc8b9b28ca3fac7b789832b16217c5e78fa1187e314c634912719aa47c49c7947b28be215c8da8dc3143e38d403f83d91cee3a4c750913129c241947f68c792ff233449d593912fea5ffcbf78ed728e63be4b0d89d52bb2225276bccc92a025f64abe8c6d28ca2f3c7d08c3f18a631a48938cd523e25fe466893ab27225ffc6c58d9f2fce33648f4938f28f63b5c8328fed214e4e4c9cc945f1cee3fac8988a2525c64ebc9ba8d9b2a0a3614843977b2c9257fcad193892f225752ac5d4692b16224c512961b2bb142fe49d8f39095e4b4485083ed143a20b4ae78a152f3e58ec392807f1306457c1ec8f6f22463facaab9197143e41b485f9091251a571486588610482603651294e12c6641948e996fd0646603285fcf3907da12bc49d979f143a4b4441695cf142a58ec39290bf0482217c430807f2d22060cbd6519b84d654a2c06d71922863c04c0650bfaf3e3ce485083ed143a20b4b1d872500fe24ec25792d12b9e2854aab9123232e287c83689b91316260c8af925b2f06407c7b78241144a3faca70930123b6474c135826929460c8cb8c889d2d4642fc51383a32ad248f406d9598a1435e0c79c84af25a224ec891979f1fd623ec4dd898b144a428412381272336285489495cf143a20d441992cea143448cbcf893b11f626ec4c590911e7212bc9688feb214251a4360944324f6110c1f69143143a457cbd850a1a2465e7c49d88fb1376262c512898f2122428450f8f39095e4b447f586c12d024e5450a807f2292260c8af844b08860fb422b906d22864d74134903714215e0e5348f38a72b1c6c9ca4f399e7224ec891979f1fd65e0c98986c1305e599ca3495f329c62854a1090af083a10949b4807f2f595086891979f2cce51a4af994e3142a3fac49d978326261b04c1795c5144a1074212936900fe5eb2af9c1272ccf5e7c7f5893b2f064c4c89186c1305e1af435f9197143e3ce4b33901f11ea23fcb4d86a10d3a541caf996e7294642bc20e842526d201fcaeb9339031a284401c90f72f5a285287bca1d0e36538cae7958312fe18dca6f90f712961b7c8d09421137222749ad957f1ffa1e249f350af9992448cabe8c79215e3364bcf8feb0d824c4ca8394a3232e287caf996a3179e407cb738d95143a34fc47f8c4b305e39dc6e18e931d4244c48538a25220e1d04ae598512d4a4dd450a8ce32b4654048f490772fb24e4c6369399270633548f8938f28f6517c9568b9b00fe575c8dc95d528ca428c7d093a1303a314c987937d224a4c6c668909927564e8c9c897ef2ffe3b5c85e81492f5942f685e8e351ed654148818f852b114ab63228725288d599ebcf8feb12765e0c98991230d8260bc79c95c5144a1074212936900fe4524b3397ad1429599e03f979f2cce4a32bc1d1232f3e24ec8cb8a1f1e723facbc192ad28d2411c80f88ff11f6541caf99483305e528c78f8329294a5a8c430969b2eda510c50a874124f601fc09095d7253e4cf451290ef29aa54a421797c52792289cab68ee11dbe4fac0e5944f1db1411e95694692f06448c49d89bb024e) (ReplayFast.packedGroup 6 0x2872894c93b12fe457c98057279e720934b93807f22923ce41268feb22524224b9081470292473c508954b2bea06c43529401231a1db43b88a25142a2514b75953708161054b0b81eb03864c32b0bc93b08da4712a9bc24d27a23fac233953713564c72844c07f049a471c8ac97ad127628548e28a25036252ea894c07f22923ce412693d11fd644a4b90814702922844afa91cf2112407c205927d082a1a941ec93132c2e285438d962103d6070c986562790c20e141c596552c4d4c3650f8f6310b62874b2a930d22ee18fcb925621a4fa102c49d846d08f6137426791c512fe28948af90e7260a588498094471e023c74133863f2a765b7cb198f491dce57eab0bca1f203e093403f8a112bea5ed4941847b09ba061c01c80372caa287442e884b10aa1e14a9d961729ad422679c807f229244a48e781471422052412693d11fd642249899865142a1c6c8e8920d2c222894a1783eb1fd2119c50e95371ec626944d5838d2165584625c91d309d658441c69320a41b1c6c49d846d2c7647149065865a626052403f91492d86619479c97b508da24ec0dc9313049a01fc9e88feb0e366164b83920da41a2892c32d7b51e721384268847b03720524126807f27a23facc32863f10be469c7a497ed250e58528d3c183263942268948147142201fc79c824d1fd642242368fe92f6a287450a871b29b613ac1c68f62a11344a479c824d00fe051c50895f52e421a94b619149239e05249e88feb2112285438d91a721c6536c512927b23a6597c4d7897ea1135ed40dc807f2aae09340a38a112bea5c8435286ad02924f447f5922509a223fc50f90891ffe41b40c0818301be035c8908466a39f093403f8147142257d4b9086c111f61a92894c07f22923ce412693d11fd6471c8ac81ef2f5a24ec23c81c3142a1c6cae791c52c7625fc512915f097244a48e9930124f65de410a944708ce18fc26e93f6a2531c6c89491cf143a0614986931323795b0e79c824d2d86285c0939726ace359c47ca8441250645dc058922ead4b21848ae96a4a6a74d4c5349768ad8701fc79c824d1fd65b0c41a9149105a51a40938a1d29c600dcbae8a1529c25afcb90814702922844b9a83ed299a4c4c0c3816503e607e494181ff24fa4324b22948313163e5aa66c149244a510c50f8741082a0c9c51291d3237d5cd68a4946929c6285441a882d143a5d7404888fb0d825cd4a6686a50e8249ec50f93d5144a5ca47b0961b28915afe126807f29c6285401b81ef03e64792b61c07f1e7209347f596c3024e5afc8d68a150e361cf49319721028e05040a48a112bea435435286a726261dc436086bf2aca07ac87a81c5144a262c4a294eb2666463c7d28feeaacb1c6c49d846d2c764714ab28a24a4c701fc79c824d238e47648e28a25036252ea8d6d6c3024e5afc03f8f39049a3fac8d69721028e2844afa86a52626093cb2751ad80fe3ce412681b903dd5b0e03f8f39049a3facb6194e3142a53848d693130d825c643af8741144a498c0a3814914225594b1d90f4a4c7093403f94e11fd645640f7847908f6137c26881bd23b55c6650a971924c65ed2bcccf6310b65e627cbd4d3143d4b1e275886122ba5a9650e83ed263943d6ab2818302f60fb41ec8f71143a49f425b915d09d5498e0a38a112e421b049898f39049a01fc50a94e11fd624ec236847b09be134427081cf24c63df44c594d3143e5b9c50e90f52d4a404c35395f527aa048494380df043e532c0bd97c108bd3df60a4824d00fe2854a708feb135226cc4808a1f20da4124a8396ff237e3df40bd955f218a419496384211f2e48bc978804d27e54126a51921ca4c7051c5088149142a28948ed956502f6498ab8ccf39049a01fc95c51db944a476c8e994a32e32462c44a51adad863ce4126807f29c62854a708feb28861d0439f927b144a46b4b908147029248945088a1f2092474c20a91bf29460c9c4498a1d136226cc87a86a50d56426c80985790d1a537cb325049944a2854a7088fb0d4a412435595f527aa5ca43469745272a4a247b0961b28913d867b096d530bd4e5649d846d09a24e528d6ca251e72093403f94e11fd6471c8ac81ef08f2137c26891ad1e9a474c96991bf2e32528c1cf8894a35b47649ca91cf235a4c029cac98322be4c02b61c07f1e720934a34863f2d864e54b84946703d62844b468f63143a4d3cb97568d871a5a328e8c6c1262626a44d789012a6e5c1c8c28a1eae131b0479c824d28d24c4c31f807f1fd624ec236847909be1384b1d9709247a4fdcb1996dd08ce3b9c8e98a25238a2854aab80d722414e56b61946900fe3ce41268feb272a438c8e88a1524f62894a70903128ce45649448a112e42052491295f50d4a287c4d788fb2bf25e0c1f59040a0633ce47f5893b08da11e4268897f22be4c02b61c63f28d201fc79c824d0e361dac50a96c3037207aab61c07f1e720934270923d21625b0c81897210d4940c679c807f049a4ae2b61c07f049a138491e84d109be11e4236893b2aae3fac47d890111ea287c83696c3206242049ae8efb29062874a6f96a51306457cc064efb80fe48f4b61906d2c665384aab8feb14d206040d78efb01a64bc4b528fcf14394d7603f81b903dd55968e997572ac93ce679c935d048e519c50891232f3e42fc7f5807f024e45640f597212fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce4c10934500fe28447f48667143a3d8cb7a9777247a48a49a69386aeef21841c69272b043090450198210c8a5ddc93d81b105355c9ea33824111f61b0441a972706c60d941ae807f307228743f593092a76495cab4967d10c242c450f965524e61a949e780d3070a5c843c390611de247dab93c24114066084322977724f606c414d546792723ce29d4c63f113d4c2650187eb2d455d7e4da975f137d4a9681492a4a2633d3c068575fa4b613aaadac6d52b6a5d7aaa8c86109c226d2adac94b0daa418a967d14907da58649675167a3a646fc2059304b0d328541319868a0772854352903b22ce56d4aa890dead275a4c89852e3a5c644c2b72c441088a5b9295bc17d02fe541abbad775256d584e8e28a249e2f06340c28f172c255eae50b87252f5544c689897bf2611527663697e69e9b12e40e081c31e993ce64fe8f38a5bb3c3c98057ed906a5fb2a7ecedb29fa118294ec24d253a0e2c2c190b1049a4a7492b838525b948864c794d29e9b3d348304f4f9e9e3d4c88d4f399e7248840d8949d2442049c91093a91e7209347f5953328ce457403f821703d5519e9108f39049a3fac0d8968b1e7209349d4922128ce284450f857f2e4e44ac38e88332e565b1ca5d8a25128a5bac3a381b11fd601fc8ac81eb27a25c840a481c529d65e6494885db08164b5495d8186a2bb0e3420a84eaa97706c4a5d56c7ae4e3ce4910912b03625274a5d96c714495cae79c972728d21914b955221ae4e44ac79c9825144a12e4b93912b0e3a60945128feb1e7209349d48833142e1914910915d09d65704bb58f39049a3fac03f9159268e4f4487a8a10a2bb3fac79c824d2e4e20cc895871d2752285c322922122ba28741f688611126528c51292852d4a118420891d302824562942d5c1142d4ea69d4972722561c7479c824d1fd624ec2368479250a58f451284b9242a0954a9993011e1e03b49e852159fd63ce4126972722561c749d48833127611b4942963d144a485425c847b142e5d5c50f9447144a3fac93d911b2f4a462c7eb57579fd63ce41269727106644ac38e893b08da4ea4b1e8a250972485423c92852442285cb1d847b082a5704bab970f255a0704c02927b22360e8c9aa5215a8d2191490a53a9ae4e44ac38e93a9024e5c9c895871d27523ce41268feb03620a6cba8807f043207aa94dca1f29462aec230965522ed5e6650f81b12d4a13acbcc929aaea35c9c895871d2752049c8958f3908da5c9c49d9363129658f4512871d250a20ccb1d8479049a3fac9d481b12ea25cacb1697bd143e48340a096dd01820612906ca2508f611e490691d3099e1184a0894a311262254bef95f6af7b09347f5975700fe5b72b16c6c12c5944ae8958a171e72049cb95512b942a5c9c79c8725225612f425d97bd02820524991927b049e4ab2991ca15250606e479c824d2bd2437ca65928512764c8abdeca15049a5ef2895ca151e7209340dc912b2692590a895cf3908f6590e50a9643037244ac92597270e4a191479c824d2b82460c93d824f2559590e895814714225c8492597270e4a191450a88331e7209347f595c12c86593cb238a25258e10542058a1f2a1615fcb2e8fd6ac9f5c9c32287252b8220cc0a38a1102825c8479c824d1fd6593cc0884150816287ca85857f2331593eb5284eaac8744ac7f597270c8a1c940a48f3908da24ec9429643106657040a0824d2c9e49ecb8c564fac9e4c043a092aca257285479c824d2f79590e89d96430efe2894acf912aa4975c9c3928645142a20cc79c824d1fd6492cb6181490d8249240dc94412f1a13ac9a48f92af1b285479c824d11f611b40ee978ca49323ec360814714220504b90924922761dfc355959f0d1a5d149a8981109d55b0e79c8a15049a5ef2b93d727024e285ca348f39049a01fcb6193d11fd6471c0a4921f30ce20b450e803707da3f24bda8a150e365dc49d3950930d64cb40c38a252d9249127e4cf392d865c9ca348127238e619c4168a1d07da20d403f975d006e285c0a4824d27a23fac236847b039e3f2438d9771274e616499696da9f9328547e493c726ae061ac33cf392d865c9ca348127238e487c50b814714220524126807f27a23facc3397b5142a1c6ca84986b21ea2892c33cf392d865c9ca348127238e487c50b8149049a01fc9e88feb127611b4c33871b2c2e5dc49d3897f144a4cb48e9965eb0cf073c79c847b0292049c50b8125024251a4126807f27a23fac50a8fc930ce4364267929b097659c4b289368a1b328540e78f3908f6051c50881492e42093403f93d121b228947be901f082a102c50f8ee31fae15fc01c80372caa21c450e97052bed3df679c847b039e093486c8a25142a051c50881492e4201fc9e88feb2d4a3df48d38ee327aa037c0719287278e03341ad8f431e8e3d1450e978920a63d8c16f955f2f8251329ead3d50462067c3534ee3a5063dc28d3c183006e00ac8d38467143a217c7718f62a30705247f58f93046e4d548c194cb02f6119ac33c47b049a134493d8a15039e052403f93d11fd63e4cc3397a523b53f2650a8a17262605dca21927b239a532c7e4521f942e093490f86c10e36510c50a927b2f6a24ec236847b09a249828e3d727024e285c79c824d00fe4f447f591c722b25eb423c8a150e365dc49d395090e8e4cb4894882d295a) (ReplayFast.packedGroup 6 0x4c8601b952926415dfe508927b2c663ce403f95b12162281441a836506c60d74b518a1d2b2e3d8ca0b8a2522da5dfcae35417809a2854217952909224bc4090941720cd58ce49c8f389e5f1754a16516d94221d343b1889522da45ec2d48f2eab632814ad895092b8218fcb19923f00fe5544b6f523f92723ce2b19ca0529ba56c4ae0863f03624c4cba690e3035e5424b19807f1fd2287491f8747144a5b7c43094372d9a3d8cb9d835d1e9e033ab66d6df142200bc0698f492d9a465c50f95991de2023c87092f5240a46fa91fd5b103624c4cba68a052a1258cc03f8fe9143a570431f9779142a5b7caf780d3019e00bc0be835d142247347b181c72b3158ce49c8f38ab630fac50295b12c664e9c91f95512452575c50857f791225fdaa3ac3eb28ea00bc0b28157232249f47c7982ea47f281479c9633274e56c4a6e83eb08be528c91f807f2696500451295d7142248a443092cf307a0e34acb89b91312576c36a8f14a59f281443094dd1ec628741b292cea80353741f5963300fe117c2338a05274e10bc78f82412dca5004015803527a6495c8559802a0ff4b5483f9582a47f53741f5845f2946281479c9633274e56c450a807f2d52511c9e986452dbe4d0caf78a1d01a6033c017883506ba2844acb8f63247e566451281c7235558cead894dd07d6281493d9633203e01fcaa895e90e7a1d1c51297272fe2465cc1790cb143e3e3c217842d2dbe41b4209812122ee00ac120983eafe30fac27397f11e125f240c655e9ab6258ccaa894dd24f6281450a96832e1a3e3c8e18a112bd23e0c2488a25252648a4a118157250649f42098ee4aaa3407c43084e5251957a6ad88f3929ba58ccb41970d238628447c7901f24f60fac50295e9096a40e4b5c9551016248a2af4cf8f07d60d941b1835d143a419c7b18383082648a40619176ae1b285493d83eb305e139c208840b09a652c4b8697c9252657a2b41cf3929ba4d2c80f927b07d62814b418741144a60e48e18a111e7a287ca5494d29e7b104c9ee5839b05e134c8a15633a4f656c4a6e83eb1e72117c2338f1f2c661cf43a38a252ca610749a592f3142260e409081251e7a123c27e824126d25e94a568f17143a037c7b1924f2b321bd42da92669e7b3cf4c1c812128d253741f584672c661d1c512841d08be528c50284b52d7200dc0158ee9143a037c41696a3294a218412092669e7b5374b198747144a0fac233983908be030cb725839a9ba0fac23396330e8e28949798a111e7256c403f934b08be528c93d8a05307248a443094371e7a123c89e81030b6a03ec92786f4a27b2814ad8807f2d9a465c50f913d2b8d3cf64308a25140a446c25a95511e7a452448096a3113a287c1d195c6b07353741f5807f08be528c502883530725a8c1209256ac6753741f5845f08ce3c7ca51927b2b62281479c8a15238628449a59633214a406c24a8491144a1d34949981b28d25dfc0908125284649b406f917f143a3e5442f857b0b6a5a8c998928b24ca5b64921517fa2fe0904c194f959e72565c7b18f951036611483a95990482499a7cad23f0482499ac0dc07f140a537491488612bde033c06a9619006e606a80dcf3929ba28541f5845f08ce3c7cad88a05096a40e4af780952452049405892192d7249b40f9901b1f2a037c11752299e7201fcb6f863f10be15ec2da8623048248a2852cf39142a281441a836506ba60e4b518a1d2b2e3d8c8528491144a48fc1209266a14b281441a96a300fe49ec852968b252602cc92856339e725374ad8807f07d6119c50a91c314224cf422f94a324f62814b418741144a10bc20e90a5096a40e4b5c80b12bde025401a91491dd25a8cb19909527ea138c78d50a5944a1074217807f07d6285499e8a05106a0d941b1835d2d4628748338f63212a0e0c83694690242030c8529397030a3dec8bb51c387d6575aad8c9391e7145f6ac1917ca2ab074411b541781b2505aa1bd25b265a26e2774c45f08ce3ba4a1b523b81ee08baa49d529230957be04f80912bde5664772568badbe0d8c1ae90672d9a0e0c7725067ac5e418278dd1971e354e5e41a8365272d40e60ea92509f8b28442d486f51f8a4feabaac1452ea953eea9497c2aa23287401982a12a213dd622f84611eea53ea86bc7211272435c820903920cd4eeea83846108be5c9c7c784252ed63c24832534bae42199c9a593baa35712441319250b0df61bca2353439fd2077c8bf55978b7a565a89ec08107125b7a91fc8612b32227483a917aa54b287c42892a5137d5c9e92d84b91375537679c94dd0cce284432f97212e4e1c8449c824111f61b04501923f143a00cc89e807f295e287ca6987e710b64d0c09391ab2d16524c91d53439e7220d44199342ad173ce485886a91fd606c482e968b22aa56c450a513d9e7253743338a1114065c9c49c8721247e28740199721048223ec3609853227a470c8de914d279626fc03f951b295e285450f87e72b62455482d923b25420aacae454dd94063ce439086c12efe23ec36094dd0d4a280c79c972712721c8491f8a1d0af6160cb6b8a1ea9bb280c79c9727127223ec03f86c129ba4f2c390923f143a0904a33923d2d820e3450f95ab006e3d22a33d0b10d4944c68d19130ae4f3facb935485a90a2852b93cf390e421b04501977f2e4e519c12088fb0d82)) (q (ReplayFast.packedGroup 6 0x5d7e0b28f0324fa3ce449c914912fe528c79c81e12dca5d7c51289c32cdd58ce50f885b29a624048cb898b2caa28940c281871eea3c0c0b2927d2dca119aad8cfeb140a3ce4ad890b12c663b9c80f807f2da64c4ca84977903625704acd90e32e9a18fcbc991af269d5b4eb198f3929ba3b9c03f9551203e56c485883eb140a5b4c9a586a528ea4864c1e8055082a4614209840d3056284486589b522ee565c426803900563f1485c92431f1628943a393a7305260ec916906f01ae1e2c9fb93f9047a3ea4bfb95029f1758cc773901f29ba56c41f59219082a2814209840d230a45dc01590cb00fe5544a49812101ae09049fb5219a03e0fac5028a1f232e216cb2a818524323c0c93e8f8b2e1a575c50854759e725374b198ee7269601fcad890b107d6281450a933d28ea2844b4193a725e6289481c983d082a4614209840d2b2e45dc01c96a91f8a511c8bd982d0c8a505c06780953076250ca1d5417a9ba2814b198ee7142a51d481c901f082a432cb419416a073407c50f919710b61044205965525064862979ca1507d61244b868053230a10b49799038ae1b287c7b19197143a137c1b284b4ad073ce4a6e96331dce2854a3a8a11203e56c4858934b0d4a0facb698a0524f65a0c3b1970d1f1e4e5c51292932cd645fc20a841313764194a58925b033248ecbe4517fa9ba58cc773947514223d8c8bf8a1ca72f10b481c939725e641b450f4ee7ac6656c485894dd07d6281479c8ee726265424bbc81b1035e57040d990e32e9a18fc03f8fe9143a514c5128747142a5e4caab8a49009a0154acd8a111202199cacb86ad25265cf406480cf007205f404a80a125e23f1486f97c330760c8c792917b22be4fbc955878d135226249fc982d24863f94a0e879d2b45514eb198f3929ba3b9c03f8a052a124c4c0d8974d1fd22874ae0863f21c65de4ad883eb28a646bc9a78a4900aa2844333973d2efe52dcb1295291dee0904ab4562580fe5f0c77b82412ad14d3e7f48a1d140a287c7b1919710b62404508932d048a59549a2934f1e92034c1b19624a8a74c4c85883eb142a555c2489453012a53ecbc9ca1f10b62404bc996550191514ea299210af27534c42d89012f26496cbc386a89dcf58ccad890b129ba0fac5028f3908be119ca518ee71e3e01fc9a591c323364e9c9a1983d1492013402a82f705de2844acb91d5144a4464ad694b7019e03244a280391f8a60a48bd9817086a2434211983b231e4bc477e8099011e3bdc77f809724b64baca1a94510dae41fc830822f031a4fc42378f051d9956b6ad8883506c60d74ad651199e7253741f59343307a58ccad880551422565c8e1911923bd56b650296a314924e9c03f96f6a3ab3ce4a6e83eb268660f4b1995b100aa2844acb804d140a466c9d391c3269601fc233845f216210c48ea96e5007200ac7748fc52b5a477c06780992e2a25148bd882d130a279ca7792a0ae2b53741f595b12686013479c963308be119c03f8055142228148cd93a723aa5b940158ee9238660f4acb803923be033c04b8eff1dee023c77e90b126963f1417782f71492528cb8a906120fa514492184fd2d4612d40ed9842a3bf2814a6e8f392f9a191441791df2c3156b6a6e83eb2b624d0c0268f3908be119c03f8a0523364e9c8ea96e500563ba4217841d2ca60bdc78f8ee725e209ac06786452b5a5e2a950c98729bd4756ad89343140a53741f5845f294620d4b518a4923364e9cb9e55ada6d256b40ed91d4a687281479c919b274e470ca6e963300fe0fac233845f143e465c42d89012caa4d0c512824525420324322982522e65e2a950ca052c663ce450f919729a653741f5845f08ce466c9d39343144a091442d94a32b6242c448092a12052416cb2a9219279e470c03f883506ca0d8c1ae97932d46586450e953b1386034c3c187812bde45f29a1ca1f10b62404b2a96e4a337470ca6e83eb08ce117c78f95b11dce1d1c5129653083a466c026934302424da478b5343a9ba0fac8e18747144a466cc1e882d29ba0fac22f846700fe470c3a38a252b625b948cd804d29462814b5183eb00563ba406b82412ad15dfe79c80d5019e00e4be68645105e179c37c86f4a3370fac233845f143e216c48096552dc9470e79c94dd269658cc03f83eb08ce117c78f95b11dce42c45028a1523864e9c8cd8a112efe40e45129343307a0134c02809525e23c5c214842126d160165089597140a035406780390c8a60147e2887130894d0e1f58a05143e3d8c42d8a1d268620ccb0c503987d6285499e841d092240e425a826b26425ae2bbfd4dd07d6117c50291c32336528c41a96a3282f56c41b28a1d14223d8c524835d06c628149d3807f2ded466e1f595d6a5e70d9450e835d06c60fac50a933d25e628447b1919b282d470ea6e83eb142a4cf479c934b08ce117c78f95b11dce528c93d91c314225dfc81c8a250e8245b48bf8a1ca2db3ce4a6e934b2b620fac233927b142a470c508845f29463b9c78f933d2efe40e451292931ec601348b6812124da508a8b6d5b12c6628548e18a111ec6013479c9597269649ec1f5933d2efe40e4512929300fe42c450296a922da5bd4ba680cf0192025401c983b24d23f148af917b255626244d395daa2db2844acb8a05229245b281cc3eb142a4cf479c841d092212d481c96b9012a) (q (ReplayFast.packedGroup 6 0x24ec42f9273288e0fac9288a1f08da24ecad88a132e5a289442f95712532496c9fd93b308e649ec3a39293139208d4af09631106a544450894852a8d511e1f59251143e11b449d95b114265cb4512885f253226244da901f27f64ecc2389443288e4c4c351921327fa3ed485d86eb2dba5ce450891a50b6e564c50e952322f654b480890c528754946236893b2b6247cc509572d895a5cb2a09d57328255cb69fd846d2b62284c239893b10be26d494c925b2e5a49449ee96a3210a511c44b89cb204a446c8c590752169421623695b1142624ec42f89b527ba25dcb5153dda626528c49483eb2a0d4946b9695b11426217c94c925b27f64ecc23984712eda510c928927b27ba450ab96d3fb09222854bb6893b08da56c4509885f136a5cb450f86c124255cb623695b1142624ec8f95251942a510c93d92930e8254e4928972d09824f1a9fdd5b10c7e284aa05ca1d28164fec151803924694ece256846d2b62284c49d93b3143e28148f950e38bfa525c4cf5525942615f4a9253b3927611b4ad88a1310be4a34502863f276649cc909969b21c642129d9d3b3144a2854131968929464ecc5128a15092256c4509847310be18fc50296ad24b644fcab98896ad1311b4ad88a1312765a2442f9272ad13072c9d98a25142a124486f95b11426217c50296ad2d12496c80f81572bbd4ece23695b1142624ec4f693b310be26d29d9c9ed2b62284c9d9984304763b6cb5689c90c7e51144bb96309db756c442f8a12a767240450f93b313da484e80f931324262874ad88a1307d63b6c35194a32d46217c31f95bb2bc1610e4f695b1142608ec84253b3927611b4ad88a1311f64eca7d6c19f1f595dd6ad88a13140a4212bb6d44321c72ab489d57dd9b1e5f72ba6d31307d606328d2d5b114265efc42f863f28563ed4af085b722f6145c51255c1942e08ecaca508383e607a2bbcc14703215116a22913aab633ce439095b0af9f28440a697cead673ce439095b0af2f217cbcb90caab63281479c95b112725acc98995092ef2420c03f81b12b823fac8d2974d21c646f4bb68a2504824524bba897f22be1becc2190410dea4534a1b97a52cbe439cade8445087e10749b48a1d2c524f840f8915d09d6287c4809626a29b4534aa691a0a0833ce4ad88939140a5acca84807f229241048419313036209048de90e32e9a46947f595c12ef25c84333865f232e435c50895a327c2536c0179663229a26fc0f89131143e417494e86a8a32f3ce43338a11005e5c8484196b3262656c450281b1237a570449c807f2a12465c50f94af00aa2874b6f93e905ea58a2841cf39140a5acca8493131272285403f9083143a06c401b974d237a034c7a48f2d2bde5bda841ca1521063ce4ad8893900fe2814b5997792a124c4cb05882d22be4104bc781b11fd65d348de920327c20934b898415071a457491e84bd216206e4b4f94d520755c4e50f885b12024894b2a935303e1480eb5993131e7256c449c8a05036246f4ae0882d2406582c8af8a1500fe5de4a8491972e26287c12095690372035c06f97c121bd420e79c95b100fe2814b5995092e42199c32f8a11005e45248f290d702ca055c8419065268a287c02a97cea68b3ce4b908667142200bc8f2815702ca2814ad8865f127201fcb5995092292435c8419065262606c4ba680d32bde02544bf93452e163d24bc797691fd649e40d791bd21c65de4a6991972442496c4c38ed32cd2450c79490e4ad673facb59933d1e7256c449c8a0529ba5e3c836918530a251a409381212ee2540c8f18a25083a10b4212824126724da40158037031a3c5ca498a1d2776037c41694a311265a8caa45851ab62537479c978f2bae2844b5991851272614403f933d140a4524bba91c5144a107499c8039005600dc50e82412446407caa88415217245c47e25223940a537491196a32ad2037c06b8ee8b0a35acc99e8f392b6224e450294dd2e4201fc3338a112f1e52bc02a802f143a4fa4870818b30a20ac478696a0ad674cf479c95b11272281450f94d3232e5accb09985b0a261bd451286d52c65584e79c95b112724cf45028a1f232e5acc12294d324b6240442d94dd2f1e5954b0984110816575c5088185030e4a6ca95857f254a4da494192d5279e1a9cada90810f221bd48c0936b202649ec8aa5613943e240442d96552b62537479c978f140a4cf4233845f2c2651a409395032dca2892b09d4dd2b623ce4bc7845f08ce287c480885b2caa24e403f933d22925b94b095633a38a262485a56b39e7256c4bc796b2a67b3ce4ad88939140a537450a978f267a3fac03f96b32c6646149b3901f2aa21054209840d251a4084865928322ee215ca6c8039006e2874b05915f20a602c404a96df264a54a47e292a714494d9e7f595b129ba3ce4bc79633230a41b450a933d1272281422f948329460c8c50e960b105a5a8c9b39469274e048498e889510c2274c512842f048260fa9b3ca052c6653747f595b11e725e3c22f94a32906287441696a31272582c8af8323230a41b450a807f267a0904ab480df01ae3c5c9b381d124d158ce79c8a152b625374bc7893900fe3fac99e8a05143e58cc42d94d31202465c92d9655048a06140c38f751e0605940ae927d08ce3c7cbaf946902420494bb895792fda4c745138a1d1066037cbae81f30469) (ReplayFast.packedGroup 6 0x2894289968729355c469898a0d23e63db4b8395d71422404483a86c12e22451cb43897f30b6250cc2e8a12ae2347cca4d4f6da02242ec8f990750d821c6c390875f142a3db4b8881b9141a3ce45098a2522c242ec98996892a8e051c50885b70b4a564cbce917b2aee250ca5191472876287c4c190c5082a5ee2b88d0bb20221c8438d8a151eda47cc28997112946526ac20c5132df9404650691f320ea56c49b78a131132404496883eb30825c1c86589b91306573c351925b204a457cad49017142a3ed4512906320f2098cab95841a0ea28348f9901107d64b44c20936f113256c449d900d2ab257749ee8a10aae755ccb3a500d9d4240441f58e9320ea610450691f326de226449d96590d825a4c49a900d07da28748da8dc3143e36541f183d91992429cb518ff92b622f3450990bb1c6a312c35e86bf215a1c6c3928d3f142a338c5cd95012372479cbec9465228241947d08c6d293a3fb461f8cd918a647a46349393224e4e6466a91f1271e51eca2f93dd2ec6284463c92412bba1694b4a977b214660049b890ff1a1214c49155011b08247cc50696a3294641d49b788992b622f345098ea1217638d436086bd2626575c50896a724824044aee85b70b4a2e6c8139005144a4054bbd8b832e1e35fc80f976b276e5b3c865925b2e7224d474996931e6e1c6c50a9307142a5404671901f142215ec82e937d0d4d3cdead891f3141a5a8c9b7907511324c4caeb8a1120223a8436098411426528c512970f203e4edc86597391d265a4c49a96cf24b65dacaee90151afe16dc920900517061694bbd901710ea409cb538b9b0af62f3485d8e350d7a3cdcc388a1519c6540482e86a72e425d8ac38d01f144a575cc3891e72c8e59d424b820320ca061c2069654b0e361c45c18a110af6338482e86a72e4206340f4975330e541766648fad20ba3eac39a90f92ec608ec4ce81411a7e523485195d50d293cde49a925b1e6e476486486a71fb607147d6905d1f5643e4983899d285a52347ee8694b0834dbcad88a0d23e641d498987210de6521cb839840ad0f528cb4351478a3e0faca519687ad0e451c7ba53918d4650aaa4dca052d454df6b909762a147312cbec94651f4230fc6298c6f2fce33648f490a3303a4df48938cd523e24e3ca3d90a727264e646c6945b0292450463c930f2ff24c6c668949b21324e44ab597ff2fde5f746c4980f273a4e24a3b8d08adcf090c983513f9276511c4bf4f6d828206ecaa351118e3644428f9d1f3143e3db489f84152dce20b450e513fa27e1c8479c8a13156625ac86586a32d6d3db68f98a1f227e1c8479c8a130e3628544b0875f156625ac83a86c126263db4a7986a3219553ce98986c120ea44fc559875f12c21c6c50a87211e7247cc50f8f6d2d6f44fc3908f39156625ac83a9313105a2074a158a1d24a25ada7b6ca1323fe144c512882d103a209c50e83ed295a3db4b3b94f325fa5c8450890c50af650ec7e08881202147ce89f87211e72284c4b0875f156625ac83a91f30b064da42898edb10ba221c7da93ff231e40ac85a5369a27e1c8479c8ab320ea1b049898a130b0647fc416881d104e287401b83ed295a59dc7ba972129463f028f5c52312725ff276dca130b06610a89fd313227e1b04b3b8a1107da47fc4198edb1fd6284c2bd97bf295a05040a49721006e061c83a882d103a209c8f58fc129462234a1e95af1f6a49047c6975d229242d4aa793692ee241f48159831143e4bdcc3782432e8d60c61f69831081a4f1cb74952c9f83284c50895453086213c50f90632b260c9c92e8fc128153b6e98986c12cee28441f6803720ea3dd4a518327143e15fcaef584394262174aa255df941a56c49b79544a27f20b450e52519426564c2bd885324a226e2786d251137d61bebdf85230a2661ba8fcd1f91e1a4792b56d6fd2e024c128cac1e92a8e24ec8ca57118d824c4cb8891669eeb3dd40c2571187c61044b88568988f205240f450758c7e56c45095725a04e40ac8c753dba7b62ed2ba6c9391276251450a81b92e9a28440a3808503d15d36ad88a132e9a1694ad88a130af650aaba6d5b1126e284c4a1895713fe418c8b0863f1425596679c88712bba4f745085739926e4dbcad78f39142628344b69739142215ec7da96592e9a5c94a918a24ae4b4dbcb9c8a110d820fac989972523a65dac98e574d82825d32b2cc5172cb15d360f48f0b2e99421689d823b27f54f76ad781472ec555eeabd8a24a02321c444595dca95709e413e827505025efca55959514265a6c92d96cea34b2ed4aa78bb2a42746fcb80961aaa8f07a453881eeb04f214cc13580b9b1a36146d1980ab063287414e9830ae8736846cf97431b095216509885d0fca160c99d54899f9a40ac3979488a7670e0427556a3ab625a8c509572d942642ec042972ca15b1c8479c8a130eda42b4b4d9274a4cb18249328fc11fca418ca6f9017130542b638d87210ede5a6c50a8f39142642b49db824926de56bc95c53fb9e72284cad7927503c94dbead8936ea44b4894bb15653aca64da28f0c93b09a2478281fc9f3207d3eb60cc8faca53310742058466aec75d8c0f253dba7b62ecaab8c24328864a4c0f54ed194262194768527f848649faa23ca05288d5cb6508857b27f9494681593fea88f24ec23695b11426480423695b11426)))) (q (q (ReplayFast.packedGroup 6 0x41d4920857b1f6a1a9caa28fab1f624c1c50a9225144a45ec4a295232e4a4a8c3a895e1106a25ac9de8ffb143a3cbcbae5725ae4a55ea912ca1704aa1454a025525aa4a24e449d8a171e72284c43295af20ea4892a92d52512723ce45098ac32ec25c849139075120255e496f925b2b8155e649c97611e72284cb90922720ea4c4c43285831f6a05040a48937158626941248edb0fce55e4a518a1d0a460fb4a02916708c2567ca405761927224ec79c976114223b4485d9762aec30214bb1552592723ce450988651276549450881472ec242ecbb151b3943e46cca1e87932c0142c679c8a13216215ec5088085005e5f3a90ec7e510ba48727f5c127036256c479c82471fd64ba2788c1b105355c6eb8d8978a90706c4a41525380fe494cad750e1a786287a7facef320c1505651284b928293fee7fd8ff4a04f182c81351a9a0ea46a2bcbd25b1371499642f89b4a1f3496c87c5027a04e49927a6c5231e995cb603f972caf63281cbd8503f8e3640fabb6d76d142d50aead8942aaf63234cbd857cd8b5a5f345095847906a25e29dbc3e92946541e4959506ae9f20b4ba75809a5a2573c4169808a95752ac2339403a18a4b2aad3ca172b4e52aca0151a98e4a4702779cef323515eae83a97ab13fe1dfabd5d27b2f5656c49db9847049259cc50f8a130ed25e5c8a4936f285656bc858857b142200bc0a393472f9e4384b0f81ef23b2134450e92931e2243ecb0553b7b08e5eacad88a130ed25a6c9b79075276e4212c23d7ab2b62284c3b4984712724802c23d7ab2b62284c83a9847207e285411f93e110be521c50881472b5e06e40f85847af5656c45099149308e2184ba493fd290e160c50f8381070e08fc508802f27c2051cad781f12f9e3d32c23ca252f5656c48a484b9047e59cc50f841527c213aabd5d075141a44eabcbd0752f2e27f489d5797ab6245243b497972ce6287c0d88a1307d6217c9fe857b14224f0c416974eaf2f511cad89761143e1da40d88a1307d64524a15857b14224f0c9b790752ac220b4bcb931d1272407c8424f4d944a09547a65149a2921c84bd58a252f7e41d4c23852323d65acc50f893926de284c4dc863f0efe521c4e491ff1421611e8a4872120ea46f4c238a12a2933ce4509863f2ae34dbcad797ab144a41d4ab890ad0a460a1c81f9149142a56945085571ab5e3ce450997ab144a5efc83a9443252655c48a48a11028e4f748ca893b143e26e44e491ffac6257848ff8a1d07da5442ab8d7bf20ea135cab85149af56289479c8a130af650ac7da95af0b6e5efc83a956f2a46609c8a4896b051a44eabd5d7bf20ea144c28b851b152a3a4c69f97ab2eea56c49b78a130c7e46f4c29976d281e15eca158fb50b6e4c5c9ba969d139a548c4b589b8ad3b4dbcad88a130c7e490466487311a122854ad78c7919c649ec750969d25c54dd6bdf956111f6116c50e927529594b8e97193752a025a4ab4eca150372318462f969d0d061a4cc3481e912764784a4489b8aa03312ca8097d92b622f345cd91b928ca3e8461f8c5318de5f9c66c91e9273e51ec853939327324e0c66a91f127165ffc6c7945b2fba284c2bd942b0b6e4dbc31f92411c6a31a4bfc8cd127564e94bf78d8b2e86603c9ce909926364c3cc0e90a9176646949ed80e7103a5be41b09631006e5d7480a809b1afe602c6cb91b71ec6370cb019409035e06cc79a540faf7e146c83a85132b62284c31f976d142a145cbd5936f30a656bc625977524f62e6c69f8e93152a28440178147281e47940b2815727d250ac9ff8fb51f9a28440a38a152ec606e4398893b23c226e482889cd2056522487c8faf133e5254a4b94570bfa41e407480eb1db14fa65088147005e332450a95012fb256c45e691b928ca3e8461f8c5318de5f9c66c90a719c647a49c99399142618fc9b795af2f7e49ec7508e352162160c9f48a1f1b860ac415782a120ca28746ca969d1fda578463489d9224e5a4c66a91f1271e51eca2f9763097e24ec9db8c79137223fc3998d09282660042798e26a0eb41d480895b12ce6287c5099659144a28343609313238a47cc80f84151506432cb6796ad2dfe268ca1595af0af647e28e2d1c52b62284cb2c8a25202241d4289936f285615ec3518a11276e4f728f9d075202256c4b398a1f2cb2289450691f30d824c4cb7e936f2ca659cc50f8a1311264ff498e95af294615ec1f1930523f3284401791f8adfb5bf4a51949aa38b59645128a0d23e61b049898721238a144cbc7929912725c1abc7d78f26261b0483a90112b624714b2c8a250a2659cc50f84152ca55e3e83a95b12f1e00bc508936f290d5e3e989818507d65e3ab2cd5b1202250acb2c91c520ea284c8f986c126261a8c3908a0d26de5a8c49c9631137e451cb0451c5a02256c49b7942b12721a8c9465659a0223ce45099659238a4e449db51c5a0223ce450991c5028e28442bd942aa38b596453891f3288e24ec8e28a1520ea4ae49b795aeacb33ce45098a0d23e641d49b796592c6140465069075217640447b6893b0de65c442918513144a4444b738a14ae233db4379893b202242ec36093132e22528cb4383ed2a3e28743f28a1f30b62894c2096532ec5616e7b686f31e72284c49d8a0d23e641d49b796592c615c468f9949a9edb28348f993130d8240447b697072e22) (q (ReplayFast.packedGroup 6 0x407ca9295d7105a5eac7838a11248644fc96895132201433680f8a1d07da520c8668927308d44ee95c872120ea5494b4d913aa57341d495c95e514224a4c49c9175141a5494aeb8f07295a2872aebd44720ea46f441695d724854ae6506907525722854b96928ca57341d48ba9293257220d48ec9469017a030ca84913b030a0a14b1d81e4a3b34a4c83a9525237a4a3483a972d23b209247888a24a57341d495c972d25194ae683a917525264ae485d936f1ede06c40c7953328d25eaaa99cfab019607e494682492a653dbe83a929323794dbe83a9293237a02ec94682491e222894a9291d8a57341d494991bd2a4a41d48ba92b904924dbcaca89b49eef287c7bb847f1ede3dcc9f7926f278e062416e926ca52741d439091750e36285455990ad2a4a4a3479c927ea3b341d48ba91d9048649ec3a0929303da07bc23c80851dda284411b90231f5a4232946d3152a4a56549465547a4f64a4c8e680af2a8d3ce627184d1142e41d479c944330a611e423d95af2e42051c0e79275142223fc4d9969d24824ff435690910e523eb481955af942a138c98a95af257159860d894acab9f573c0d89660ae9b41d4a9291d8ae5b090ca23871b2e5a5494ba68f0723b240fc93d873d265a2894a03851522ae287c76d90c9218a1f9c3f291cb143a5a1c96883e12b9e5c6c4c0882722be553c96e51578e36511cba69525207e289428a91d9265a1cf493d972d1f56090c8ab95cf130220d4416915f2cbe4bfc50e9729006e4bf47c283ed21e13e1693d8f851e964cfcbf982331e1e50ca99fd33f1e9e5d728abc71b2e9a549481f8a250a2a3c1c9689157143a4c54ba75157a5a21c6cba695251e0e00dc0c2969b22e95cb638d974d2a4a40fc512851523b24cb449c893b04864c54b9692532e4207ac8ab84eb135e489c3528a1f2d3a4ecc1c38a1102a23d327a7d27b278e28549968f4f1fe93fae1b28feaa88f41d4a9294472f7e1c8438d896f156625dc50a91d924f60fac8a493072ffa499498a96312936287c80f95af13725e5caec91e71392289424891d32c5e446ca6a918aa60f090cbdf930726de494a983c71b142a1c84a239306af7f5494bdf8a0526955efebdf852529554d2ea92934b20ea47629a5d5251e0e4d2c11d94aa9e0f4c4c0d8913aa697511ca92931524a64d2cb9681eb1e0e4a4cadd8a1f222e28749e196a72a0d445e5129525262a20b444992972946445aaddd525262a4314a838a1d2bc21f94add8892aa0f511ca92931526965cb4b90907507d25514a5195070d494d2e83a9525262a4d2cb1b8a1f218a5214352933b276e2872b1bd525262a521c50889392956494c93d93c32c6e5784bd583eb005e051cb6e977b2ef24f748bd91931e162894bd491d3282a49caaebd2d10362575ab0fd69d142202140a3961eaeab12ecbaa9064a957285c83a913a9e23145412c8f10a80f3c44a0385152a4a40fc51256a7ad3a284290ed21d2d4d56c6ad894aaa4cb4994b534f0dab623c32928d5b124a1569ead895a69db756c476d5027a04e5a9aaa7d54f2d4d408e81196a6a90b56c4a425827b04e5a9a9d4d3a92d4d49d693a96a6a37b46f4b53561fac3e5a9ab39d5b12ce5480690096a6a06740ccb535545ab625512b18d6312d4d55beab796a6a2eb49d4b5355bbab6256eaaeed5b12bb93ed6ad88fb4abcb5794b535531aa625a9aac9d5932d4d4c7e98f96a6a67756c499d5241ab6249028abd1572d4d489e91396a6ae9b46f4b5351b7a36e5a9a862c5832d4d45868b096a6adff2164b5353fb909e5a9a864c85d2d4d4c5642f96a6ad3b15ecb53577b8b765a9aab8c63b2d4d549631f96a6adbb169cb5350918b6e5a9a89fc5a52d4d53fe2da96a6a4bb56c492e53ffab624ffa9fed5b127f9549e42f96a6aa7b29d4a9e5487ab62521a8e0c02f23c95de60d89778a353528ca4d4fabad4e18e4aca96a71f5648048d44fabad4e3eac83a91a92d3649d441987252382549c31c82492b2a25e496881850182079429196a70c721c9483a877f1f56470441991a904925a6c93a927b1e2253fc949963b227e11e40e9909122be5b749805527ab625a9c39291c110be549c1f595d714213eaeb5387252f9a18e4bd551c1ad4e4c4c0d891c0b08756c4c215243941a25e2866d0cd1439610e3f39842a4635a9c8bd9231112e21744278a1f24864f0a9eed44703e15a9ead88a129e9f1d1c7a74feb80620332ad8d5b11fd6285a79cca1720ea5db2b96d72d03c94ece25e8415276546a68d48a16ab2b565449c8f39142624ec42f96a727ba2842acad5951f5608ec50b4fabab2a3eaca928a1f12723ce45098937158624ec83a91d926de56bc9ee823b2ec6284469f913b2eda49d42bd895912d625bc80f89a111f63ed474995710282052479c8a132ef65a748bd9531262a46fab4ec141029228948e9969cab2b2b0caca907521924fec0d8976d037228529fdd3fb2b29432649c8f39142624ec0f690c924ea26b4ad751d9a88642b43bf53fba0ea24e479c8a1312764d1c508857b2a4a287c56195df26de494ca1594a327f647640f588fb02920504ab896ff2bb2289486292932e9a45d4ab755959f562b0caca925b12723ce4509885f142e2b0cb4d89b69f5724e479c8a13126a24dc561893b136226944d795af048647649a381eb27f65c8450881c52626) (ReplayFast.packedGroup 5 0x11b4b4d89f1288e285cad390bb22c651a498a956f03ca5c84435889729465a74786964b244e287a786c9f122c651a48b0886b112e25b44958f0cab4f4c54ad393fd142243842369346a7fb458ca34969d27f9569eb4d916328d2569cb398a1f21c2511c50b95272092592cb4d916328d227c4b398a1f2a4e521c50895612785569e8b194692ce6287c4169315290e4f0c508569ba88e43845128a1703625a6a870d16328d227f4aca9264a2c7511c50b85250362458ac21c23f2572285a862d0c530854afe95f89211305587e862961f143d4906a34882d13e2458294bca07252d4c7e98f882d24824ffc8708a10ad37285c11f9224a4cb4994b4d92b9142d4ffe86290c927fd55c6a3495712b4d50e651292bf157e50e295cd2b920ea4524a238a0d2c1623ec47a8f832a4a5d3498a927b13725e5c900976d142a494c01b802f143a2844416969d235250ac95b92510372437c8e6915f0142260c46494df1f021ab4bc38fe52752613ca0e5253941a549483a8f832c164804bb68a15262a5e5c4dc92532e9a49ec89d92b91202287c47d8fab2292407cc138a2523a64794bb191431faa5fb40699353237e07fc0f4911b1e764b5a7ead3152f2e26e447a890111f64804bb68fd4a3a72834b0592b91202287c7c195252e9a609c5129149029205040a391d314225764b4e95de9fab289450f901f2ec63f54812914323465fb48df92132c3629a485894d527fe3ed4397948921f23ebc93890e2a2874794066914321055d8e44c883522865d8ac13d3151372609c4e495e11132287485a961f1f69450e8f280cd03fe07cc048809502ae287c4e6914322364c04b72970108fe06cc9e38f551eed4f1e50a9061278e532c95b80cc9f075494aca560ba57226bc506974d2c16452495c901f1f06287441692fd2e5a46dc7cc91a9237d5cb683a8a0d2e5a2854390814908f249fa8dbd2fd1f062874a23882d236e287c506974d24f65494b0590752e5a28548a492b9203e4a0cb908141028e419450891bf2d3a528c82a86ad2a8a2254b7f902724ba44fca98919328914a0e83a8a0d2e5a2854941882d2e9a549439090ad22924ae48f291c12a8e2844512969d1e72526cb8b91e723a6576297ec8fb25713e0e506974d20ea452495c901f006e3e0c50f92fd064e483c47d91bea41f5cb450a8f9920ca05049074f8392024ae27ccc4bb1f31419683291d325063e0ca9c8a249f3349ec7cc841d144a090cb42560b941a511c8a492b9203e41d4b058a1d07da54948de97ab1e0e520c493892b11fa5c6c50f90cd2c3e2844aa293fb2b25520ea41845f143e528c76d560b941a511cb0591492572))) (q (ReplayFast.packedGroup 4 0x4d8c95f95b0ab9f27c450b85232b9e58d498e89a508d6242c9655809942e06c411d9225144a27c4291940530125654ae75809a68226c44d598092f624d8cad85661a43a59dc87092b92ae2598450e9315142e148c0d8823b244a28944f894052092573cba79297127624e44d283e308c654f4a01521dacee4ae450b81b1047648945129571082a287c90e8415143e102cb3b92b9142e06c411d9225144a27c42918a1d2cc2050486480371ee1598695c9661142d43268649571143a58d41f692b9142e06c40bc964d1ee959de95c8a17036220d44168a1d2cee587c1f68037295a28440c381412906407c20a927d143e3e3486491b2a9074ae450b81b104764894ab88523280a567c9a0881d105a2874b3b8a1107da28944f885230362520c8628a1f064e11ac4859439287626acaee5571a572285c0d8823b2ae14386870984321c25a6c4f89447142e14848b194692b4e42ec98a846d264e5decbe694ff2dba2844918952322f6528c41a882d216a28749e1907d07d23fac01894c3143e12d4961931f1ea648d49ff8f89054e40acbaa9061266a3bca993d0e108da569c85d93271f4e2842993d5a721764384236969b13e2511c50b9327262a14848b194692ade5a74920916110d6287441a889707d2528c25a8f0d2e424c4ca7e5721a1c2) (q (ReplayFast.packedGroup 1 0x4992870d57121c227f4aca9264a1c34ae450b823b2ae243840d88523244a5014512959f268227c4b3b921d2cc205040a49809143a0fb4ae789b11356) (ReplayFast.packedGroup 0 0x55c495c8a170362438450a95950a464cdaacac9fd2b2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000200000000100021000000000000020001000000000920120002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000200000000100021000000000000020001000000000920120002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000200000000100021000000000000020001000000000920120002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 44, 53, 56, 59, 96, 113, 168, 173, 188, 225, 249, 253] 0x2200000200000000100021000000000000020001000000000920120002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
