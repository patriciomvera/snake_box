import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a899)) (.fork (leaf 0xba16c2681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb0d5a2b2)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x106a0b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe9dcc252)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21b42682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xd0d9a244)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee15c1b817)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x131832)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11e80c)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x5702e)) (.fork (leaf 0x14624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf95eb25a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3946686d)) (.fork (leaf 0xf61cc31833) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdf5b724c)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x20238440861)) (.fork (leaf 0x13e2644b893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x110619268)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf15db256)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d638c6586b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141852))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xd85a9248)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x720dc1a833)) (.fork (leaf 0x1a228448889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10ae0e264)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61b43584b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x120810)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x12222408809)) (.fork (leaf 0x15a2744688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xff5f725e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1d439835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe45c124e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17a2ec5a8b3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x114e22442)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c6585b)) (.fork (leaf 0xc217c2781f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xb4d62234)) (leaf 0x1be2fc4f897))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x112a23)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xeddd4254)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd4da2246)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x15a29416825)) (.fork (leaf 0x11718f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1328b4)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1141df)) (.fork (leaf 0xf21a433849) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11f80e)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2402803004003004)) (.fork (leaf 0x1922a444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xfc5f13e0)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023c4778e9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12781e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e27c4b817) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13583a)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe619c31843) (leaf 0x126645274))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xbdd742e6)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x20238460881)) (.fork (leaf 0x1021f43a86d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf55e3258)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61d439863) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xdc5b124a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa25449815) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x10d613424)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x121892)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2744680d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1025fd260)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe6dc638a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3ac668cb)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x117e2826c)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1742681d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x760d419823) (leaf 0xb2d5e2ba)) (leaf 0x1be2844f88f))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e434859) (leaf 0x1478de))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12a824)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239464869)) (.fork (leaf 0xde1ac3384f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd2d9e33a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf616c1d81b)) (.fork (leaf 0x10d18f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x105e04406)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc357f2fc)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x73066)) (.fork (leaf 0x15224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1121ef)) (.fork (leaf 0x1e61ec39833) (leaf 0x144e82286))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe05b924c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023e440879)) (.fork (leaf 0x16e27c4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11161b268)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe61ac33863) (leaf 0x125643274))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbbd702de)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023fc778bf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12c8a8)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf61d439863) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12589a)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2644a893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10c611266)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xcad8e240)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1005f93f0)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe5dc4250)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba354668c5)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 7 5 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xbe16c2781f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb6d66234)) (leaf 0x1be27c4781f))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12b826)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd65a5348)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x620bc1682b)) (.fork (leaf 0x1a224447889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21a433829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc758723e)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x11620c05803)) (.fork (leaf 0x19623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12f8ae)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x144858))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xe2dbe37a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee35c5b897)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x113e2043e)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3546689d)) (.fork (leaf 0xe61ac31823) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbfd782ee)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x87)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf75e725a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdd5b324a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbe16c2784b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10e615428)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1b43584d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xced96242)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13a2540e815)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1035ff260)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc72875)) (.fork (leaf 0xee19c2b837) (leaf 0x14d693524))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6b8d3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13783e)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646a899)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb1d5c2b6)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xeadce252)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1da1b42682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd1d9c244)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x105603262)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13c848))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc2d7e23c)) (leaf 0x10e1a1))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x5d03a)) (.fork (leaf 0x18628c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12e8ac)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xf61cc29833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdfdb824c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xf61cc35863)) (.fork (leaf 0x16e27c4c897) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x110e1a268)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021842c821) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x720d419825) (leaf 0xb9d6c236)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023fc7b8df)) (.fork (leaf 0xf61cc3583b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf25dd256)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1d632c5586b)) (.fork (leaf 0xee1d439863) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd95ab248)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x16625449883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x133836)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61bc3582b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc9d8c240)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xffdf825e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x128820)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x115623444)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6585b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x139842))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xb5d64234)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023e47b8e9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee5d53a8)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd5da4246)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xde19c17827)) (.fork (leaf 0x14224447889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10960b264)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1181df)) (.fork (leaf 0x1d21e434867) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc658523e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xfcdf23e2)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x146685286))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xe25bd24e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1422644a889) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11361f26a)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 6 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1c61cc33863) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x11d88a)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x85)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12d82a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf61dc39863) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xdcdb224a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xee19c2b847)) (.fork (leaf 0x1aa2744c895) (leaf 0x15687c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10de14426)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21b43584d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xcdd94242)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xde13c1780f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x102dfe260)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe75c738c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6a8d3)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11862926c)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3746d8cb)) (.fork (leaf 0xc217c2d84f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x11a804)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xecdd2254)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xde1ac2782f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x123896)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x11318f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x106e06262)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be36c4f85f)) (.fork (leaf 0xe21a433829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc4581300)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2102202402803004)) (.fork (leaf 0x15226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xfbdf025c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x114a27)) (.fork (leaf 0x1e61cc31833) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe0dba24c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x111e1c268)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 21 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xd619c31823) (leaf 0x125e44274))) (.fork (.fork (leaf 0x720d412815) (leaf 0xbcd722e2)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc70881)) (.fork (leaf 0x1021f43d86d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf45e1258)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xdbdb024a)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2744a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x10ce12422)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xcbd9031e)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1308b0)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe65c5388)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3946a8c5)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11762726c)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xbe15c2781f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb7d68236)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x110a1f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1021c437851) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x124898)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16224446889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x10a60d264)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61b435863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc7d8830e)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14620c11803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfedf625e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x148689288))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe35bf37c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x17a2ec568ab)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x114621440)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc0d7a2f2)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x4f01e)) (.fork (leaf 0x14622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xf85e925a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12689c)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf61cc2d853)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1348b8)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xda1ac2682d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x122814)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbe15c0f817)) (.fork (leaf 0x10f18d) (leaf 0x150870))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x103e00260)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1298a2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11a62d26e)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1742d81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43b875) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xea5cd252)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1b42682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd159b244)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4207c0e81b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1318b2)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11e88c)) (leaf 0x340380600a113826048020))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x5b036)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12e82c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61ec39863) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xdf5b736c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2644b893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x110619430)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1be17c2781f) (leaf 0x13a844))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb956b236)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xf61cc3585b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf1ddc256)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61dc3a873) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xd8daa248)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1a22c448889) (leaf 0x154878))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x120890)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1322240c809)) (.fork (leaf 0x19a2744688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xff5f73ec)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d439835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe45c1380)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc5a8b3)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6985b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xb5563234)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1141f7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148860))) (.fork (.fork (leaf 0xd212422809) (leaf 0xee5d5254)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac658ab)) (.fork (leaf 0xde19c2782f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd55a3246)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x12223c46889) (leaf 0x152874))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x108e0a264)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x116a2b)) (.fork (leaf 0xf21a433829) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11f88e)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x640a813024043084)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xfcdf225c)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023c4778d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12789e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1422644b889) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1358ba)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 21 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe619c31823) (leaf 0x126e46274))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x11d80a)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x5)) (.fork (leaf 0x1021f43a85d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf5de4258)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61d439853) (leaf 0x142854))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xdc5b1360)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xde19c27847)) (.fork (leaf 0x16a2744c895) (leaf 0x185703604))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x10de14266)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d2394718a5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xcd593242)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19a2b44680d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1025fd3f8)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xee1cc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe75c7250)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c6a8d3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x117e2844e)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 8 3 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 29 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b23544c859)) (.fork (leaf 0xc217c2d857) (leaf 0x11de34270))) (.fork (.fork (leaf 0x760d419813) (leaf 0xb355f2bc)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021e42c839) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12a8a4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239454869)) (.fork (leaf 0xde1ac3382f) (leaf 0x140850))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x123816)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1422741081d)) (.fork (leaf 0x11018f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x106605262)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21a433849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc3d802fe)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x79072)) (.fork (leaf 0x19224444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xfb5ef3dc)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1131ef)) (.fork (leaf 0x1e61cc31853) (leaf 0x144e82502))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe05b9370)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11161b434)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23746d89d)) (.fork (leaf 0xd619c31843) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xbc5712e0)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x104a07) (leaf 0x14a864))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf3de0258)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf61d439853) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdb5af24a)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2744a893) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10ce12266)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ec35863) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xcb58f240)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xba1340e80d)) (.fork (leaf 0x19a2b44888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x130830)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc33857) (leaf 0x14585a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da394668c5)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x116e2626c)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe17c2b84f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11b806)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12b8a6)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x124818)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14224446889) (leaf 0x153876))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x109e0c416)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023846e8a1)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc758730c)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x12620c09803)) (.fork (leaf 0x1962ac45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfe5f525e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3d479873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe35bf24e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394568a5)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11462126a)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 22 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3546685d)) (.fork (leaf 0xde1a433863) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc05792f0)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x4e01c)) (.fork (leaf 0x12622c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xf7de825a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12681c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x1aa2744a815) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x134838)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43582d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xcf597242)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e18d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1035ff3fc)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14685c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x129822)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1378be)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235464859)) (.fork (leaf 0xc21742681d) (leaf 0x138840))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb255d2b8)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43a859) (leaf 0x14785e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xeb5cf252)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23a472869)) (.fork (leaf 0xe21bc3384f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xd259d338)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x151872))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x105e04262)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xc357f23c)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x6604c)) (.fork (leaf 0x13224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xfadee25c)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1101ef)) (.fork (leaf 0x1e61ec39853) (leaf 0x1438d6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdfdb836e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023c440871)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2b3))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x110e1a432)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10218428821) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xba56d236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023fc778df)) (.fork (leaf 0xf61cc2d83b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12c828)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13de74282))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xd9dac248)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1338b6)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xca58d240)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19222424809)) (.fork (leaf 0x15a2744888d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xffdf83ee)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc39857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1288a0)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xb6565234)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd214424809) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd5da4346)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee19c1b827)) (.fork (leaf 0x16224447889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10960b414)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1d21a433849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xc6d8623e)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15623c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12f82e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023c4748d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe2dbe24e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c4f897)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x113e2026a)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe61ac31843) (leaf 0x13b846))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xbf57723a)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12d8aa)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf61dc39853) (leaf 0x14167b284))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xdcdb2362)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xa213c2684b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x10e615266)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21b43582d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xce595242)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7a0d40e815)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x102dfe3fa)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x118e2a26c)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be3746d85b)) (.fork (leaf 0xc217c2b84f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb4561234)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0xfa1ec3986b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xed5d3254)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1101e9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd45a1246)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x11518f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc214427811) (leaf 0x107607262)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1d21c434867) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc4d82302)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x610a212422843084)) (.fork (leaf 0x19226444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xfbdf03de)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1161ef)) (.fork (leaf 0x1e61cc29833) (leaf 0x145683504))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe0dba372)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x111e1c436)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1c61ac33863) (leaf 0x125e44486))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xbd5732e4)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c470881)) (.fork (leaf 0x1021f43d83d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf4de2258)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xea1cc31853) (leaf 0x13f677282))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xdbdb035e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44a893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10d613266)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x121812)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xda1341680d)) (.fork (leaf 0x15a2744680d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x101dfc260)) (leaf 0x38c3986b0ce19031c43046)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39857) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xe6dc6250)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c668cb)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11762744c)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 23 3 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1be17c2b84f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023f47a8dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x149862))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf0dda256)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021c434851) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd7da8248)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1a224446889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x10a60d418)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc8589310)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x18620c21803)) (.fork (leaf 0x15a2444688b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfedf63ea)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d439835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9611421803) (leaf 0xe3dc037e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac568ab)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x114e2226a)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc157b2f4)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x5602c)) (.fork (leaf 0x18622c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xf8dea25a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc31853) (leaf 0x14267d284))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdedb624c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x115195) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10fe18268)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1da1b43584d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x122894)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e2444788b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x103e003fe)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe95cb252)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3cc728e3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29927b0ca571ec23d945244fb99ec229127dbc9390edd3ed649c86729f6724d43344fb1926a16f27d7c9390b0d3eb649c85849f5724e42c14fa9926a15e27d3c9350aed3e9649a85749f4724dc0b94fa1926605627cfc93701493e7649e809f1f3710740884f99873e3cda7cbc4891f2b0c0c1b94f939c723cda7c8cf410b5e1f042d34f8f822a24f27c6cc37060a30e27c5cc151e8a305a7c4c6ff0e021c0c3828f3d0f561ebc4ab4f8783ae25027c2c93d022237fc08b4f8380be25027c0c86710d23ce27bfc93f0d66273c3584f5b94fa16ec53f4f5d8ba2028c4a14f6b95f63d0c57e4f6796322c6c7b1c94102e225227afcb0913222c2a7b6cb35166e3dce0d489409ef32c9c7a58b289efb2b9c5728abb13162af27bdcaa91ef63ddc7b48ae11efa2a545528ab51ef63da47ba8ae11efa2b8c5648acb15762af45588aa31ef22a4a7becad315a22a2c4bf8a8c9ef73dec7be8f69154e3ddc54c8f7315123dbc53d8f6d1ebe3d8c7b38f6b1eba3d6c6e98dd114153d6e7ad8a189ebb3d745134f6b9ed628c27b3cf67147d3d8e7b18a4e9ebf3d7c52f4f6d9eda29b27becaa915713dee7b48f771eea2b345678abb157a2aa455a8aa5152e3de65428a7d12f229fa7b0cf6114663cfc51a4f619ec228da7b4ca9b1e922a727bbcf751ee62a1a7bacf751eee3da47b28f6114b2296c5298a471492290c51b8ead14693dde7b88a689eeb3dbc53b4f739ee63dc47b68a6a9ee73dbc53c4f7194c23d1c5314f6f94de3d045384f6d9ebe3da452e4f5f9ec63d7c5264f639ece3d8c51e4f679ed63d9c5174f6b9ed63db46e88dcf14113db67ad8a169ed73d745124f699ebe3d945254f5f9ec63d7c51d4f639ece3d8c5164f679ece3da46e78dcd140d3da67ad8a149ecf3d745114f659ebe3d8451c4f5f9ec63d7c5154f639ec63d946e68dcb14093d967ad8a129ec73d745104f619ebe28a47b08f631b92371c5004f639eb6283a7b0cf5d14393d7e7af8f611b9637245014f619eb628427afca1f1ebb24dc50d4f5b926628327acc009139a002a7abc0091396002a7aac0091392002a7a9c009138e002a7a8c0091382002a7a7c009135e002a7a6c00512ce001a7a5c00512ca001a7a4c00512c6001a7a3c00512c2001a7a2c00112be000a7a1c00112ba000a7a0c00112b6000a79fc00112b2000a79ec939126a254a79dc9371266254279cc9351272253a79bc933126e253279ac00b12620022799c00b125e0022798c00b125a0022797c92b00153cb6494800a9e57249c0054f29924a002a793c92300153c9648f800a9e4724640054f21922e002a78fc91500153c7646b800a9e3723540054f1991a6002a78bc8d100153c5642d800a9e2721640054f1190ae002a787c783000d3c363c080069e171dfc0034f098efa001a783c77b000d3c163bc80069e071ddc0034f018eea001a77fc75900053bf63ab80029df71d540014ef98ea6000a77bc75100053bd63a7800a9de71a140034ef18d06001a777c681000d3bb633f80069dd719f40034ee98cf6001a773c679000d3b9632980029dc719440014ee18c9e000a76fc64d00053b7632580029db719240014ed98c8e000a76bc5df000d3b562ee80069da7176c0034ed18bb2001a767c5d7000d3b362ea80069d97174c0034ec98b4a000a763c5a3000d3b162d080069d87167c0034ec18b3a001a75fc59b000d3af62cc80069d77165c0034eb98b2a001a75bc593000d3ad62ad80029d6715640014eb18aae000a757c55500053ab62a980029d57001c2a880049d53001c2a780049d4f001c2a680049d4b001c2a580049d47001c2a480049d43001c2a380049d3f000c2a280009d3b000c2a180009d37000c2a080009d33000c29f80009d2f000c29e80009d2b000c29d80009d2714dc0044e918a660022747c53100113a3629780089d1714b40044e898a160022743c50900113a1628380089d0714140044e818a06002273fc49f001139f624e80089cf7109c0044e79884a002273bc319000939d618b80049ce70c540024e7186260012737c311000939b618780049cd70c340024e6986160012733c3090009399618380049cc70bac0004e6185d2000272fc2e70001397617280009cb70b8c0004e5985c2000272bc2df0001395616e80009ca70b640044e5185ae0022727c189000939360c380049c9706140024e4983060012723c181000939160bf80049c8705f40024e4182f6001271fc179000938f60bb80049c77052c0004e398292000271bc147000138d60a280009c67050c0004e3182820002717c13f000138b609e80009c5702ec0024e2981720012713c0b70009389605a80049c4702cc0024e218162001270fc0af0009387605680049c3702ac0024e198152001270bc07f0001385603e80009c2701ec0004e1180f20002707c0770001383603980049c1701c40024e0980de0012703c06d0009381603580049c0701a40024e0180ce00126ffc065000937f603180049bf700c40004df9805e00026fbc02d000137d601580009be700a40004df1804e00026f7c025000137b60028023000d37ae0028021000d37a6002801f000d379e002801d000d3796002801b000d378e0028019000d378600080170005377e00080150005377600080130005376e000801100053766000800f0005375e000800d0005) (ReplayFast.packedGroup 6 0x88c1108f36a28f173c30e506fa0de252a8a2cf692169450e49f8f69056606da762c9471d7e3b143cc4f618d261a5479c4f7b888225227e1c49321dd3f0679f855c9ed3055c333893e9ed71f043de8f389ecf24f47c7897d02353de6645839519193d7e40e89f5103144fe89f8f5f1ef23d9c7e58b171ed63da45548fc115623f0c7be8ac49ed33f0c7be8f6915922b7c7bd8af89ebf3db45a0513f96aa2d4c89f8b431ebe2d1289fcfcb16263f4c7ed8f719eda2cfa7e5cfcb1ee23dbc56f913f1ed22b2a7b8caf51ede2b6c5688ad315e62b9c4c68ae49edf44fc5638aa922833efc556513f9f7e3f045594fbf9f7e44fc8a08f6f1ee244f47b051419eb62a0a89fd123152144f64a08a5300c2294289dcc071e9e302289ccc451e9a311a89bcc530f26315289acd07083e3422899d1331ad623046b45133928e44cc6b488c31ad544ce49f8d69090a35aa7bacd9521d2364a898cdb51eae36da7bbcdbd1eb236fa7b4cfc1156e3da48918f7715293f067e091311eb63dd2898d12315253d6e53e8f5b1276022c53f4f6d966a3db44a28697166d44be12d8241225b0224418893aa25709244a1512982ca07940ef5127928207a40299014a24b2eec1398bbca2472a2c7ae8a8ca2432b9457386410c7e3cf288fcbe7054e2fa288ec9470f1620d42b1879aa23725040eb8e3f03b5446617e832f05d9445e0968f3aa22b3c3479e51138ac21572888c7c70b5a169a887c8530ee544366a6844f1a9d442e43d89ed10f944261cc83971e75441e4a182510492025c79d826304c22552882c94309f243fc881c943217a440604b8f3aa1ff250c0b390bea1fb252c47289f711d53e661cd8f98a1f7094c4a150f99c32387411f50f79c56389411f50f589ae252a879cfe71e76015481b50f1877e39a41e250ef860610f2876c85f10c23ce2875c6af127d3dce7b9868f128943a647c84e31295439e49e861f1d9643963158f3ca1c708041018f36a1c31cc415b893ea1bf11d423c8954a1bb1c9c392872b127624fc02480f4a1b717fc49d50d9927e064c86bc93f02aa07940de50d581ee03f43968049127d434e2fb82bb01ed43461018080a19f031c0658f36a19b10e421b8f36a197107c1be50c98f521ec479e50c78ed220b43df88f50fbd43163f189ed0fc93b2e49e861f1d961872861c9491c82393c22150c19fce0d6a85fc25904a142f6124824f1c8242ee12d8f3aa173201c4058f3ca16f3f9c1bd50b5847e25dc12150b3928a0b2c858c18f202d42be2238995088142b617d83d50781416e27b905aa1571af435c8956a1531aec3608956a14f250483a848d20ba0dcc0eb8e671c7e3cea81cc7d3207142964a286870dc61c52851c7851e7142863e890a09df7251c77d90a18f0a206a84fc7d3103542764a287410db61c6284dc72d0e2942664c981dca12f2dc45c350959776097c5de5093823224f2848cec91dba3ce277dc9471df63bf43cd5053920e414a847c291128942364a0904b132a4052845c49306f1422632e8654a10f35f47a98d7ea10b269c148504d928a0b1482650458e5a25141629044a107046c49e5081927a25ec08a4f5d81423d7449e507f995e330a7a8cd131ea23452839cd9f20e541f649e82cb022941ee21484d0a0f31bf44a150778e32251283ac48d06ed3d567aa8da8a0e73d546d350718f121e6a837c4db134a134276fceff1dbd41b64a38f091e1a1e62835c9450526268c81e5069806a24ec01c8947106a00dc49f803b117641a401c8769128d41a63c4879aa0cf24fc3578eed0d59419634688aca0c7149c82a5061891a0de282fc20509ad41764a0848d2029416e10284dc9eab368c7aa8da4a0b3187449e5055906a213482a50578dca1b8c79c50558f122072829c90912ad414637086df1e71413e49d872d0bf141364a282192079412e0f08940a093250c37e89e70ded411e1068290a08b251439c90189dab3b5479e4edf9dbe3ce2821cf0f1e7941063b488f510ed40fe1498944a07b0a3c4a2503b8fa61b842d350398fa23ce281bc37b13660dda81ac6db129540ce7aa850ca06325141658298a05f0a644a2502d927e1cb43469026a05713544a55029927620d42fc5027927e15b445d86aca04b0c8418d8f36a04725040b7848b1f0d40061959000a04305bc21e501f92961b4c80ec8fb11cd406e7a1865b0d12195280cc1ff0531405e14c89a9052540560ed8940a02717f449d50118852403e27a84d0a01b210c4238956a00b1ffc802500b905e209c4ab5009874e0ea479b50079e0e1f8c802c8011e79400e300893aa0030c9479b4fff928613d47fec09904913fee08f81211e753fe64a184f7013a09227fbc9ab0dd53fd627b84d09fe71ed43dc8f389fe313447f7c3a507463cda7f6c94304a6265c1274f078fbe3c1c3f14feb8832108c7f4c7b3103d3f9e1c083871e753f966e28dd49f173e2c6104fe39f16307a7f0cf8b18393f7e7c58c1a9fbb3e2c60c4f799ef22cca7edcf7916613f667bc8b2e9faf3de45964fd59ef22caa7b3cf6716493f4e7b38b229fa33d9c5904fcf9ece2c7a7e6cf6716393dae7b58b069f973dac5824fc99ed62c0a7e3cf6b16013f167b58afe9f873dec57b4f699ed22a927e0cf6915453efe7b48aa09f7b3da454f4f759eea2a127b7cf6f14e93eee7b78a729ee33dc45334f659ee2)) (q (ReplayFast.packedGroup 6 0x4ab665a92ab994a4aa664792a798f24a9689b8c649f8f30cc7e352a3986a3f1a7e7cc311f9d3f466178fd09f1b30b47e8513998523f6289bcfdd226e44e46138f8d187544e689c8c48a26f44dc62b4f8b97ee3e2a7f1cbf51fc53f865f98fe0a3032fc47f0513b97da3f7a7eed2a11fba44ec5f5918117f944ee89d8c0aa5432f5494fcbbf253b2ea494dcb9325332e1494bcb6f1f8b2d6c7e6cf6d168d3f5657591229edb44cc7b68fd51f9a2c345748fc49edb3db459c513395aa44c65558abe9f7b290c7de4f7794823ef27f2cfe51eee44c46dd4f779eee370a7f2cfe5226644c46dc51339eee3702843d0871af644cc6b85087a10e361289ed13d1af244cc6b7513da10e360a7dccfb91aee44cc6b64fb9a10e36027b2cf65226a34427b2cf511a393eee7dd91351a1d3eee7a88d1a9eb73d6c89a8d0a9eb73d4468b4fc79f8e3d6c7c68c429eb744e46284fc7a26e317a7e7cfcf1f8e3e346204fc7a272313a7e7d13718b93f467e88fcf1f1a30fa7e7d13918993f4689b8c5a9fb33f647e88f8d18793f4689c8c4a9fb344dc62c4f8b9f163f648c08c049fb344ec6094fe39fc63f648c08c029fb344ec6084fe19fc23f648c08c009fb344ec6074fdf9fbe3f648c08bfe9fb344ec6064fd79fae3f647e48b111fa13f5e7b68b3ca247448c7eb8fcf1f8e2c3a891cf6d16753ef67de91231eb63eec7b28fb922794a562b78f6f12754a4e2178948a523219432f86d324094a3e67e883319f542f685e89429fe3252c2798ff0a51b3d0c0d1816902994a2e47a9192a5133d042d485a6a50f3d042d885a6a50b3d040438080a50725242799174a503125445651199e8a446293fcf41017e0264040527d8e262512888cf41222149ee7a09110a2273cfc88952798ed623d43f050899e86422293bcf41013a0202868cf4121a142fe4a18163217d49d67a181a102d60532939cf410b4d49c64a4890b121a40844a1503b9e8240ea937c94505464062808d011129549b61e289b5078d49ae3668f90a4d3389470c83c2a4cf386c71483c2a4cb0f244be83c2a4c724ec2fd89d3200549864a2908f13360a5292fc93f0372263c0dd525d929613644de84d4a4b7252c26d89a909a942068409092a4b31c5c4a252579e9202f292ac4d91295494e268894aa4a3136c4a5524f887a2522926c6fb1285492e37c8942a4933d143ad4f579eae14d2923c0f7127549162fc893aa48717ec49d52418e32251291fc715128948f67a485e09f473d8c7d14fb59ec63ed27cfcf5d1f3d48ee7a282eca4731e844a352379e86053291acf41010148ce078893aa46303ec49d522f81e624ea916c0f5127548ae07c893aa4530d644a352279e7e00ca912c1dd1281488e1ab8946a44310fc4a4521f888e252290ec4451291486e2218948a4333d2c0c552179ea6128290ac1d91281484e0df893ea42306e449f520f9e8e01d2906c1b5127d482e0dd893ea41306f449f52079ec624e433852059e861952901c24d128548061278942a3ff092c4a151fd9e9e0b6a8fdc251128547e61b08946a3ef0d7c4a351f586b6251a8f9c6b1127d47c6359893ea3df1e644a351ed8d5a24fa8f5c79b128d47a67ab8920a3cf1e7c4a351e591d6252a8f1c8e51295478638d8944a3bf23b44a551dd91d2252a8edc8e712954766089893ca3af044449e51d589a6252a8e9c2951289474614b8944a02f405c4a251cf8c4224f28e6cf410b4d472e312893ca393187449e51c78c4624f28e2c61f1279470e38b8944a3831c4c4a24f599eb214e28a0c44b08a225528dfc8bf21d221da7b7c04d0096251c2b9893e9f933f247b78aef15e22b9c5728f7d237e3dbc5778f7d15ca2b9c578863115a62b5c5608aa9228146fe49d812715a22b5c5608aa922813dbe7b791bf23823dbc554914115862aac7de91231eb63eec7b2913d1f7229044b68a42a3833dbc55e8ac1155245028dfcabb15822aa48a051bd83fe0b1c14d51bb97d243845f350a5928a1cb485251b9836e24fa8dbc32f066a3cda8dac94909f225240b78fc2a367035c0698f36a36324ec39385b9202546be4a081a302d23e1a8d6c81913de207a8d5c94102c6079482551a9822e24f28d3c8051012255a8d2c37306ee0bdc8d1ce0b1e7544f689e8a549eeb3dd46cc51a19eea365a7b7cf6f15b93d6e7ad8a80a247448c547519f928e011c706835aa33b250c04f82d12255466e3b4883b0fbd46663ce8946a32f22cc45a9052a32b123c2438954a327100420289470ed21f9a8c8cc8b071232328c7cbbb0e0e2ef28c6ccd91006336a8c5d14f0842462630d8112a30f212449e4ef990363be43ef5185928e0d64736835aa3071e4c198881aa3032fec8a78bf8a2ff2f245e58bbb177a2ebc4d68ba6a2fb3d7404e917b8dea250a8bcc35d128d45de49d80f3130603c28bac303088d45ce0b78444a2e3251c8b7c36112d60d72717ce2f1c5a3e1a8b6c0d90a4e0a6a8b5c1df128145a68a78741128224f4249805f1f0d459e0b58940a2cb0c7420c90f2a2c7402c40f51618f6e1eec807d00f1295457e49d80fb12d603da8aec4f92255456e4a1825704a14566246819308e5455e3c691558aca1e6a8a9c6890d223ce28a8c91b0af5453e8a7915105aa25028a8c7471279453e4a282c9059e250c3a5893ca29b2514154908ea297251415482912293) (q (ReplayFast.packedGroup 6 0x3b5e76b8ecf0fc5507e0998f3a9dd3492c774917aa83b22ec454541b8fce3b443ef541990ba505e3b488b727a950563ae9248a8270ccc1968f36a823085410b8f36a81f08241058f36a81b2514154818f207d502e0299214a81313f44a454079e8a3cdaa02c85d116e198c82054038cae48129f3d2d7262a4b6467992db1f764f9a9fac6ff27e950062d78f38a7ff010c79d53fd95ce2b949fdc131026e3cea9fbd3f712794fe616684911eb14fde16591d6a7eb1c144ab53f3997e4fc66688ce2a7df020c91a53ed98461dac61253eb834e40f29a4c05d26913b068f68ec123e14fa68a988a8a7cf4b7c69393df27cb34cc9f1cd451aa94f866b984971ae94f7e95791351eaa4ac47ed90731f9142ce4a282a921654f763818f3ca7b70b344aa53d997322eba9ebc5ab23994f5643b8eef10fd3b1e2b591991d8e43aa9e9cef31dd649329e8d1cb13ae47129e7c947116e4f363b48ec3a3d63b0c91c53cb8ed224143ef53c9928e15b445f91eaa78f172c8e653c5927616e439a9244a787251414f82bf202d46fe3b48665237d4f064a184f902de46729dfc93b0c5216cc80953bd920a466a9ddd25309ee250a9dcc0c9019a3cda9dbc94708fa4ed60249228a767480c4c99200a76303240669332a75f198c4458874a75b13cc27d91e2a6c308649b053ab9276010c09b922ca7533c7c4ab53a7927e46149979210a74b252c27b906ea74704ec09c8954a74323d44a590e9040a43d29cfd1c113ba49029cec5631f814e6e87082a124814e664a1825902c643ea9cbcf5d013e47229cac415018a0fe29c9c2c505354e4634586871e714e3e2b28fc0a71b21ac4a5938b886a25229c4d14f1eba47229c3c85d20de4e162798948a707054c9c0c16b246d4dfe49d80c9267d4df61cf80c921a14dee0a99379831a48da9bbc94304b6025c90153758b5e24149b75373920a1da443c53718d0e42229b7c76926214db649d85b50c52404a9b5c93b106216d4314872d20254da643f887d0eca198c79e4f0990fa3c2443b53678ebe49229b2c72526c71a3438e5361819e4c9a9afcf3721c64a329aec5c125114d6e0d38193127e3dcc84d5293a52610a49acc8f723b54d5e2dd893aa6ab453c1629240a6a724fc0f49351808e497a87dc94323f6260487d50999282426480a534f8d1a22e4458534d864e033498f534b85820b4c4aa5349807a03340c89226a68f0c0491d4e319c6638c49295345a47e1c7410c93438e82250a9a0c21f043a3cda99fc93b0566021c917533da29e0b148e0533b8e7a1c7c9205339831e06548e0533785520af4920533582d248da999c43308623cda998d20d133246e2997c1e503d23cea996c73d0e421c72995c0d9082a0fe2994c7950f2e21da993c2c50552063c14d50afa15e2522868c09d010e4342992c2b705424272991c93f0566054c8dc5321929623d442e91daa63f00fc0d59226a63b0cdc19c8f36a637218c4328f38a6331e4440c5317906620b44188947127611f402491f4a62b33946669313996632ea988c82d0fbd44ee4a484f902da493a7f0cfdd257e2f1c97f8f8b17b63f8489c92c5176644ec636930125962f247e88c97260a41fc5ef8cab197a3f8c7e78c6f190632646568cbf25a6334c96c8ce325b633cc96f8fbb255e349c7aa8d331fa635147f28d5520e644d4958530f9a5a350a986cd2d1a7d3d6e6918cff1eb54c2e66e8ceca61332dc6675307996e3322982cc91194d4c0e89b8c7aa603319c63d4fd198ce320289dd13b1fa144e689d9138a5ff2f045eb529997822f72950d29717553f765ca8baa9fb32e545d84fc59f8a2e1a7b6cf6d16c53f7e5a48b62a54f3db45ae52ad96922d72955d2ab255a332a955d2a9255632e2954d2a5255232a2952d2a5254e324a952d137254a31f289bd1371fbe3f647ee8c2aa26f44dc6344fdfa53e3f7c9508beea53f4a7494f8bd8a53b4a6c94e8bc2a5374a5c94d8baca52f4a5c94c8b96a52f3f1494b8b889f8b3f347e28b729f9b3db47e68b5e9edb3f547b68b4aa5fb37646eb8f3f00b6409401952fb883e213a97cc74d0b214bde429858ea5eb214c2df52f3919a232a978c8cd0b194bbe4888770a5db244433b52eb923a231a974c91d111d4b9e48e86749eeb24742c5513192361912899c501014d3efe29581749f973f2c7df51239f962b5c891913315d93f567e58fd522622b62843d0871ee94ace84392b2a55f4abc95952e59a96356a971cd491ab54b866a58d58a5bf35246ac52dd9a5234e296dcd291a6d4b6667b8f64a5af335c67452d599aa33a2969ccd719cd4b4666a8ce6a59f32bc66252cd99623312965cc8719394b266448c9ca58f322464f52c59f8e31ca951d2a318e93e2e5f18f8aa5872f947c552c197722f3295fcbb717994af65dc8bcea5772e3c5d0513fa27e2dfa95cd13f16f93efe56b8fd49f973f2c7df8aae9f972aac5614fe59b5a3f927e4cdab1fc93f4e6d68db09fb736ac6d852b7a56e2d9a7b8d2b716c944fe95b913f16d13f5e7eb8b4ca56f4adc7b88fdb1fa63f247e58b14a56f3f5c5a852b59fae2d3a7f2cdaf1fc93d566d08f549eeb36447ba52b39b1e3dd28d0cd8d23414ac66c591a0a10f359c84352af9aca421a89ecd63227944d66b0913c9f73357c7dc4f659a0a3d927ddcd031f753d466808f51226a34327a8cf511a31) (ReplayFast.packedGroup 6 0x55de3929391247d55d6865881eaae721e44ed887eaae33d1c1ea8f3aaadf01248dc50c1928e0c7c860556d82d6493aab5c76111ea1f9a8b7ce6f1ce645baab4c8f711dd4d9e4319366aacf250c8fd897b2405559602f893caac72504912897122d5558641a881aaabf017c85353678f0a4d9aaaec76d249d556e40c93190f1e415aaacc2bb0479555e45b9468aaab1cc43969233008a24eaaa9c945229e0b44a7b939eaaa3011479d554f85a23e1aaa6d241229e412aaa5c7250e564842aa4c1512a8f057491b4f859f1e386c8eb5545aa8a3e148788f3a9e17251c024848124513b0e91c8ec31e163cf2aa2c93d023e02548d45543a45e38849164ff5929608647fa5541883a027c1df50e58c524392722d1b91c8a48428e2c93d238a27548e3553f906a2072723c23d1c8e0902a9ec123024a2552a9dc15102c248daa9cce771e7554de49f8665117247b29f3cfcb1faa51dc5684f779066107c1ee8822a93f25040b281e524494f7e7a58f3ca8bf517c3f053e1a7c2351c97294e527bd3ef67de949ea51f4f849478f77193632b464a93e69faf3ef45ac8941127e2d14a1a8fd716c22dd2a22cfbd288944de9f093dea5b34a3c96c4f5b9eee4a3c7ad4fb9a7c23ee27a8d28f1ea14ad67de92b4a2734fb489c54a39f7a4fb4a51913719013e369f68f8ca53b3ef4a51929d17b93f3e9f68fcea58b4fb49624f719f7a3dc2a9acfbd1fad3db6a518fbd1ed94ade7de92b6a607528c7de93ed26054aa67de93ed29464aa2950cfbd29464a8294dcfbd29464a6a955d4a327da3ef495552a5a9463ef49f692a5194d4a9ea518fbd254d4a7e7de94a3253d54cea518fbd253a2f5a7e2cfbd29463f127e6cfbd29463f327eacfbd29463f527e5cfbd29463f2a7f0cf7727da4f849478fe0a52f3ef4a51929717614aee95c92baa55f4f849575087a7c2421a959d3e1256544f69f0913ca26b4f8489a52dd9eee4b7296dcf7725b53eee9478fba9ecb4a3c67c8f64aa633ddc692552f9eee349aa96c84123d154ae0b69236aa532514163926eaa4f3cdc7cc952586020efaa91c1a1034a3cdaa90c9492a3f05bc8fd551d928a47444c4902eaa373ce4a84875d0fbd546684a8bc8aa2f22cc45a8956aa2b107c424951386060efaa88c93d083a46a47c7809b00b63cdaa87c93f055206748dc550da45625a4923550b8fc227a43f155098f8a1f1c79c5507914648faa82c93b080200fc917546190625182a81cbbb04e22ef2a80c3cf07ae2552a7fc947070e01148fb54fd86460ca479b54fb92961b6c48591e2a9f34eb427c94f78db6250aa7ac9450546498282fc94b09ee417aa79cae70c622b92a78c94309f205bc8ff54ef9ed2199412254ed928a1b6c4a2909d0e82277438954eb8a52207aa74c945034e539e16291d0a9cb355c69e8d40a9c71cd48f654e19a9a52246a754df928a0b1c06191d2a9bb528c7de8b591f89536e42e91dea9b320cc2008820a9af0e0c1c28954a9ab3f9c17c837ca9a71dac2dd87dea9a3022c3ef54cf8f165336416881aa99724ec9168977245553262bf855f1f81531e044825b048953164a082c502de45aaa61c6c90d9e250c10d94c1858a40baa5fcc771932326ca5ed19118fe318463554bb992a325c8c88c61260152e67aa94b7a56241cca5054b58a4e4702a59c0cf0546149c93054b188b22522a57c41f06e552b6246849b0f1252ae45b88aea953054c12254a7860a432a89fc8f5294b1d8443b52b99f7a4ae4a528b572882527c89f54a59ee244faa20d43516853dde68f938d1a413ef65848f6916154f864a493e11281528ea518fbd252a3ddaa51c93f29463ef4a20893b0ae23ddaa51c9471eee013c7de54a19b663f92a4fcfd7256d52762e491cca81b251406182cb2819526e70d8e19248d52660ce9497891211caa4ac9490606524e244924ea923066ca36548f8b6e523640587dca0d3014483492269f873f0c4a4548b98ee31faa44c88b11123cf2a43c497091622aaa42c1a7035222a2a41c40b07f1520649e85c9239542ce4a280c32165422e181908aa8ff49a49339230a8fb3d742e783c2a8f7107c42483c8a8f3125c24588aea8ef2b9c0938ae4a8eb033c40d54738606104c1e4547180b651b2a37c85d11dd51b601e9226a8d7473c75c91c8a8d3251c79e93690eca3c3491c54679296242c8ee5465921613ec1e454638c5a18bc4ab54618b721f7aa2fc9d30fcd51762458472a8b717249394f05928a069c165906aa333466478291eaa8b3250402e8941092605bc0d28f86a8af0bfc91d54558082489a82cc93d0b9e41629f7c09127dd514e31a863312ad5146927921d05f6393479d53e79956330466893e6a89f0e3479d544d89ea1372a25c08f27dd4fae4a282c527d551265b581f716d9511e5dd870b1779448e5bb8f7d96b24ab27e5cfcb1efa448aa22cb591ee225045bc8b7b286a2d845a18fd6a8870cf419f91b8a8833ddc7b78fbca87f3254a1ecc6b18fd50ee5b586b716d93816923922f24ce381479d54399a9a222c6a75437a48e3814917543596d607b45b6543399b20f6c66d543189f20c0c1df89bf079550be4a48f7b13664872a16cd2f1a8150ae49e809f23ad50a67ae917aa84f13ec27991dca84b2e445cc5423860613cc1e45403a2a6500aa10c86728293b3e5dd870d177942e666c90b919b5)))) (q (q (ReplayFast.packedGroup 6 0x318c656919118d64b3463f8c951956330496992d91d1a1f0c651953515ca3f547ef912317162e645d78bc517b646047c68c6b18fe32546559083083e212408e8cc715a23344a6e8cb319c63f7465d8cf325fe33347dd913919be54bc9808cef25ba4c147a893072a624c2c69a8f5b261d3a3640f912d137a581c4a284c50956579c151893b21f257e4b0b96190f122f4caf88ba52bfe2d0c87b9503047e09bc55482a3157626f43e1852504ee09d488f8b91098a2e0449d8d5d053a14747468cd9096e366c67584c71b12582c418881eac172b947ea9445171a2e745d995351fbe448c5c58b9922fe2f7c7f18fcf175e2f145ed91811f1a31c46318c6b190a52fc95d92bf1f164a8c96387c3194632b49668947232231dc63f8c951956330496992d92106107c424811d198e2b4466894dd1966338c7ee8cf325fe3eec89c952f25ba582ab0cc7c31062206ab03c4c50956579caf895ff04f624fc4a195e70d1a5842afcce212bf139463a0893cabe357fc49f84ab098a43e487b8deb1bc626f43e184b72176090c85a823f127644b47108739103e57c413d868d2c05585eaff893f0956131487c90f71bd6378c25b96171ca242ec12190b5047e24ec71087392be209ec34696029ca3585c20f95ff127e131425590f721f212dc7289607047a08fc713868d128a09dc13a91a910920f041818948abe3107c25b894504ee57c442483c106062522b03c4c51c4226f489684ab1c46090c3e1881b1286585c20f90f721f212dcb03827704ea46a442483c106062522728c9432c2e107c26284ab21ee43e425b8e511c42388c121961104ee09d48d4884907820c0c4a44e51898a2e045c892bb2a062e9495f89432c2e107c55495ff168654d425590f719b243e44de87c3194612dc6cd8ceb098e362411e823f1ca23a34713826f15ca5844292851d04f6447c151827704ea35745e98f8b12762aec8d48fd5109251147ef912318ee331c1e08b8d17160d945ce8b991966322c5d9917f175e20c45ef8bc510363f8c5ed87891f9e460463192a318de3e349658c8318d652fc83f8c7f195a4b4465f92d919a2338c6798fbb2a5e4b74b05913925fe3f74a6e8ad100be2502b09c90123d158464a290e12c29585eaff893f098a12ac87c89bd0f86207c896823f04b6389c4a184c5095608f44de87c3103e3d7cb0b8973127a58444a290e10d1a584ab0bd607054620c449d5615a386279491f5607928a4384b039584ac271d048e15611854620c449d560f99be32cc984560da1da49263b09248ac1731dc9808c97195632ec6668cdf19de3d44a988d35261e3d6c9859307260a322c646960987220e4c4aa4eb5905a318a9cdd30b1eb557ee1db8cc6a96f24f420e805f21254c3e6988d4725ca34ac957930f1eaa355ca5b55ff898a12ac4de95ff0f8646b44a395fb103d56164a2878f0f22581479c86d7247d57fe26284ab21f212dc4de841f0f8657fc7108e2304860a8415b95852c0e250c9d98940ab0b44b440d8e2304860adc15090f92c0658144a255ff898a12ac4de823d056608fc713825b12860adc49d82a1128a107c87c8831103657fc11f825b128608f4159893b0542251487c85ad0db24734a4e9585083e08f411f939b1c4e453c30891d8abff57fc4f286d723863ad43c78f38ac0f251436c95fea96f44d4a5b56058f1e3d82b01c945238648fc8a789e524015806ab090a38f16428aaffc9452482453cafec741128224f402f91d8abf720cc418912d2bb257e6713823eabef252c8ea89bb24a956864a081a72b4157d64188824a41324fc909896f241157ceae78f390f1e20629f3d3e715523f2c5698ad129e6030c55d8fd4a7cf24ec55e8aa927cd57c649e82c7235157be2d586c72b9557b60cb819b1e6d5436a86893aabd7199445c8876abd339cc79d55e7847a388c12155e592862e948c795e3975e2f12a71c93f0ada538aaf0c93b157a4f9a9f2d1352a5e4f92894d1291281577e4168946abbb23eca3055db91ee21fa85dc2592175576649d8049056648caaebd24f1cd64872aeac66110ed574e4a280cf29e957464a584f5040a4972ae7c7c90f9a3ce2ae6c78f0f92206aae5c7cd0b9a47328b3d16722d156ee0d68dd7065600fcadd55c9824604948a08ffaa2ff2f2c8bf8ba5175d571e18f8f96ab8b20b43df94cf21423ce2ae1d1d1130a40f2ae0c7cb109246b2adfc37913620ddaa66c7bf299956f62159346ab773cdc8679226ab7315847e05447a88e3b3c79e55b788aa2552adac7bf2b6720c440d55b197a60a345e855af927e0aa49084e079c0e382c91955ad83f607f44aa55ab817e030479b519fa30a467c79d55a9883e432c1bb82f700ae3ceaad3cce31aaa33cc6a28fbb2b4b54bc699526586064992ad1c93f033255eaad0c48d1f0d567e39488bd23d1564625c84c3099256447169494ab2356444a4559da142206c3c59056ab3752244a4816d285d56662da8f3cab2f2524245924eab2b43948e3559388ae2522ac8d38112814c469ab9310ab1f475c4c191d8a703068c9c0558d9ed221d2ac5c6db2b13242c4775587878a26c41e15585aaca2502abbce991d2a55dc4a255838e8245eaac0c05f20e9557e4a0955f20bb250402b848d06ee383482e557f80aa4202abec7270b7249129abc08b26ad55ee49f847d2add55e6a448f471e75) (ReplayFast.packedGroup 6 0x2f4c8c88c631aba43dc2638d89225e0a8411582a304ea2d0c55d8fbf1eb626f43e19623225e0a8c49d8fbf1d6a2124418881e9eb750cc6958ceb0f86328c63b91bb17222e04a228b8d173a2aa487c8fd52a6a3f7c8918b8b17322ed48bf8bdf1fc63f3c6378c83193232b46598cbf2a064aec9608f8b258a4b2c96692d325b24b6c6cd8cc719a2338c6798fbb2a5e34cca7295311ea233bc66f8ccd197632ac64a8c7f18d63e348c08bdb178a2ebc7ec8ba529ba025c568825500b638b47f74eb5927a017c4a04fbfac4644bc151893b04ea26f43e18fbf137a588c2928789128e464463b8c63098a12ac25b87910f1e420c5e98b81225e0a845a18aa905462aec3e1893b04ea35746cd8ceb098e362475a91bb172251145c68b9d21f23f54a9a8fdf22462e2c5cc8bb522fe2f7c7f18fcf18de320c64c950325764b047c592c525961f0c6518cad259a34ac20f8849198e50cc9688cb325b232fc96d8cd119c633cc7dd952f1a665394a988f5119de337c6668cbb1956325463f8c6b1f1a46045ed8bc5175e3f645d294dd012e3d6a75ac831103d3efe7c7841f1062207a7adc11d15a144be3c489471f4244bcafec4c5095612dc987961721a658a620f884907820c0c4a450d3937a1f0c418881eabe320c440f512fac4626f43c489471f421f0c897841f1062207a897d07d1281420e6f58de3051a0a0c13d8e211f42585c85e8e8d0e8224f48d489732105585e70c8e1d04813e8649d808922bd588e26289bd0f8612dc25589452c463e84b0b8731225e250caf891c121a6588caf891c1098a12ac25b8fa1128a585c398912f128626f4b1495fd2c46251426284b71f42585c396873121ee3d6c4de883322ee4a547b488b923e63c4440684ab1f7e3ad489789432be2470436c8ba517222e045a18aa921f22af47ea95351fbe448c5c58b99175e1cbca228b8d173a33645e88d2b2a063d248dd92bb0f86328c6cd8ceb098e3624659882d128e42ac4168947098a12ac25b96231f422514b0b873121ee3d6c120826704de1464287846f08ce3a4a855cd5d115222ac8768f2b1f8234f4855861915a631dca6e91911fc158a6b148f5ea1a758a440d56078f221e3cafc4e93883e535c1bb805f128142ae6a68d4f29c2221c855518b99be4386a988cef1ea157c68dd8bd12a062e442628b812bfa2d0ca228b8d173a12ac25b96231f422514b0b8731225e2e945d98bc917be3f8c7e78aa921f21cb455e8fd52a6a3f7c8918b8b17322ebc5e28bdb23023e3463889430e822b4ca6e8fdd25fe44e46368c85137a3efc87b8f5b0f8657c41208e1d1282438441991771d6a3f4464d92bb25823e2c95192c7194632b4966914f04ce09bc49d8cd91a563da46cd8ceb098e362402f91d923163a4cafd84111ebe46b4968894719664b648c88cbf25b632546688cab19c632ec6798ccd1f76337ca978cef1a663d44a9894e51aba143c24690df112a581c7178e5921a5438640f805f2315585e4a28deb1bc6470c91f914f13ca42f40498942abfb131425b90f72c463d6c7d089450956054c4c781b11c4244bc4a182411c3a413c4de87c3127645dc91888332b56206c40f8f45083e1e44afe504f8e5a58527adc945045a022470c8f5b127544be4a28deb1bc642ec04982412c060224396893a9f43588c4a290f71bd6378c4de84b70956131449e8fa1131e06c489787c31c423efc4a2874123861cb449d8089048248cc70e8833103e107c42483c106062522897c943217644bc120935701123864985893b209e1794b014fa1898a12ac25b96231f7e26f426284ab096e1f0cb1190f7127a3e8449e89450f8658443a091c323821cb449d80892c2e090470e96291032107c42483c1060625227d0c9431bd6378c85d89451f42207c89790e12386453c4a091fb02de25227dfce252c2d3e864a18f691bd637a46f1841f1092440c9bb80971c5a264c1e08fa10606056c7df8fa2ac531e443c795f8ac1f3eeca978d3329ca54c47a8960f19dd447e63b8d2b21f2540c8dd8b91105a447ab13cc771a562aa487c950323762e446518ceb235a207c88fc94718c620c48c88c6f157a4b2c64194dd20fe3f649688bc525b22f6c96d91811f1a31ac88f562584de099c4aa53b39bd6378c9d956238d1a25129d9c9432176024c9d956219106353ab0fc31f2bbe460ab0ecb6b03f22db2b0dc1290c6224f283ec93d00be41f2b05d3b312854c3e7128e2b048138867108e2704813d6e3969602a61724ec80989cf21b53a36346872d2bf21c72afec9452bf24e7c8a795fcac0f251c3c994d723f157e636c86d71e71434e94a803f23da3cdc70b90d2ac2f25147158e1f2c2d57c64a28e271c36585e12090e12c0557fe7788f3ca23f34ac63b94bf232231fc6568c95197e32ac6688cbb19c633346798cdf1f7633bca978f511a6654c4a7251bba376447c4a250f99bd637a45738ae527fa04a449d94f3127953966958d2f1a8e4b949578f55294241cc95894e5226943dea8184c517022e4495d89bd0f86328c25b8d9b19d6131c6c484ab21ee43e466c95ff168654d455496172be22e9495f95e72bf22b94b03894517a6149488f82a304ee09d47c58d5d12762aec7ea94451fbe448c5c68b8b173a2e645d9917f175e2f7c5e28fe317b63f3c8c092a31f1a31c463b961919061e2496394bf128e)) (q (ReplayFast.packedGroup 6 0x1d048e753638e824d8ab37cf610e821c72b36d0e12cd7337c670918d198e4c1ab34c9450546433c84756678ece517a889ce99222559964a282a3019e423a8ccd5092c19598eb31893a9d9b3b348cc56638b6a18a486d5661885610b4b07565f8f7e594ab2ec7cb10922062889d153222544ce89980e0acb72eec1368bbcab533f9cad45659883e571ab2bc78f0f224142b2ac945211e261c8e8565391ea3e3295ec74123814e2e4a484f327163f0a9f4c8b927d14b0696092bd17762ef45d98ba7135a2e92b28c8f710ed593e41687bf104959363c888a89d9b490c76692449f8f0a8c106829a9e533ca49d44f2390ee3c8c43d55d1a1d223d4ae852dd9bb637847cc82fd08260efa7c6c94b23b6279c8ef54c1928a069ca60552f95a22aa47e54f659eca54ba96dcf6525b546068c08f8c9ee33dc45bc52b7a56e2deaa97d52f25b94fb6a978d349ea33d4466e8cf09f9f3f3c9f68fc718e9592e7e78c70aa633f3c6374f519ea254c27ddccf51f75583e06d960eac93126c4a05647856e24fc15d873912755146a288948a68b1b4434687252689429e82e90a6abfb377cafe560d9d3a5832b22c5290546033c0d39392a70f4e349c356438d9e1a34392871caa43104c20f9638a1071edc84155538596554aa04c90b12865024a9054dba9b6252aa38c0c128e150863c39420a6c3149c9b053bb8d9e252c36886c327754cee99d8944ac831b342d791cca70706349c1531f86564c7a8abd157128d45ce4a484f522e5511602c9444a2df45bc4a355b78f9a4f1a9b3c7d126cd44366a68d4f221a56daae1d5c312894e062169380a923032ca48539fa73e2512b1fc9491cce39d421f563d8d96196c34392049f634d5c7d84fdfa56a3f7ab1dd14f0e82405ab1cc831103d572e36395caac6f1e443c78f38ac6b24f4849898723b158ce3b488b723d558c647a8f08ac5f23ec8ee562d92164772b15c42b1f4710b479b4fe18d9e476a749c8f5129542ae3b489050fd13ad621489489eb71da44a34fbf99e63eea80fc94b10d2407ab12c1a52bf70174913562789063d5aafed33328ad4aa642e88f523bd3ef63db8fbcac1f037479b5199a3323cf26f7c93f0ac254da966c65f24094a8e4a5852721e93ef67c09082a1a70834ad8508391f6420aad8c2a30481420e3649588a45748ac4c29232ab9716bcae5562988320fe27f4c8311fd146ee06880d51e6d448e94a91eaa25b1da49e451a9927a46a44b89092a5b34b6496d50f7a1ee2502b11c303129143de87b9623127e054c7f789bd0f8644b440d87932c4624fc02e819122461314b1189bd127e43dc3e1912d103e12ac4c7930f2c2e12dc8dd80c12c5224f28ddc9bd225a2aec8dd9082a247515489151bba32246ecad89503172213145c089bd21f2588c49f8b4521ee054c3e1912d10361e4c869943516ea2e2c5cc8b5915523f5495690971fb22f145ed91811f1a31dc7de8b8d173a2ed48bf8bdf1fc63f3c6388c83297e4aec96092c325464b1c6518cad259a37bc0c8881f00ba107c255898f261e585c7108f6919d6131c6c484b70f12318c6358c7f192a32acb078d5d0f2624fc25b84ab0a32143c83a845f114222541c283832422442c0f3895504de40cc22a8948ac1f34aca198cc125a64b6496d841f21f2540c8dd8b911b3658a4b07893d15a6476495482d11749448e4de912d2107420c4a3511f8f12251a869d53515522d847ef8b571f963f545688abb1fde016ca22c0c1032251b27decb451f7a54d449f8b7916f650d45ab8b60a1071f0c3c4881aa25b131425590f72c4624fc4c78e21106644b441895d9105a251ab11d623137a1f0c25b84c50956420c40c841f288a434c4de87c32106206420f9623098a12dc2559619109224ec1519617261e0f041818948a1a724f402f8940a88b5114b0c884912760a8cb0b930f07820c0c4a45445a88a09dc13a8f84a88b3884b0b91d904fe424ab07cd2b2c1d420eb118deb1bc6131425b84ab210638a470d8e21054609d449d90bd2c3651148699629020a44bc8e250d3927a017c4a05445937a588c26284ab210638843e182a3127609d413b9445137a588c26284ab096e420c71087c3054624ec70d8e292c5220c440f54459f0a107c418881ea25f01844a05083898a12ac25b96230a4a26f43c8878f0f12251c8418bd318c61e4c6ae851d0a262aa487b950323762e045c892bb0f86328c6cd8ceb098e3624897827727ce585c98792b5288a33645c68b9d25823e2c96290d3223e44bc4de96230a4a1e244a38c63098a12ac25b87910f1e420c5e991bb2a062e045c892bb27ce51145c68b9d25823e2c9628277261e336495a96170f26357428e8513155243e43e18d9b098e36240858ad12246588c13b95fca24724ec55e80891eda090412d826f04ce2e94a6b8bb317922f7c7f18fcf2c52207c41995d91686448c5c58cb31732589c66395fb07760df44ba8940a23f24f402f8940a1a7434c88f8947261e585c3e181b3036258a440f8833225a47d412083850706589288fcb432bfa3f7c891893b171602240618b9904822b445da917f04de099c5ef94d71fc63f3cb14881f1966447c66395fb07760dea869c4c50956588c13b961704fe24f48ec80c3083e434c49d560f997a334c6718cf32c1d44be26284ab096e588c29289bd0f221e3c3c489472106) (q (ReplayFast.packedGroup 6 0x9e41468281050a030c071976d29de38a407380e5127a5dfcbbd97870f2622843c483031c7a1c949dd871d12821d04bbc578781865dccbbd977f04f20a341408285018e032c071976d29de24f4bc389412ef24d3c18188451096226cbc4874111721a3436d96430e3a4cb4ad8872f21d221f478b9783243d5e264a597211fe14d3e9a7885d12965c847f85787819e3d7a71ec947048a56c4874887710fa1dac8fb94ff1fce5b7471e8448af0b37fc1ba5783910e255abbdc48b12813fb641694cd10361f0c92953bb8d864eec1d78fecaef3250c0b790faaedb13ec27994f712961efc87e89ff23b95dcebb984fb09e653dcbb657739c52039c07280cf0196031c1428281051a09e414497732ef24e34999977f2f025dec6ff8e0921195dee49f977b2ef95de61448279051a0a0414280c7019603940739773127e38a474797791c520a1414082890602433cbb88f3b1bfe38248465779aef23dec79d5781927e039c072969b116e46e47229211233e38cc73090ceaeff10b421590ceaefb3cec7378e730f7e5a8499091f70e221e4c454577b9282124c8944f7baeea24fc7bd815524253dee71f8f7aaef337fc704908caeef2174a5557759c9a39249094e8f9cee39a47378e7307aa23d43df90ad128e47dc4a08f7b02d64092856c7692e555dce49f8e291cf2252c999925324aa3fc41d883ab0f860eb41d790e91d0a5dc4bb98769105a1f9ca0d90ad1e7638249089213118238b4ac695791ef55dce4a39773127e04cc70492111d1e12044aa848f1eb15dce79d8e771ef605ac4a0577182c2053c91b576f92961efcb17576d92961efc87e89ff23b953de27984f929ee252a85bc8ad114e27c485b8946aed725246cd84fb1b3945fe5da917ea007404c4e89002aed309c41368f3aaecf149c91f5765832a2502bb1cb812ec22e0aa8cc943174e2ecca8c5761841e251436e820712855d7e09591d8aebb20ec4a3575b85fa3cdabacc81710221f9ababd5a51a895d5697f9138aea7107c40f5295a52a013c49f5751809e4912ba7d4d706f95d367218e4f21f55d2e1e3898107915d263678945019e063c15494c2ae8f0b1c0ce82a90186149414d57458566531aba1c2c512895d06554893d15a651dc7e655e1891a0c7c1b94fd595523f54af056d797362ebcb6b573f905a5cf67b5881aae7754c46415739907216e43ee57378f0e1e3479c57359e6e5cce04e83beae6322dc43f572f8d961b3479c572d9fce099ca6b4fd59faa3f2ca798ad2ae5720b43f357298e5a470ab93c52512895c9617b841b06f95c8e82890572e0a250ab32c5272cc95c864a49333060655b2b8fd33324e95c763499204ae373da443b50dba1b6404c985804f2c8e46e29efc3d5100e4f7a81dcf5d013e40ec4a15719abb224fab8bd181178a2f6ab8ace4b1e755c4e71b912aa03325141509018ae23389c79d570dae1a478ab87c1ff2a394606b4a9180a2735a5489c4fe3ad2a3f8a961d69525853e2eb4a8f8aa6075a5498152a5ad2a4a92b86c9e323bd5c2e41a8824ae1313ec27991dea7bf4f7c79d569b91825a6c4a3570785e648eab82c945058a40f2b81c0d700b2489ab80c94906064a0c721924eadff107ca3d8e1f2bd15bf67848ef31e7956263e59588adf7384c70a912aadf305bc22456f79c26385c1df56f590923d7a70fc3c91c3e0efab79c4f309f64792b78c2a127255bbe64294bea03b252c3df901caa1f24fc024950eaddb1c9c38e56eb90c24b32b74c213074a026c94254a19976334c96b92d925be4abc7aa94a120e64ac489a8d551a8a56947df96e799c64c54b72d18d198d50965e4917f231e5092b71c4f312915b8649e805f1ecd3b4676887d90fae3b0ab6fd0e911ee08f2b6ed59329623ceab6dc83308021efc40d56d996d61afc5b656d7a12a2f12b6acd2b1a5d55e6a589578abff3b04aff91f09eaf13847ab56d388fe5b4646089469ef3322c6468f79289d5b3e390872f12ad5b36b5c9144ad9720cc41693b6ad933d3479e5579ab2655e2b63ce211f415b1604480fcad87250c16392011c8244aaa49c94929261224b60ce43243d5afea9792aca00f566480356678ffe599aa49d4931291579e15095e6ad7b219484450619fce4182b5dc94902de565ab5cc25d04ae2552b5bc94503524132b5acde11bb63fbab59c7912cb95ac63c4882d10355abe4a1825902ce559ab56c37d12e60de2b55c6d30daa3ce2b54cc8b21923232b53c49300be0dcab52c93b05465a8e49d811f1f415a7eb4f9204ad431e24a66569dad3a2522b4fcf6312822524249924ead3b124c810569b890a22e449f569992820b140d39022acc724ecb3189cf26d95a5e4a5885d2cbd5a565f4964717cd4ade95b8b5916c15a4e65187c319415a4631b86391e795a3e100842d2a5537f67008dfd24255a368a7829b20d607fc9a1568b8b9e51aab44c3f908060ff44aa568785ea48eaa9bc93f0e4a54da810c94909ea4082a38c19f28e15a1643c89eb10f95a0e02f841906e55a060f581e712a959fe42e905711dd59f62d691ccacf737746ec8949266613d40b68f7aa4af3884987961724ad59e629481a7053559de6ff8e09242959d66688d4519c63efcad2503f968a3f7c49f8b7516ee50d45ab92aca10b251406782a9128a421481f55b39ed656cab39c7c32b654e4e0ff9392ace3) (ReplayFast.packedGroup 6 0x4f2abc5c8a50e393fb6b4091fcaea320fcba853dd8e024f72b84c8311035467e02092fc9ddf024c8ec527981b24902bc6c0412e054cb64a38401276d4a96bb19693155231dc95254b9aed64acca5c4e8fa12a2e92bbdc93f02aa4824722ce4b04854d0e1428205268647026fed6dd1e9252229c4c94302ce250c12c90ff2712480a772c7691dca3ce47b58ec926dd3b9676e8ee510ed5e0e4a5906f04223fbabbfc28904f20a3414280cf0186032cbbf97831bfa1e3c3c890570f12251c42e8793060624f447a87bf2f2a23bc722956f2ef63a3c91b577ba19e3fbcbbd95fd00920d141a9876b127e525c43f868d265a41949408f1f1e4e3c5c716577b851209e4722956f051a0a0414280c301965decbbf97831bfa1efc3c7879120ae217447a978d2f2a1e244a38793060624f48678fef2bfa1dac177927910ee21fc7878eef233e0c0cb8494932e021a34940519fa33e1974b1b935d1e7a3d1c79d910507b61d042e4947b28d5467e90491b9068625047e181cb211542de02492329c5b402caba4e45851209e41468285019e031c065977b2efe5e0c6fe87bf0f1e1e4482b885d11ea23bcbc697950f12251c3c983031ed239147168fc3128139168678fef2bfa1dac17788772d3622e444a8893112224fc0248e452b5e49e43f990b7117220cc418919f246542de40f841f1c3e3cec70090b6a4f31dac93c87e728be4d5c41992329bfb252c7f884f31d1e37f272ccf691cb137f6181924f0926250272cc87913fa5632747c16b128149d65e38b911fb95e0e06580c7050a0a34bc1927509125dfc18180cf1d1e39646fe8e5926ae431a6fec947063e02247af90cb29263f9abc1d7831295396672c80cf2efe0a141468dfd1fda251a72cc0cf10661efc40d4e899e9243226fed27509125dfc181977b019e0a3413c8289063e525c7af95b524660d348654e8f89e653dcbca56df8be647aa93ad77f01960a1414692751fe22174b6f94f711ea5bcab6fc28501960a34bbf828904f2033c06380c3127a5dec93a8ff110ba4ed4b2e90cf06065b7c14280cb051a5dfc1448279019e031c061893d2ef649d47f8885d276a24fcb2e83031fde1374b508f5f2b6a251c20f947b204a0124b6d8e1f1d1e48ccb848fe71e7608d46fe56dfadbe03ac07488f5233e22a438886950d263a228cfc93f2d3622dc72295af128e4094914919f1cb249a2b6fc85d276a24fcb6f88b7128e0124b6d95b524655b7e42e88a90e225e526fecdfd06f54ed645c868d11515e66b4d9210a4eb49d4bcc868d02a624fabccce2d2f3222a445c8153127d49d693a8940af3321744a5938b128155be45b956f128d5dfe06580c7050a09e4144938d26665dfc4a597990196031c999894b276a1f4c3729320a76b396c7308f450196031c999894b2efe4e347b093b50f22415cbca53b5a7d25d3c454893f128e5a6cb6d93b4af33433c7a18e332f325b7c4a58279051203a447a978b0fa61f447b093e92f3622a2bc5d1db0e2222a4b4d88b923715b7eb6f978b1c664e044a0578b928e55bcbc588a8aadf5a6c45c956f127d5e6eb4d91b8af33252c3c8878f2072415c9905797adba4882bcac94b0f7e4c82bc9c4f92d755e4632f9650af1f5d8c55492a7212e51047e2578184d2255294cd29923013fb6b50894b09e63fb2ad4d69b11515e1e4a588f71fc15deebbd894b019e5a844a389412f0e1f0c2498303018e0a14140827905122174b2f932112865de438886e30dca556ca628e271c9658dcad4831f204a22a445c978122755e1e067977b12965e1c061893d11ea252c3df830310ba4c84bc6947b2ab55e36a7b96f2a7031e244a5885d1e864e04ba7978b8e221a54744d03923b55dee14482811c122504bc380c3127a033c06580c7050a0a3499997832ef64ccc4a0816b1d115dee86784f31fde0c04a3d96a11ebe251c3c9934709260bbcbbd97011e755e0e99989411fe205ac744c4f31f85394e4db9222aa77107c42483c0aedb473c2e49636aef723d442e8e1b1c4e480436d96972b123fbcac34f7b928e3cec7f382ef23ed5c263df88f510ba5c247bd577d917222b2ba7c8b710ba22a28cac477127d5dce3b48ed12e555e1ebc3977301ce039406780cb018e0a04144868d232a4e34999977f11724a044a58e291c125d3cbbe5195a32a5decbc3976d060654ec9dd8e411c9e1122a9dc289232a0a34067977b050a032cbb6953b1ca6033c18f96a1128d394e23983032f0e394c7448e7906fa106c86f96a1128d590e73b97899c9e3cea71ec7412f0b1b0c9b2574f9c9639048b54e099bfe3824846553ba4a63fc41d587c3075a54ec9dd961f06f946568ca97730d1a5e1c7298e892eda0a14140828d11724a0445487930f120c0c4a3974f232a5dcc34688b911521e3c3c9964d25025db482b87bf060638a49909701243e4eec73b83791bfe3ceaba7c94b24a649541d584e11eb25d3a8cad7871ca63a24bb680cb050a0a041468289060638a473c885d1296494c92a8ff109c20eaca9d919525063d6473b89551e7639fcbc253bb9c52382caf45787aeda5dcc71480e701ca038c061893d0196031c1428281051a09e4bc389412ef24eec9999696a7775de43a088b90d1a53bc9dd8e3d10ba3fc40b58fc2a69f106c7ac4e3da50222a43c98789060638f29ddd3bb26c95e1ebb988b90d1a))))) (q (q (q (ReplayFast.packedGroup 6 0xa6ac6bc27d2381635636192bcb1a71c9cbb356418b925902a0ac6931ec25cdca0a58d18a4e476c47d894ab19f3d2c7bc58cda8c6400ac36d86d1279632e8c78ba6b17362e489c58c99e9a5a42c63d2131ed221dac62d1212605563eac7893cb1870f6c3f158c185a2475ac5fc04122f13846708922eb17b1d04389581183ce6042c5dd3ed1a896016209831d30093ebe8978faeb173611497f58b798c6251c63b91912ff15f66bec9244b16b139c81558b3aa5e3f548598abab1632d1449f986b92822d64a1a986ab15f2514867914cb15b31fcc3958ab95ce04ec57258a7b14e031472858a9a81e0a6ac53c0cf2381629693a90951789628e26484ad0479628614691c0b13f43b4457589d905a1e2440d585b882a616ac4dccd919b60f441ec8954af4b252c27997a4b0f725141068433086261eac4cc043242540661629018a2b7250c160915aadab338c65d8fbf199a3d948c596d4a6a32f7c7f155ad927e56b49a897c4b12f3534b6e8d4eb12b1b0c39392409eaf14441ff8f56b1276164c48cf61311f57e43a091c0b11b124c4a05389ad5e4e22af4cf6121da22b2a92c4f31e6e3fbca924e0d9c3e3834af4588b96ea5e72c44c8ab13fa229ab9acf992e69621e9bb96dcaf4f503cbd3565392962174b295885a04a61d2a72c4df09b94e6eab8939aaed734ac6638cd125ae4b6465d9315199a3efc695976b2b4a35346a7943929ca1164c41d571231562061d2985ab0ff02541ed83c0b0fb054ca95587bac1e423ab99c3a52e6561e604b8254b0bb16bcc2e5877a1ee3f9ac3acfef2bfa3cdac39cc952f4161c64a588fb0daa476ac37c0492b5d61b61688f9ca513170c944586ba55a425ac34c21104263cdac33c2c123f9619670e8e2b2b0d618e416881ab0c33dbc02491eab0bf20ccc0c585d8d8e5272a94c945018654a2ad6ccd919b65f141ec83d12b59616e04d83beb0b31b64bdf51ff934247fac2bc6db238161566459692b0a708fc4c78240b0a3054cc1a584fa12e2e6ac26c0972c15612eb0590f12175612649e8ad129e64a5ac23d8331e75611684b8fdca7bf336466d943327bd610e8d09072b08331b463f583fae9a54e29efc80b27bd60f663f8ccd30773254bd08cbaa97752ecbd057bd91ea5ef2c1cc7692e6160de2da880b0fd160d649f82a1031e4822c19c2f707020deac18d7af1e9a511a964ccc7176650945ef8fe32a622ebc5e292c919062f6c64c91812ea231ac9678c7f2d2549d65cd9274b05f46045cd8bdb24eb2e94af28baf24e944061e483c505ee4402c16cbdb230160ae0429234aa730f2470f9538b053027493b90f1010a3ceac13c2fd077d60964a38047070e45e2c11cabb127624f456894f325415aae4a596ab20396066c0c8946b0430bf491d4e8789ce3a1c1e4581f89ce137c87a581d9c3e3f9a7abc2b51ead606eb07829aa87f50fcbd05819a3f225bc8fb529fa53e44e2c0bc0d30136475a89bd2df2b4a4f8e9f19136afa30a8410697d0b02b1da447a941ab02735346fe8d4eab7b0e8cade566b997a3334659966ab0230ac4908580f812a46a2c06c05901824c7aa0fc12d283d602e1618f8eb0133dd42be5807abf24e7aa6ed4dd1e6d4bf601f92fcb00b0e7420080cf07f1563e04f958eb0070ae42048f56a37b030c15191bcb0035d8410691c09da320b43c48824a327100445b8905277a464c2d797371da15ffe79c97fd8b965902982c769116e241443b5303a6064a9498297fba3223182bfcd30126094cae1ce840126555fde36286c71e715fd6400950aafe7563c49e4fe1929623ec7f057f1928a1a34367923ea8b74144a2d57efa732440abf6d6372b695fae2b3862b24c54e561ce840127294d8e36d9362afd3083491f57e7927e15b445d9066afcb0afc14e91d0afc7439493157e18ed21f72be9c6d92fa55f7e4a2868d247d59ce1ce9672afbb3d0cb1b57dbaec2086491f57d99d7e404abebd7610db6423c1508944a87f31dc4a38c63232250fabeac94b09e64d1c8a49252afa71734b3e57d1859645b2be7c34b24bd5f3680285b521895e6e2dc979aaf9715c4be4c8390ed247aabe3c5ad0b964732a74c94503fe53a2be2d4331e765f0e66c83d519b55f0610897a6a97731dc6368c7f297555c666c8cdb286655c485c57bf8b5a516abdec7690fbd5eee3b390e4af73599c80357b78b6a5232bdad6b921f55a3e0a9968eaf6713fc27a91deaf63591c396977aaf5f2eecbb48bbcaf5b275c8e557abac6e5ea64248824af4f054c91b57a5873a41babd1cf491e79546e41c951aa9474c0c98254618ec25182a6ecfef22314ac69589072a51f1ecc4249638a7c3591c150923ea94313e44a4576baed65282b6ad76b27da5b549f054e5aed65392b49d6932ed64a3abb1d7631552537289bd76b226d4c16b499304ad2b5d8c554969529454a76554976325394b3eb4992cea0ff5a4c83f4f6d95523db2981caa92ec64c0a950caa92ec64a8294dcaa92ec64a6a955d6932ec62aa4b4a92aaa54f2aa4953529f95525d8c94f553395525d8ca994fc595525d8c7e24fcd95523f327e5caa91f95425ebb19096a52f5d8c5549296a5775d8c95d52b9aec64ae45c78ba29eab5dac7aa5073aed641cabd0d69319555e7ebb18b8caf3b5d8c5c55751ad2632b29c0d381128e5d448fc5381907215c4922579b9072) (ReplayFast.packedGroup 6 0x12c482093b91ed2199411e841326fa0fe486680ef035657eacddc76b06a265cacdcd0bb2c153fde3678725247d4b36482865f259a16e43938f631fee47eacdbc727247d66d6c5896d6b3672f147f157698e165b24bb459b19fba3f54c5856df90725b7acd7c225045e40aacd6c237044e40aacd5cfcb1faa2b4cc778abcb16b137cc5a53f399064fcac04d8091f5d66a675186631f91490e49d85690c56490acd3c049080248b2cc0cc6d33016696b40925eb347433c7e359a19282124c4a4574192762af4ba0599f881e5a02b9cc9f32e71667664c9750b0472aec49d893d15a2608ca79999baeaa463cc9659999f9662c2ccbd92d2542463cbaa599583ca4822c37d86f127d3d6e7ad91eab3271da43d15991927e0accabd598f865a60829cac32727296636707922eb17f251c19098bea00f251429382a130f56626cc49006b31701240cb9322b15b31dc8c898acb3131d8ca2f59878b5a23d43b488390fbd66164a5931b2cbd660ea079668b07b31acc1e598198fe60eaa23d4471e8e5eba7f2c5c520f13d567aa8fe4b2ff1e24455597d8e4e1c72cbdc095212565e68a498d8a9070ff4a4159778b924722bfac9052fe9632e94c98cb253965d67f192c2b1cf0124c7357f58b6e5fd2cb9d41b1d861f9acb8ccdf1f75636606198d8ae1f2514162970eb2df59ac7dd596d82a64a32cb5c0c52c5142164a2819d210965a6b258c82b2cf010c92f53f399324fcac67d8cf2d5165964ec9078a5f34be442a59638b6a20043f4568f83325a3acb0c65f10ed657e87488f52bed64ce49e80bf32654cb64a3832726593f2636193dd0dd5475687488f523a93f6e7ed8fc8a59331dc8c892c8b2bb5ba4c0690ccae6713dcb99595b8b5a1f7acacc8f52b11655e27997831fe16556af2982cb2a724ec41c85632af965464e191d4b29f0c74b144e7b9cf62552ca6c2b3045245dac6cc2a9031e6362ca5cfcb2559652664c979eb2730e74c9c5947a012403a986cd311a82355c89a90871fb64c347e454e7928a063ca73562789c21024b13594595a64a3c55e56d599063264ba892d12da9650e0248401245d650657393a315c964feae887deb27b218436b86590cde5c72c9dc6c32dd964e62799252b26f25242498940afa3063cbe856d598fe5e7cc398cd12da94c36c218fb91aa634ac986593598c264bab36d3092cd94ef6918922d26ae4ef2c99c09b212562965c88b991fb26292c98ccd319c564be7e897a118ee4c02c96cb9125365d547479532b257087c7ff59299092207a92ec4e509be4972b96d72d04ca535abc0cdeb012642f27ffc94305a23ffa892cbbb177a4494bc059279a9a55e46a75925921651ba967d6572b113f3e8dd90cf127a4a3c49d57219bba3764b905343aec24d0aa2dce9d1d2a516ab8fc2211bba5c7a8ccce991d3e46629b1c72d26c5637e74a98deaccb25141069664ab77376c6ec95baa5874b0c7e74f8b9f163f3a962d2c325893f4e7c592c49eab3d547e94fdb9eaa3f6aba8d751259d648eba88cc0af3f5d4465f4f719ee25e7a95bd2b72f3d3f8e5f08fe2af3b2ddcbce592189f625229d4c63d0c6e18e431d93a926d15bfe42496fea57b4af44a258d5b1aa2512c47d88f12896256c4a8944a657149c99558018d1a6002b91d7612e454356b2390d4b0fb0804c3e5817b02e24f2c5ed8bd1289607ec0f894ab23f62544a257ebafd624eaba3c2192e8d5e4ebc98948aacb107c424956506ed59c6b38893ca2273a54889560d9d325832afecddb2bf9597eb2f894aac8b07fcb2258efb1de2512c2ec7c130b93d5e2418f56a5fb030497e5003a00624eab74c0bf2dd150863e294209f6f0c147db4fada25e3eb27d5d12f1f55647689789390b013ece7b48fb2b1d363a493a56439c56590ab6bd6d724e9467e0cd919ea273010c09081e900a6483a97fd2ff2271646e870930919bd602e49e953d30162552abfc93d024255fac8cc213010e08f293fc08724fd645e5738ae531924ff2c8acf6931fd394606780c51ca24902c89c0872ab1560e4a185cf2b0548ee178923ab2233fec7c7590fac8e0aa491f578d86525e32c86c0d330570234c15590b907a584ab78c18f2de13bbe0c8818d1e6d54cea999138a41b0554906578d83225e329c0d3811275586e49e961b1ddd6426361871cb20f44ac70e91faaf9f0d24be75851b0a224fac82c6e52c6d4e069c09178b2072f1494c58e9b1d25b5a8c0cf6904794a7694e9180aafb55f449d59019f0a3f9ac7fc8b70ed221dac7ec82d1092207ab87c94505425c3ac7dc4f72fdd63e64248ed0a1cf171c91e57ad927a4394bd690e6a7c74b7c9f158f7a12e3f6297fd2a1212a4bfac7ac82d0f12208ac79c78910922092bd5c8312f554686ad28d2f1a8a35046aa8d51226a4682c78c31b30414fceba893f31f7d627ec4f98889faf3f5cbce503fa07e5e72bd0cc972f41627e45b86930d2a5cdcc4f58ef8e826252c76d14f23c1482e997920ab00b149cc0258eb92963e047f058e9b1962f12c73c40106c550364a08b59286a4a92706ce0d07916076181981caa5f54bc7ea940d157562be21884332bda62bac72ce2b078141ce3c4885d295546868438fb91eaa46847e990731fc9638e20e9880b1c33da443e572b8ec6201cb9558df9d3656ca8cfc0d5233d637639e9240b1b73d84c6a58d98596)) (q (ReplayFast.packedGroup 6 0x11cad0dc1f31e7568467389a109ffb0b447fe5259a29e0b1492c5a1980ae0dda7d1ce5b1f45685e45c885d10ed685609781351e75684e22a844f12a968467329220b41f107c20c881eac5f252c367962eb41b07c40f78954b417251c2b6883911ea22fcab995d523de3c348725155928e1e2c8aa52a9a552252ad04ce490475681ec7691d6a4b31cb492c5a05a29e67f6cfe90a6b4073cec7f3805706fd68069dc840107f167fe42491acafff3fccbff59fd812a5fcacddc1ab337567ee7218e4d2ac53fe6137826b1e75448e4a38f370f1222ec0d591232e0566f6cde87c31ff20c7c4a3882d23053fe67fc893d083a017c2468373060625229e4c16304a967de1089382b37b3fe449e876b337a148ccfb8793063e251c45f882d279224ecb7491b71e86677440d59f99efa5104c455701929213ccb8059f79ff224f420e805f091a0dcc1818948ab1f24f402f82d12b1d38b6b968e2d29ad67d639d91e0a5f34be497d59bdb37a10a44a459bdb37a41bc2798948ac4358846a659f384264a12cf8c089246167be36b9636b3db148c4e285250e5a64448da963912861ef43e087412722470a9e4c793063e4f22cf5d63710494a1e21497a4a2af455c8764e6d9cca39b41bc52578112495a7fccff908522522cf4c30506e55326a648f38b3a721dc84887de9ff33fe429199bd2f4a25227fccff9085225227fccff90f8666f4ce9906f09e62522ce9d9d31ff267a48a78525273e1b5c3b5928733d60c7cc8859ebb3d610a44a459eb9ff21f0ccde99eb20de13cc4a459ebb3a63fe4cf487c1229e14947af939f0dae58dacf4d9e908522522cf4d1b512854a1e4a388bf33b95e2e418922e9ff33fe42148948a6bf607ca6b4ff99ff20c7cc8899d31ff24d7c8da8943063e453c3b5848d103e3d7c419980111721e44450878f32be21dcafc865d273e5e2c79c81a705021724943847306a667529afcff9063e6444ce9914f0a4a4e7c9af8f5f0dae1b64b1b59db929213cca4a535fa36a250a7fcd89d128d674ece98429129147ae89795beb3bb251c4fa87c11ed6428c8aa59d3b3a627d43de99bd0ed667743c9831f066a251c45f91eb0aca3dac7a191b512861d04afc894932ae14949cf59ddb3a66774c888f5f0f8666f47fc87c10f7a4e4429298bd0dae58da7fcd06f09e62522ceed9bd33a6679c3e18943274a6774cf25911883e1234c8859dd89be250c27b8205091a4daccee98fb00ba39bc7388e651cda0bbc7fc8f3726be05a4ced59e7928e679c246841f3221679e3c48f5eb2232524c888f96b3cb081427b902ab3c722e443b59d3b3a610a44a459e189de4d3acefd12f00be472286fc40f21bd67769b595bf1cda63eace9d61f0d1a674acedc22f21f56756b23872d245d674ece999d533b667742468f5f235a251ccef98bd034e11cc1a195beb3bf1b5c36c9636b3bb14947af98bd0dae1b64b1b59dbb3aa674c8d6894733b637b46f58e6520c1676eced848d26d5676e4a1820531f54fcea9893f2b3b3250c27a816f2255547e4a184f52a3d675e392972f247d6756ce9841f1f2e2522ce9c68d33a563eec7d8942b3a7017402f912f337a12348da89430e822524c8891c90b9213ccb9099570a4a3d7cc5e86d72c6d64464a4805d00ae13cc18197212e02432c7f796feb39b399473690caabc72e64af1982caa933fbc87b81a32a923cea8acc47d22b1600e23c98029efb3f7c7be979caea7197443b4ff98a1e1464102848d1ff202740e5960b0796095c20796b921be485ace2cded338938b60f791fca28f1d048a359bdb37a10a44a459a3834e668acded9bd0f7e38b449e97530d1a673288dc93d22366442ce8c93d33926442ba9c525337e24ec41881a7091a587c239989d128e0d0cba99580b37f149406199beb39f25242799720b3933994736837eb39b66f4ce699bd1c5a24f4aa996a1128e1efcb0f99c8b39b24ec39690a5247e1b94bf659c9927a017c246894909e66722ce5ce651cda5ab2ce4c949127a5c0420e83032fe60dfcce3c0951fcd4686c068f36ab1f24f420e958e9f77331cb35931521c23eec8d05963a6d6440ace2ce6f22014d6e42291629c5b38b429294ed236a250a716d9bd0ed623d442e88b910fe38b48da8942a6d7015c1c395be9c5b217447a87bf313a251c346961f091a1b6c3a094ed11de1c744a481a7120e24243908303250611cc44183431c5966f6cde8429129166f61ce99bd12761efc396876b091a1a349b5893d0832017caa988f510ba22e443f88771ed24d6c42e88f5127a66f449d88310f7e1dac2468205251a6714cb1958b129245cc27a93b32af14d6e4a186db2b1623bc91f935b1292446cc9080d925065b841818e092a71671649e805f09ee61b404f92dd23654daecde893b0e5a1dac246936b2fd64d8c4a188f510ba22e443f948922e5670e7538eab0cc257fc43a59bb83463cdacded9bd128e100419885233376396c26584392772104c1fc59bb873a66f44a384010a460cc43b5996b127a23d442e99bb300a53b2cddc8b910ee250c7b499bd128e10041988523040a4a34cdd93b91caa5a72cddc41307f14d3602e934cb37b0cc429187bf337a250c36d88bf0d1a629c47a882d0f125064cdd839d3383104c1fc59bf834e0b2c7e359bd8662148c3df876b040a23d445f9311236a4e3472d84cb0872) (q (ReplayFast.packedGroup 6 0x4ddc8ad876120ae3cfc79b809d2c1644ac12e825921760b4c7f394b721be45c2d14d95d271a24eccf69a2f2cbe250c4a4842d085668a2caed1b533da5a5c4a1598f8736663ad02c93b0566650acf6c48d33da24f402f841d340a657449d92870a4a1cb43469614b40b250c10284f705a2027c9d99399234a4762cf6d95d127667b494355c7813a6762a5bc381296d4a1ed179287127a017c20e95c712914a1e9438429129156f683f92d0a50f657449d868d0e5a46d494389430e8220c4c88871d2c0e2072943c949236a4a1c9b18942afd35d84bf4595db2ba271428c85232b7a250c27b8205345e66f4246936b340a453cc7d838105ee56fc865837d00ba3d7c2079429013a0ed4a6e81a302d24cd487d9591335d68162469a2f26d665744e285250a32148cade89432b1e13dc10299bd273e681442499e700ba38b40d18169266a4ddc0a88fe734563ceacf3c41f091a4dac4a184f7040a600cadf94af30660e141c199e731f6582c9a580972bc20ecc26f8fe733ca40cc3678e4921696816246936b128613dc10298031ebe681489793972c163fe485d82f706fa103cb5c878926996816246936b128613dc10298032b7e0e141c1838133ce63ecb05934b09be5784cf286e50dc658daa14c943040a600cb0596b90f124d32d15c2f721956576d17995d087210dcd0095bd128613dc1029803337a12349b59a2b229e6784c7d838105ee56fc865837d00ba3d7c20790cd013a582cb5c8789269968ae2469a2f26d656f44a1995d086e10e4d15938d2b1e0814c01939f2852107c4249a051e7e0174cfe983311ea12c482b90bb0d9e1d848a299e2a85356f44a1995d086e10e4d15939f345e6804cde8f5f091a4dac4a184f7040a600c22e87890f221e3c9a6917120ae0e0c1c098fb21764d2cb05981f1eba0ee41da9428b40b107c21c894309ee0814d0290ccb3fb12349b5894309ee0814adf838507060e04c7d90bb2696582cc0f95e187720ed4af04e2d883e250c27b820529ba68167f7809d30956576ade91b5128556f6d1799bd2b7a24f4c0699bf32ba5ba4a6e81a30422681428c893d083a6574cdf980d00be600c246936b2b0260cc71699fd0db61b0caa498b4b40b068c49e841d00be123434684732b026814b08939f23861b6c39695f720d2022411a95471fcd38b61c2893d083a017ca6b953d055e0b0c71699c72fe556f6ade8429129156f6c8887412b7a148c2928f5f345a4e7c36b9636a69b11d41c29170ab7b56f42148948ab7b68bccde95bd091a68bc9a6980529da688aadecf5f091a1a344a499cf09e656f4a4a8f6311421e3c3c895f9317a4dc4cd1963703aa3d04add94dcb403104c1ce9a00b007143cc0159e9883e10647af531188024024cb54ff987020e1c7fc5a2d8e8268b2d18d0bb281168ce17c838106fd68be4a39a2f12761e248965a2f891a68bcd19846b346168be49e805f083a25241818372b46768ccd17894b11ea68c44a388bf0ed212344169155262225248da8303128667a4cc286db29da1d04b2085c926ba4774151828729d613eca579495243e44bc02b8f63290241e476297691bfa56341225a33b45e1efc4a55123ad0245aacf3d0bb071e5ae2d17da31091a68bc29189c533cd68be49e99e906062522cfed39f229e67f2cf4c05f083a0dca9c2c19326cf4cbc0f153d3a8e23cda779cef332ca4f4ad18da3126ce4e142148948a6cf252c3df989d128d4e16d188947313a1efc3e1938520dd67fe3d999feb463251c45f882d0ed24554246841334624e349b39a31085225229b3c94b2cbe23d43df957323b6477cbb090573242621c9b3805733d168c6d188947105a1da4cde848d073a6084d17893d2dd2673c8915a3192961efc8da9653128568be1ce8413128e12344a492832e020c0c2799a2f2a72015c1b95a2f8f6663e2d16c6d9273d66e604e99b8a3e31c9433291f0b457069c86782c51f8d5cb62db86eaa7b70afc9ed59138e5a644c49d4ff99ff25cb28c3c05f230d50a6cef95e0a96f0bdc1be5a2392962524ce799569d8f3b1c4a351af85a246baa70d4392f9a5382834c349069a45daaefc793063e577c4114fa39a9e604c4398ec0a79b4f344a3512d928e20e48968946afc7250cafc9582a0cf24ec39690672fc5498e17c8f3ab4173b046fe55ffabfe21f2bf1c93b0e5a5f8acded9bd1296682c3c98331063e53344a35a0b891a682c49e841d00be0dcc1818948b44f252c367901cb417682c24699bd344e4e34931894b0f7e1dac47a957323b6477cbb0992126d6621e4a18949060605bcc439220b41766f44a59a0b0f7e5ac44a35a0b8826498c4a19a27271a66f44a5876b091a23d4ab99a0b344e66f49318fa2b41724ec39697eb3416252427c830302de4884d0894b11bfa378cd014fa39cb6250c9be99bb271a1dac4a588f52ae612344a484f9060610b40b78fa334524ee49109a111e7e41a44a394b11e76688c9bb95092ec2476a931da27271a66f4b2f5a0b9276251cd05856d24c5689e8da9a26a4af42ec92b8f3aadf313e418196f8b4534df49a68f36b44f250cd139a28b3a31cb491f4ffb927a107402f99c91ff66744a5b914f285168a6cde9652b44f66f43df894ab44b1cb438e5a23917e19744329040b4430b444a1562d92961b6cb165a1d834e6872d0fd9bb1e6e01748115a1d8a52) (ReplayFast.packedGroup 6 0x460c419841f129264441819515236e5bdc7078e049ff7237c9db96bb0a4a2514367911909722714ac7893d091a25247e199cf2e020c0c7b195ab31c646dc7fd5265883e4edcb5d8525098e12e426489c524ca107c2469a5b2e022514392964703261dacd2f804303d2484447b984cac47588c1df5265891a4edc88c84c70972143c28c89c5127a563c4a19265091a2714b8052658f7e23ec4a48fc3339e4a0c18192651ec656acae483bf2a725caca888f5d1e8e4f748a79048b09b5b4ccd15a5fb38a3cec20f8e1f06062522ce2ce6f1cca51ead2dc48d032625143679241213a696c8a78943338a697c79d98653099697e0f29a5ea76f5aec49d96cb8ed657763df95dcad775aec418893b0f7e587cb6556bb8f7e5aead2fc16322d569767b099b6ad7714944a286cf0a46206cb5d8523103e697449e881b2306107c29289450d9e12e4264850f0a32697c8a786110e8225044a18193091a67f43c48947276e4d34a5b8407220e22947c88f6329b9697e29289450d9e148c40d88a524f95aee49d88a5336d5376b759636b4bb148c40f881b0a4a25143679a5d1276537430d88a524f953768c1850f0a322714a3894dd128169764a286cf114a66dab21d6432c15391604d8e44b2f724f408f997ab47325240f281e9265e0becd1c4e45ab223cdab88c9450e3e1cec9205a5ba13a395c4a15a59a29e017c02b893d1e761d0485f4e579282064c24699fca23312b426485230a1e14644e287bf22321dac72a8e5734b20bbc47a9a5b2e221f7c9ab89411c8a430e3df881f091a432a722cff930a55c4623e8831106620b498b893b068a0accb888089218239140aa84652186090ab88c93b0566391cc2995d91c0e5c42d2dda5922321dac3df95dd1276012429289450d9e23d423e8e5509722714d2d882f104e69744a08193215e5aec441894310ba51bc829871f2c2a57ac44b914310ed69763df95dd1276012447a847d34b9696e88c9a5911ea395c72a876b0a461efc26384b9138a1f9c40f841f0fda2524a49848934b569764a286cf10ba396423895732bb646e444b9647247d696ec0e90cab4b3148cb508946b4af0ab41215119898e4462d2ace432a714686b7491a0b3cb1efccf2894aa35f2504246805f235d694e27b95409f1326dc1ba553d928e1da4838c947116e41c29d1d3a32a7a4712ba9c7912c6e43b4ba95a23b4461e947c45821a04a608288cc437223169460c789409c4b389470c83c4b49f38a470d83c4ae7b58dcb9e50b1928a0aa48585a4d9e6e4094d25d5232bf5448e4a0818f224567e695a894116b22d84cfc5a49973254645da9424aa7f1e24a9f50b792760aa485b5013927616e44189012aefb3dccbbe5a4783e625029c7d38f1e7169162dc88390fd1690e18184132d4e026ca095a41882668fe1818e1eb47b24fc49d89470092550c9d35a3baa722174b795a39aa7242bad1bcfd5256a2d84c458b9b252e63a494e5a35885a10ac9dc5811b02224faac6c949060210acbc957699aaa52e689a94b89d8b3d84b0a548192961efc8ed54eb8d9a47329aec94122d6575c99755bb917222a2cd1c93f03d2010cc6354018cbe5002cdad9b51fc5632e94d98caa6e34d447f18bd1237a49d2c07c93d023e603aa99cba72a65630649e809931814c7679b931d2e05671e9c698fea6eb1f049ba5547929640e48ed5a1b8d8638f499c893ea8932dac5b689412892686a834cf5d0c26475aaa4c94302c64672cf1c6db23c563ce41a87cb31e54516bb094f4b3fb07a402b90989d1f145c2908954a9bf251415181ff29bd39160aa8e450381584e4179612a53b3f5495a8b6131164ab484b98a517224a6c94e8e8f2531526623e9498a0675cdcb068f38b30b596cc8b59dd89e60c0cc7191b6b4474fd43d38f88b3db67b418f894706621e4ca66894b344610a44a45a23b3da0cd418f894706621e4ca66894b2c3e1f043de93910f663d7c20f848d1292688c8da99cf09e60c0c2928943236e620449e98bd0ed222fc36b99dcafe7251c45f8f5aaaff252449e805f091a05bc840957f05a245cc27a95d7023e5fcccc28f3aabc3104c02b805d1f3254e2cc2c09933766612d15c41d1f2d4cd64a588f52669679e0439230b2c74e64a5b9962b35f428cb85515d928605bc8ae5335a636476acf2c7c30f7e6792a27c395289d50a641690a3103568bec5b9306af531eccbd4582bb0563cda86fce7306fd66167268e4303c560aec3495ab3055681e9fb9a06b1db24f402f907d31da3e3ad07c3771cce0dcac99c72d247d53764a4893d00be123420e92832e02673ca6e95c93265657670e9384b2131d04c845a0bb416442acf6d9ed12966574d07995d33da252c47a9985271a437cada87bf23b61b8c3729636b41f24f402f88310f7e683c7cb8948a1bf104ccf6894b11ea66149c690df23be3e344a184ff23b61b94bb0995d345e12344a48303085a10ac0b7922126ee50a492c93910ec255cc22b94b1340550a69bb8943273244ac7f3809d06fe4a1e02e8f36a1bf67b43df894aab8b01741bf5985b2ba67b4cc291b5128566164a587bf0e821b6cc2c99850d1668927d1cd4f10da3e8ad14d05723b56576cf6893b32ba4e34d14965f129623d43df91db23be648437286e32b8a1234d17936b2ec2250c9c699ed129623d4cde8949310e05bc216842b2ae6)))) (q (q (ReplayFast.packedGroup 6 0x601ad1ada351291621e702894526ae0fa43c987890f221e3c3468947314e250cc438e5d1c0a2514346938d34b2592424688b911596966c438e050f221e3c4a2868d314e1e244a383f107ee0fa43c998fa9cbb252c82b97df3266591c49d8e4704824ee412d8e5d21233f9cd1858fb9286417ca5b936b31f6415c99e58879c0a1e443c789450d1a629c3c489471ed24e3440b879321d268a425288b9221667b4456964926d6621ac03ce33271a38144a283f11022205c1fb8793300e3814cf68944b00f1e243c8878f0d1a601c45c88ad2c92251434698a712864e348749a29094a4d5c1f09091128a1a34c538943271a43a4d14825b34b14246122960b2c8e025c8485807928a1a343c7879126ae08f4b2396112fbe250c82b905eb14f2514b0a95f90e5a629c49d5a29b452252ad2cd0e9128e4e344a283e907c21294848872d12764ee472d8e5d29fe68c41b9838121766964c038942a12322e44a389450d1a5f7c8e196152122674c8a7876b217e3f9cc0c91f7252a47b2719d38d1c0a38ccb248463128a1a3445c88ac9c6738dc7198e3b1c723d0c702894526ae0fa43c987892c6e1a344a38ec9247e4704c999647229e24ec1229325314e250ca5b90baae2b45ac99297149c0b033c49d8e052c1e3d0cba953ad92924eb47e157538b5a58dad18c37b12ea0df2702c0cf127616b44a080db01ba0fc440b83f707d225243c982ff09260df41b98e031c0a4e34999894b2cbe4c84954878912865d8427d8947058a43fcc0e8381346138163c994570ed622e47029752b4bf583c7a19636a3d31cdc8f44e05a3aa23d4106894ab4b71e4c8ac911eae0f0bbcb8359c5ac8e1cb48e94ffb9292487c4cb921aa10b25142949084a1d71afc875521984b2079490c56cb957a24ec568893d212e5d8c5b58b6d2876691cc8b5589832624facaec33132b9405602b9014a24f25041659126b0af615c4a2595d891a5a0aaedc93d0832017c7c254038cde500a8f3c9d123cd4e763c68f612739577e3d998f8ac47250c102915aa1b7436c4a45325a2d638047c34e2da38627848e04e1993324852a7dd4fb129542f645c88b7127e01244a358bf8926017c7c496a6a18747240938626aa0b4ee4a828f36b2db107c20991acaac721749da4fe9929655963e594fbac5a27fca7d4e4191ea5202821c4131f2d5756aea904310fd4d4e4a4933321b70be4b4e541d8d1a507276acde11bb63fbc27b83bea703107c865897506f5389620f841510395b06b60924eb04b1a3449f54d3b242242c92956bb8dc25272ac8d591127e14944a299ed12815146811916b1c025142916c8332459672e4a399cb070245c2a49c9490606524ab43c2ef2d0d48b649d8045024248b2c74d8e9314966f6d1b982c9f774b7c7dd4e4599c24382ab4c6cf2ad14f2612c93c8ab23148cac88e450f2656d2722c5232b223914cde89472d7612b4264850f0a32534cc2987bf1062207c20f8ff92b022502a69d4d308e214944a285232b2266f44a3847d2d76131c25684b90992143c28c93570f7e23d4ada88310fc6207c7838ef9083e609471285232b2220c43df881f083e3914cde8947070256044a04e259c4a251c7a581552f624e047fc90b51daa436a712cf3b1c4a1fac3c8967e9dab5f6476a5381a2e24e02a69d59129a666f44a396bb095a1324287851930a63fe4cde894726a6011c26484ad2d76614c23895911c8a131c25c85231c8212344a04e4192823904c3295651fd13906ce58e40a9a71efc47a883129a539064a08f3b265e3904ab153539c8a66f44a3847d0a4647d441987bf103e107cac08940a2333cec7f382f92d595646ac8893b1c8a44649a999bd128e24ec722980d12814d4eb748f369c8b24f4722848d128139162928523337a5aec26384ad097213244e28e450a4a251429199bd128e11f4b5d84ad097213242878519138a1e4c3df88f526a6251437286e32c6d4d4e4a0819333da2294450889526a649f49f098bd229e5dec4a1996d21865c6c3b598bf07023fe47f390bd1c32614ac5fc94708fa4c5cc5f881f325238b2861d9ed2af6090c49d8ff9217620c417b90c29c8b59744a3847d063e25040c98e45264a46d44a05325928653b499293532ef63cecb0b930f2b0d39164a3838105ee432c7af59bd8f12148ca665967b2ce3cea9dbc957110e4a0aabfc941265e3cec0b29562a4cb05bc1688254aca31994b2856bb92821efcb5d92650a4a2514367852311f655fab5dd2650a462384b5d879310315aee47096bb24ca4edc88c84c709721494291850f0a3266f449e9471083a3914b1159bd832625143678819235a207c4a3883308fa01248fa88a5070a62f47fb990f128660449d380972a02561ab5dd265091a064c9db96bb0ed614944a286cf09721324291850f0a3227143e5894911f666f4aef957f11be242c93889431cca45cc0b795db1216250c246805f05a244accae9408abb724f4ae0965d103e251c98b847d00920e0cc0888953426576aabfc8ef114220629e9d1b727a54e160b19384a4cb499420f8849127a4edc88c8525138a2174abf95912b5555fe4a286cf2afe250c47b9588a4cb107c24696bb098e12e42648525138a499420f8193276e446426384b9138a5b2c18f9910ad9724f497e8e452c4549964a3926511c65b2c7fd99c534b6591cc8899cf2e02) (q (ReplayFast.packedGroup 6 0x2524c2596b7246a251434b894106622524c25879307ea0fb41f990e32e9e5ada91ac79303525d3ab5bc4f91296494c9c688b711521a5cb5b584b929213e4871833112820fcc1f683f50f265c14c258df7246a612c19883f321c625041fa970530fa3a743e887932bbe593c425831d06de21744a3882d0ed25d3c83988b7282a48e47808fb71e32443c46788c4b0fb0fd44a0833121c60fccb82984b30fa252427c83ed0f265c8cb279515013a0dbca0997212f2948d64a5925321ea4ccc9c690e91e82027491a88b726ae22a47b087bd26dd61f63c986952e9d612e1f683e5128225240b784f90606124c9108375244a3934aef8e0ca1c70ccc19690e2af8f3dbc9175271b24213dcbb750038c0a400a7c9ce611bf63e4aa26c37d1c060dcab89d6bd2e26252c49f881707ee1e443c793212ca65d8482b8943128a0a84a738940a7072174bc35713929224ecb898941102e0fc49c1894309ea0fdc837878f0f22251482b8205289a43a4a3784df2d7a24fc3c489471eae0fa43c9849302de4decb119271229e0b4499e9339127a5814cfe97c7309659f2938c94302de124c83790ff1eb25becaaa94d724e240dc17f8df31e6d4e0e4a296bd127e205c1f487890f221e3cc498947127a250406b98bf05fe46ccc349382b0973d74c255331a66224fab89c93b2e2616b44a4987d0f12251cb5e893f07e20fdc1f49a5f041a3d5cc9c879328ae1e244a3876b102e250cd1a97592c6e218472a878f0f22414496796f307920f644a093f933495c4e1f88811102e0fdcb8996371e86583c8ea998eb0fb61f4c1082190f12251cb5e893f07e20fdc1f487931e86583c72a8f5709ee137426f8941058a48dccd2587d8b5a58da91bc4991eb1669649f818f34620e0c1a18345334960862d696371e86583c06d8789128e0fc4c1057138f12251c06c893d01b65af449f83f11022205c1fb83e10f265c4c7ae85c90b96250c10c84f709ba4b74874960f2bda48dcc0c876b0fbd5c4e1fb83f1102e036406d96bd127e2044b89960f2bda2524c3e91cd2ec224f4a2d9938b0fb61f44a15237ab0e250c91b815f31863f9a91bd2372406053cc328fe6ae27663c8eac76b0fbe08348ea4e3b9c765c4a719c4f51291629ecf1894aad7b1e443c796bd314e252440b88111c661e443c78e05326624f406e96bd07e20fdc3c99a350fbe1daca2b9a5f2d765f52c53c9450d1a629ad1ad1d5041a594acebc9450d1a675ab5ec793102e204471987910f1e3814b5e8943346a217445c83f70f1264ccacd83e9128e24f482d893b261618a431595d5248a22b482b99d112820b140d3905d129213e479052459286217445c924512824aa427f88d910fa2524a44816f09264872aeac817264167464a2868d20ae674282dc0cf128a415c990559b9c0a5af44a19a3510ba22e4acd894520ca67b44a0559b8f26205c4088e330f221e3c7029a3510ba22e4c99893d07e20fdc067930b2b3643a482d559bab362522d1ac3f107ee4e92c99c3f107ee0364062894512761a34c9998a720ae4e944a156bd9c0a1e3c3c883f107ee2274b5e8891113a2264702878f0f2238cc1f88811102e0fdc3c99a35274a250cc5380cf01ba24ec985862b0c52252c10690c523aa57544a4876b2fa95af649e80d9018a2514c53893b128664cc82b93a4b46b227444c8e051c66205cd1a96bb2cae58dcb5e8f63275a2502d1ac8990f121e3c3c888170f2668d482b894523d2518c46c92a8a8c70fa4a318946a3d368d446e878f0f22415c4a280cf102238cc98589431122226470283f1102e1e4c4a4959b819e24ec315862909ea1f7c783876b21ca515c330960f2b3621f2d1ac89d2c9238143c483f1102e0fdc1f487931286250499e93211282250c4a38205346a129ccb15a3592860814a2689489c0b1e244a3878f0f220fc440b83f707d21e4c9c68e05346a38149c68789128e1e3c719881707ee0fa43c980dd01b6036449e91e91292598499988b92efa22b483291532d7625044a182c5092605bc99292a909f63c84adb9272b46b25143469057314e64cc4a0893b346a22e4456964934b2133425898fab4b3415c9904f2192860b142498f5902de5d848e891fb054a42ec7fc82f9346149ce4a180dd22a649cc4a08f5d058a4b74b0794112e2547a640b88111c66381406e80db019e24ec98580d9127a22448f457bb8cc23dfaa31d6491f1a536c8ed894309fe5d844a082c532c547a69c688f523d2252499994db1e4e518c78b910b2ae61984bdd5463a8c63c848625555b03a0c0c1be4e05929638144a280dd01b64ccc4a44e5d91fa24044ab52458d421a8c9224e0592961a347028e5d0d1a1e443c78e05314e25049c68789128e0fa43c9914f1172555272ed1c30e5a24ec9d88948b00f13849a555559296250c10284f732c667b4c43d649115938164a580dd01b64ccc4a44e33928238ccbb08e05128a205c3c8878f0d1a629c4a18205264138ce7028e33273e453cc4389450f121e443c7868d2fbe629c4a383e12f2a250c9ab894921b6124c0b7951f217659deb3b95549c67621c702894507e20fdc3c8878f0d1a629c82b93a51285621ec438e331c0a251476486cb2c6d621e70289451c661c94bef4e33a71a38144a283f1102e0fdc71997610f221e3c34698a712860814d1491e309fe4e82719ce33310e) (ReplayFast.packedGroup 6 0x58dcd3853b39282017c9d94ee9ac6e2062cb2c949050a0a34d3b9a871d4e24ec4a185cf0e824a3ccb28ee90db664e2cb2cea712760a141469a77350e4a3c4a1890b32713a9ed43894305120a0406580cf0186031c49e88492cc2451c4a18ea7225e4ecc4a44ea79e6e64f44a08f45225e250c3a088491e963a9c751894905fe124c7c38f631ebe1e4c3c4879106f23eac4a395cf2bf23f9c2c4992932ca04c489885eb1e2a1c2432153b3928205acd3cc4931f0d394e7299a78aacb0bfcb565a87b4ee46d44a05947b28e252a9bdc16926f569fe5a181af168969de4a08289050a0a04d3b9a7f12966a1c06c80d501a2698cab289471292250c9c6962b02de124c8ea84f9128605bc02f93b3217e44ac7f38107206e62fc3c982f9276a4cbc49f55a9a71a1174ad45a899fce124cd0c94d4b50f24f4d3f894b0f962124d43883134ed6a1e412878f0f22415cbca5a859fce0be41bc5a7fb4ee69fc947893d01aa03449998948b50751649994e8d8e823a32d40cded1bd224fc0aa932f3069698e3c49a62a1cf16d48735a7f81b603749998948b22b090412290e932295f26be48946b4fb13c424c8f58b4f73dd47d55a779276032c06780c3018e24f4d3b9333129169e6b4d90bd245169de424938d12961f2caad88f52e4569d6b24837cb4e744bcb248f86b4d731acd355a71903a27e440d5a6f8cca1ad2d36c83521454a86950909525314f469e8893ca48b49144a55a6bb15a32ead34d3331c266762d33d68124114a76a1a929cb14b6294b6b993b174d38ee71d960ea1230c7484850fbae2a43ea8d6c68d3449400e7308df91e6d53ae49d87270fa616aca75900323595d7e49e80532ebd698e41a9a6313f22072d32d0392ac1698e3c49560a78f1f3c9e35a619c9a390c8255015928207a480a50e78c52200487354dd927620c4393957d3212617475791078d265cf29a6c5632c65412617e9380a7bb25048ac868d127d54468a782c524f95cae3c88fc0ab932d644a0893b157653ccbc754978852525a84dc9450d1a426a9ffcf3b265e010cad750d7927e0acc86b93ff2b5d571eae38942b09b1e24ba757538f26416aa28c2ab053566aecd598b0aed335149709768b37725044a4816f0916563404b99bb28a138e6292939ea147428c40e59d3adba5cc2c7dc0c5103169664a4848908524a0a939c527128a1c9cb979766a46b48d449f507b89e641eabf9c5652fe556de065803f3495412e4a0916b12ea412aa31c9450d86518a73fc2052169445e7058e75222e39fabbed89d18ee318cb9d5661927a173c4248741239d518e4a2868d31795e8ea1d97a3289152ce10694b2a3d34d5ca8491cca75b1f443e9903922a6593273dc51d33c15aae3c787912d555c163468f732e0a2502ba1cf730d1a2504ba1902e9cff39fc73d524590ba491290ed7151e43059479d505d927e199445c8f0922a657face8c7b331e9525e23e831f292d4cd64a587c52669491647b9722abab014c7b3575992964524ca85651917e5942800c47d20025d62c54c2a131514c2e4a3847d0092461282dc41d06065a9a7adc947105a3d6aacdd7652c9267f2784c66511723c22beac93b0546491aa6ad4d51e7541364a29523209964cecf69159127d381670d960aa3ff47fc89558c3928a0a8ca07902eb2a3252cca890f4a8b72af40768abaa2f73d8c0b7917ab32720e42b688bf3325476649e84f7013e0b4487891d9349e3cea9c8c93f272247b291bc6cf0e4e4d52c10c4f92e69663e4a584290a465e928eac2d100be078a8f3c94723ce48e294ad295128d669681c894aa7f313dc8804fe1929654247f0513b92920c0c89d575983265172821c331208556ae49d95ab2d4568d691f92411282453c02f8f871ee6065449f54578ed648a2d2fd0951d9e250a779c42912913dc67b88b6b256e54d45a28b43133e2db2d1bc94909f6243a7d2c947252a3e927d3c93b1ede3e9a7d4c93b1ede3ea2966c6cb2599661e3e39986b3c7252c1e4974b3242678c4a15829840660a2c49d89312894926b029248b4371d04d0d538fa1464e3ac65d8cb25394c4618e9310b4030c74d005067a0ce24facc4c8393311687ed0f8940af571eccbd5566f8db659baa01ce9b28055416a82893a9f8b3f14d1b5a4b9bb6692a98ed9bb26395ec639397b0b37b3f14cde4ec59d8a2512763cec7127d455e4fe9156b387670c49f56dfadbe251acd4ceab33516536ca6893ab2b31b6ccac5957b2ae252ac7cc7b331f164963e59924a73b3a549ce59fdb3fa2502775ceeb1de55be624996f89fef3fdc4a25a2db45a2512c5ad8b51295669ecd3893aa28f451c49e59b7b36e25128acc31f22b1589e15c9626b287650c49d5939b272252ac9dc7413275497692e894a9f9f583c7e7536fac922312b90c433043a54aab91c94b23ca27ec8ed4e2d9c5a2512926c3a50446031c9f756bb8fa65aeacb2c94332ca4932834d14f20d15856b0a8944a6930ccc9a4527f840649faa38c33528e15f4e3dc97d2affb1ee4bfe571f9bb25c7a887cde71bc65122780cded1bd25122839c4f9078161f6ce39172a1c7438c18e8946a46b012499156b79282063ca6252498d2a3d843498f6b24914f5e3e993d6a1c725041f283f521c624f404f82d100be475ac25c94106d60da417b932f2449438e871833112820fcc1f683f50f26))) (q (ReplayFast.packedGroup 6 0x24fc7a29869007a4d2497e91b92da23bead49da931ec16256d669abd0e820834c4a58279e6e3fbcc135acd840a250a76ac41d013e0bf476a5acb9faa4ab2d64c2051285666649f97612eca62f47eb8ad3333260bad63c16f34f166a639385b9120a66a2d62c5110a362552d33c93f1eae699ad61c11f012a0472aa7c94102de553ad60c21924816afea3f8f3ab57b08344a255f58f6657d2d5dce651cde0f22d5ccb61311565de49e99771e716ade9a8820d17a160be106820517a260bad5ac79122256ace9c588a8ad2737ac6f69692b5631f0c1ce881aa9cf0864a735aafac162502d56d357218d6aaeb478f36b5531ecc3f35aa7928a1d0492059cf9292124cce757e7928e1e2449f894711765f9ad52c109021a5492d51c83734e16a865d98bc8b53f5134a9c5a9d910222144ab5a919bde37e687695bab4c369c440f87cd2c6d53e60b78ba4a0070c0c27996f72005394e45b8e529d9b2524bbf893b12820364763d7532b695f9e49d8947106a15b4bf38ec71d9938ee4a482851c760354068933312825a5c9e04e3b929238ec24989409c6f387471583c49c773c544a4977f1276698c20f8289050a0a041818e3b1c6e698c4a48f152efe0a241428281271a24ec4a494f929ee13cc720894aa9f32524181841f2dee53e420f894906065bdc49e9a610db61efc2659320b4c30f2470f9a61353237e49994e37928613e4b7b9003129625048ae977902de025cb8a963f06fa1e4cada54f99296400e2199333200637cc1b95a61a71a597a71dc9491e2a0c0c49e977f1276698c20f8289050a0a0406e80db2666252c71d93632a5624fcd30894901ba036c999894b271a698c40994f8b4c30f2470f9a613532488471b94129c77252478a9a63083e0a241428281128613e471d80971292250c27c830312825de40b79715352258fc1f5837cb53723d4a0c5a9986062504d1884931ce6513479d9a97928237b48948165127e4d8c87d557fa24e55fad4acdf3295d56561bd83752c925652d49ce951ed65efa884c73b0e395bbed34893caf475b64bd15299882652dab49c413212157260f29538ad974ab4b655855906261262dc8602b4c32504209849334c24054a9c51bb929664e4279925310621f0c40f5a6385120a141409a63271a25244a091bb3092250c8ae84f902de025cc2a83b92b926234992922111ea5a4aae4cf1512925dfc55d8fd533f24ad495b8b9f309254645d3828512824f0449e8ad12b925b5c7f1894334c64e348dd828105124574709902330aa132c3df9787212a2e447ee92991b0e357495c92c12586331c695828d128e318c1f88ceb18ee5bbab49c76933a561561408289129261244a18941050a3c548ae809702de13e4bbc9a9112925dfc8dd95f112755bbe4a4894122ba250c04b816f09f25de469e953118d63214b7792c72ea231fcc2a843b1a9a5a4c6458c8d21fe4422c2acd3d2e2a4c94b1f989730a96a464a089490606124ca3992211cee5c52811d62b1be6408ac24c94934c6612406e80db26665a5ab6ac79320b56a3e89787930606104c2498372b09346ec4a4977f2be224ead34c7272cde16acb5d51bb9e2a2524bbf893b34c64e34663828d05120a044a58429086610c46ae91bb2c1e24f4d3487413092581e9da96072359612649e893b2a7e318c55d8fd5256a4adc95c99f9173e4b0456895c9173645fc962894719d625246c48b59128224fc5a29435309263a47f1953118ee124c8c8901522524b2cbe29a8f18d632ccb6a5a8f927653cc55d94dd253969a64a082850502250ca2c9a68b51b20cc3df881e9c773c541408e3aaa5b1ccca9659658f82616294ecb59128224fc5a2929cabe31efcaf85a8b9ebe20c43c88f6b103d69ae3e196389f73104c1bf506591724192c21c8f50f7e556ca3751d58f7e4752843c8f5307147ae20d89549d973d247658fe723d538ee96e8e3aa3ab20c440f55958f260c7cc444fcfa9ee5bca83dd07b12955ad60679712b4c7698cb5a87bf103e20c449d977f12915ad6d31828d050a252cb5a883112765dfc4a456b5903e1f0cb719252aa570e741d09652a4ab39dcd015a63851a033c49d82852e2620c441287bf32722522d3bc7c12f7d3c5678a89489ca742f4b4d8e53128d3c5678a977f12753c5678a894334ee0a341448285050225044a49a631296403c27a951f24aa08bca9596b51f9d6a1e02b81e903c548764a1816f264a547ccec8e1d2439698ed31893d10923c544a18941129205bcd438289050a0a0427c8493225647ecd3c8f5d1c3a5c548978f4d2b29698e78a8943128225240b78289050a0a0406c9a63128e124c02f91d509f244acab38093020e392c7f3837535120be43c9831f265e558c49f54bf98ee592c64192c7297e41fcbcf8cd125ae4b6496f8ce31f7e56946a28d55226a421c7ed98431f7235446a08d2f21c2337cd358cccaae73964ab9887f2d364cc278acf150f666a2c06180d501a224eccb291312e123d0c79b8793083e25044a496a785fe5a9acb2cf153516030c49d88310f66207ad45c285051a69dcd439a8b12765dfc4a45a8b8f666a2ccb24f15b50e69dc1468285019e036478a893b32ca6a2ecaf96669e2b25241469a77050a1edcc9c5a79b4f22502cb2c93d21ca5982753c68d0e396a1ed4389431d4e24eccb2893d01b264f4898c8312fa6) (q (ReplayFast.packedGroup 6 0x5f82cacc76b0ed24cb275ad38d1d6a597a877c4f321dd3c164a280c31e094426361871f221149ee4a58f81203960de7b58831306d653e6a68d4f1112564cbd1893f1de350d44a05467aec207fca3389429ddb3bb4778910aa6034f54cb95aab92925634d55508187160df2701ce031c164202d27c93d012a693c8d457a1af4231dc980596b880265aad64dac9040a250a6f9c2d324013d662478f58b5936b247a082111be63cdc42e994f041a25144a08789128e49ec26784bd099a1e4ccac894909265a1c17f96d52e024dacaaa893d1e76107ca76926724d26a34b8c4df390ba653c1068945359225043c4894724f624ec26784bd099a1e4c01f805d1cce24f484e96bb2c8e4d5ccac894909260c0c8459701295e3f9cd46926724656b264a09761041a2514b0298bd127a25243c9905aa4f725244a096d524f5553e4a0805f0926553a93dc93d24f608344a29605359149ee49e927b0b9208144a1527baec249eab89c4931f296b264a2976123821d04d64594f841a1e244a3878f0f22205c26484cf099a1e4c4a2994f127e084410282132e2608144a18941099e13244a28789128e1e3c3c888152ec21e4c200996b127a1d04c5e869312926a3ccbb5713928624ecb8989411be6250c4a284c9099e12f4bb099c107ba5f4cc49967d127a3d74bc698269be7581471a893d2f1a1064c3496a7129144ce4a482ff2d39653e4a28789128e1e3c3c897610d1a426cb5e893b08020814ca789431c6a24f27cfc8a90f263e52d52c78f0f222514b0289411c6a5b5449e581b9bbe3774293981ab40b24ec0439a04a09f2514346904eaf7f1b84bdf4e35928a57e4c5e555f864e148c239504fa09e2512cedceb533b556864a4962b29294dce32f9372a72324fc74c8e95117e15949c85833ac9244bc7ca509fa9ee4702d4bc09d0462095283ac70b04be250a9f3d64909166222b17c94b0f6e58ba7bfc93f11723dfac59ce191f0d38de21488a8ad8731dc96392cb2ff654c2bb4d5a52ed1694e0618943058e0864d29809f09ee107417b96c31c6e62cc79d552f82aa39fac59c12100aa0472b93c9412e4e2d14396894516861aac352964733f23f2c7ea98b32a5e4f9c5688abb12966ad402f841d0bee41d42468e63352d41d602f90751156427cb2483f31f2a252283ad6d512916a5e1058209219e692e79b91b7007a692a7cac4131f295c9e7be8fd515765c9cd4b894b20ea3f5ab19d633128d554e7be8fd515765c9cd4b894b1fae41d63968941296752cc4a25285a81e4a12d5ac18f206141160e38b592089537e20c96a6a08b2dacd5c56c5823e5b12d4bda971efa3f2c5688fd515765c9c062953512822d647eb8b610e5a4114c458945034a06845b594df038e0fbc1f9927f1e6e0bf4b415a979efa3f2c5688fd5157617dc2f789432d766a5c7c087911fae6ad430c87bf10496a5ed4b953516b22d84c458b6d20ea3df47e58ad10f26399c4a050759fae1a9c34d88a89ccf416c4a45a9792865c9c7eb9a970a5253b2caed95d0662106402f8e6720e95c9eb938fd69cc70bf473157279efa3f2c5688fd515761cb44a280c3083a5c9c4a585f72a6a25045ac955300be2d84c458b6d0d4e1a6c8ae944930663df47e58ad11282017c7ea8abb0e5a25140619647352e2674ad0955f206238d4d52555f9282069caaf5833a13e1e4c3c49833128d427e40e909f11521864d5a8f80b54b082c8db515d9faa2aec7e59ac315a1398e1978372ae4f54d4b93988b16b22d82b93cf7d1faa2aec7e58ad12c8e2dac5b689411fae1cb4b9386a70d362514b7480c3041a40c40e29523038e070c20e82fd35661e4c1b957278e5a5c9cd4bcf7d1faa2aec7e58ad10e5a25140618f0512815f2ed249350a44f5464a128bb3237a2e92b7ed6fd2215538e49f88bb29c551b64a3946d244e5f2c49d4e618826658a71dd0f5138a40aa78ac79321c656d2a7bd4f71291490e34a95b2a4031264cf04e379286025c71b9200a6db24ec41c876926da490c9ea8f3ca9ef53dc2498940a9ef2504a7b828d050a3c5471d9acd2efe24ec1819a63083e0a241408e6107ea03641f8944d06fa24f470f9a972dfd398614682851c766b34bbf893b1cc238ec6f08ddb1bbe3c54bbf893b06060a241429a6305020a34731915d354a3e7c89980de9f3f0a341428f151c766b346f08ddb1bbe5dfc49d830334c6107c1448281074610c4a928e1f1f3e05bc6f996f8a2bb6b3420f96970606250c8ae977902de5be404b97151be639d472f9a309cc33b1c49e54f7a9ee13ccbca4e63851a0a1478a9acd2efe24ecd31841f05120a047318e611c3e6a641e44df39c3e6a5c9929538b59b37846ed894b08623fc271dd77f1276698c20f8285051a38ecd66894b09e6494cb3987931282252c1818493339e0dcc6f98ff0b59b5dfc49d9acd0f260fd4ada5acd9c763c541819a63083e2504249885d359a5bdc7e1816b352a3cdad66c285051a657c7e74e6baa72487a810c941129245cc8108e6b243967de21999f6b05f6174418973ca58f4b1c63b8c82b12b62545688fcb207e62c4c175895b12a2b4c7e5903f316260bac4ad895157a3f5481f98b1305d6256c4a8205174a3f5c5c88b99175e08345e8982d178a2eec112893f305e62c47ea8abb05666b34d5e874112825d8492098bd33321a4c2fb85f33526) (ReplayFast.packedGroup 6 0x4cbc84c5adfa4ea65d2bc7cb59128224f456994772f1d45b642e916d16b23dc44a09adf128a2f4c0d38f8b35be45b44a08945054653a423591b49f17250c5d2999b1f164d44a1299f91f962b4406182cb1e0a11bc8ae5adfb5be5c648b69adf344e25040d38525336a0b1410c82a329ee0a6acdac9431c7a66fc49e5adfa2da2504d498c63127e66ac0c99adf336a45b449f8897335611f4a878f693526410463159b5b36a5914b50516d96b23dc44a09a9318c645b455e8fd533f23bec99486cf2bca4ca4d498c630d1a2174d6d55e5927e66acc589ad717364b0c7f195e510ba6134349869529ee5bc4b50950931a14ca65ac8f7122da2af47ea99f9173e3bec4a09a9318c625145e98f8b26a26b5cd6898b1265225148b68abd1faa67e45ac8f71173e2f4c77d8f8b26a20a8cd6881ff35ae62c4d498c6301865d0cc265329ad962d0c0c7970f0f1222ec47b984d0cca21743449329275a206ab65cabd1faa5b2a8b6cb591ee22504d498c6322da1b243679ad3128a2f4c7c593511cce3f5ccfc87351f962b4482281a9031e1b9c813516da2da6a4cc268c62a08b1b3c3649529128566d65ac8f711fae2e7c77d8943174a6b44d6c99b5258545b68b6893f12826a4c631819535be1a4c34a904534ca66acbe8885d1fc166ae5ac8f711fae3bec5e88f8b26a2399ccd59ad6b4cb1e24d325045a2da24fc4a0819535be1a543498b591ee23f5c77d9a9318c62b448228fcb31626b5c5cd92c326a23f8c5e895e526c223dc42e9546b5bf2d647b88fd7173e3bec5e98f8b26a26b5cd6898b11f9654a4568516d96b23dc44a09a9318c645b434886891ee61a344a28bd3208a6b7cd498c6322da1a443448f730d1a666482289451282030c1659a9531862504348868935b9630e4a198c31e8a454c2d596bab5bf033c5688fcb33f23bec5cf8f8b26a26b44162926eb5bb4114871905b129141163c488352072206accccbd3128a2d647b8893d15a666647e58f8b33f24d445cf952935a145b6d498c630f126a4cba78c62ae4f0c747ca57cba5825f2ad67cf8b1cce4d42889d3511f155f2ebe58f8ab5b722ec3c488a89ccf2e7ca8c5553968a54d495b893f12823f5cc6c9ad715a23f2cc355a95807e06941949702a8c73f2c95a5ad99f963f54569993b15796b5e5cf8b9b22fd6a4ed498bd11fa66b5c95c8efb35a64b045ce8b9135b225143a0991f157a3f54a31903eb5b32b4c7e599f8b5af2d647b856d192862e9c84a9aa0b5276a4cb689ad735b26a4cb689535256e4ae4d4a95533526399c49f8e3d352653dcb689535256e2b4c7e58f7d1df64b14a128ba530da2502aa9cb91173a4b049629a491efa3f2c7ea8ad3157a554cd6d92b717222e74d2482a3041a444c5d98ba5058e6b3cb938fd6a2274adc5c88b9d349208347e58ad30e820a8c5e495032cb63f9c7eb89411d4e017c16586d70db258dc889831d083245b48228376b5b7252c9b18fd6b5b325044a181ff27822522d6bc93d15a23f2c7be9535256e2e7c77d92c52a3269245c8917f173638f4c585ad192862e948c79aa0ae4f3f2c56987411d4e1b5c36c963722256b3e293916d262206844a051139faa2af47e5911315a5399eb689535256e25045ac943516c2622c77d92c5284a2e9470c8948a4ff1a54c175a93ada254d495b8bd31fa63becccd8f7d1f962b44d49927f12823f2c7338ad0b5ab0bf4a57527f9f962b447ea8abd0f260c7418d89412a4649fc3e1883110355b46b68831b35aa2d14d678b452e4e2d0cd6892b51f962b4470c8948b5a32504a1a988b16b22d82b93c94333f20c743c98fcb1faa2b4c5688abd0e825c9c75386d722256b3ed679ad1173e3bec962942534922e945c88e3d2b1e2502d67dacf16b23dc2d6acbd31fa66b5477d9ad717a63f4cd4a999b28222d0c15480c3356a2502d6bcad11f9667e2b68d6d112816b565ac8f70b5a72e9c4a192b9212a4afad68cb591ee1444e7af95b30c32444ad67cb9f1df654649624efba5722e7c96056d1ada24ad495b8efb12862e94ccd92c533f250965cf8bb328493bee77d8b452da24ad495b92b933f22e7c96092c5349254645c88e3d2b1d3beeb6892b5256e4ae45e98fd3258267e45cf50a7ac5625228aecfcb15a2250402f841d22ba429ab68cfcb15a2252482d8940b5272f4c7e999998186666c163926eb57b1d04c8f5a95b52a6af41908dd717a256dc4a05abd9fa64ad495b92b9258267e45cf5a9586426a547e58ad1288a2502d4acfcb15a60c846eb893f168654d4d4a92b725720c846eb92c133362e7484a894117224afcadb9463174d6a567e98bd12b6e2502d4ccf7117224ae45ce92c0b3372e944a192b9257e4b048c78b9117395626cf69588a73713e44a4530dad024842701ce031e754386b1f9a1124453eee26695c7266559aeb2382a9247d4d1e9999346a5cb331c98a8fbf2b4a3514972966b1f764c1c8708d4d1a9e50e498694b12735411e4a282a1208d539627394e4a5374a6cccd5779906a69c2bf8c7252fe15d768af975d248d609e49e8419318159f63c990252a6750744a3599bb33654cac60c93d00be6302c49ce4f216961b649e805f30d955667b493570dd25562ca1c93b0092650cd46922ea81725040fb940aae331a347fb4e199282124c0b7954f05a2017c70c540b92820b44a0557e1920a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f567ea979d16b26b2a93ac233047248bac59d8b312816a0e70799d8b05343a447b90f4b3ff5d54a249844adaf63dcb8b982d32eb42549765ab5aa6a518c95a8b4315a22aec1599ab4b5af24f456894f3254d62c6c4594411f956336c66893ab0d721144148824a2db6114a208fdca1030bdc840570f831e5c3a94cc31d2531554e8db905ab59f677482d5097a65e0f341e99680afe75fcc4a358e389e60c0cc71551389e6544a8c3d18733bd47c68f8893e9df74d44b61503f9fb254627cdc05f1f354cd63b4882d24714bb65d29844af97250c5d390951c232ebccd958f58f7e63d270ace151c213f2e7e5979d16b2652a778cfdf309e3bc45a157398ed22414b9c979aa5774aecbe55113a5723f649609ad12225555eaab8946a8db5154a364f6da8c63db2bcfcc9b2f3d648e64d9922aea3326cba852c79932648ab25d64b258d4a86b258c84aa6354c49634fe3978e3f8ac16cbc730593dc67b88b9c9bf73dc45cf52b7a56e2e727ecd2b7173d4ae695b92b8aec75d8c7ec4fddaec63f727efd76317353f567ea8fdea56b3f5495a4fcb9f963f7a6facdf51bf60dca7cfd2811f3d40868108942a43b48744a053ff831e4ffa7e2cfc5254147a674a91e8b3770274cdd5207932a3e540b59412a68f377c9a358cb9f8a632a773cf1b1dce4dbc90392ed119143be8778948b037088cc0d5467841a519acb5c31d32d56ad6d5a8944a9cf539c4a24e419c82252ad46c401351969ae1ce9a6aa0cb2174832559f9206567a74ece9d266956de19095b6a8073a7ca0159138e4a644a9c1d38312955fc6bf88944a45748ac49d570dae1a252abdfc7c72f7d67e68a78f5d021e472a71dce3b12954dee100937aa73b3a649ce4eeb9dd6250a7bec665260945768ae8abd1faa4ad495b89411efa50d4cfc8b45207e3bec84b9acf29ee45744a09acf1efa67e4aa98abd1faa4ad495b903f1df6063c8b6894b3526318cc358219058a4c9c3c4852531626b5ccba96d735022e9ccff989d1ebe6174c4f87c3083e2524b2484f7236a4054c149a82b0d745747be99f9157a3f5495a92b7207e2e7c77d8b4535a265d4c359274a12f5d0484b9ad7173665d4c748b5929c5554e55e8fd5256a4adc81f8b9f1df645b44a5936135a24b0cd5b9552b3f32504d678f7d22da252cd498c6333f208643c494f7264e1494a0e938d236967e6cfc8e3d128567e68ae8abd1faa4ad495b99f926ba5e3cd6b535da2da252c4a09acf1efa24f48ae8abd1faa4ad495b99f91df60b2c061818f05526a4c63192c332ea6adc14d852511761a343c48949283a521c9c6978f12920b2c0c792752d4a13d40b7935c9efb6b3c4a0915d157a3f5495a92b722da252cd498c6316863df477d92ad127a2b4ca3b80c32ec66b5ccba927531d266fcb52893f0d1a22ec55e8fd516863df4a3b976317361e24cbf8949283a592427a816f271a575ca248b59252d5b2e42495cf10494ab68ae8abd1faa4ad495b8b431efa2e7c77d893f359e25048b6894b3526318c5ac92ad2d9638f449f56cb92862e9ca8c99752dae5b2c84b80c316d65a94a2491bd051662928ded9bf0d1a22ec8de81c3038e1e244548949271a13d4aeb58a5aa9e2522d67d15d157a3f54cfc8bd122ba2af47ea92b5256e6b3c36199ab0e4a1a3491f54e3927a2b4ca3b9296a2bb6a4c631915d127e199434694e2a2bb45748b6894b314a14940ce9747284a38f48b6894b22ba6294a7b8525128608649938940ae8f24f456997471f964ad495b894133f2666cc6c8b9f244e3c12a12d16d12964574c52942529ee4f745688fcb0a4a6b7c10c932712814f760ce85252e8e4bf44a1993b27ba10dccbc8940a84b2d14a9a92b7314a45740ce916d1296149449e8ad32e8e3f2c4a18ba5333640fca1292c331624dc2c52d15d22da6a4c6318941314a3a9cd4a87891296149c5ac8f7134a6252c293821926c224fc816941d1ed24e344a4971f328d694e4a18ba53336694c4a18b591ee2666c5d2894b0a4e1a34a0e9ad9271a2524cfc942525866adcc9c5a53927e3f5cc6c94251e093a9ed49916d22ba62944a082cb0186252c631953f106a1e2420f9a7110361f0c7539a9322da457463188350f12206c3e19a71314a1c9c4a59a5332121a4c34a8f6a9d4f2b4c7e58ea7043213dc04f93c92a893a9e5ac8f7133f22e7c77d87890e4e252c4a19ad10d864b0ccba9ab724ea62c4a0e88bb1d4e4e344a4874309e640ac87486653216664c2dc9a230dd53c16d5b92c2b14b6a4c4a08c63127a2b447e598a515a23f2c95a92b7127a6a4c8b6915d1282252c631878933f23bec5cf8f0512960e7429382191fea5c64aa94f0592866b4471e8f04b14b20d43c4881b35be6294a0e938d2369629695a92b7207e3becc589ad732ea629434986951ed56b7e95a92b712862e94ccd8e3d33f262c4a129ade9e0b4b0cd5b9552ae334e34a0e5553a56a4adccfc8efb0a4e24fcc58955326c26b7a8aecbd122da252cd498c6322ba5c645698fcb256a4adcd6786c3213666aab8ccbd131de6b3c5ac8f70b59f3becd67515da2ba3f5c39399f91f962b44b8c8f05213666bc365870f0c2e186cd368817271e3bfc9ca941cb35f1a348e15719b3f23f2c568909b0d9a1c9cb8c86cb0c3666bab8cc68d238545765698fcb33f14e5629193949e0b3a5474e99d69f17) (ReplayFast.packedGroup 6 0xc14c83942105a260a449e5199a71a2174c9c58298afe5ffa9b4d48926d1420e42e9082aa1716bc3dc950aaaef55dcceb4fb7a37e3edcc9c938d09e60e74c1498ff0cbe22dc83d9a8f11523ac47f99375282a1fbc8564fb78d8664928dfc4f3073a60a4d4788b7237e1b3c42e908731a23c7c7db91bf10ba421c36784f3073a60a4c6888b731fe1efcd478909233246fc42e87692ca224fc279839d305222dc3df9a8f28f210a4aaf882d26014666ba788af1d623c0c8cc9401105a5ef27dbcfb7115e3c5c7939a3712264bcc9b74fb7a25e410a781cf171e064dbc7db92ef1191557e0c9955ea37f22dcc9c938d351e0e7483d88af2c9265448979727237e22dc41693cd2c663ab4d3d8fa8b58344bcb2498b2a6cf641c9b355ff927e1a3445c86651e1257fa7d2cfa5259a24fac61d8c335821b0cc8f98551f396b064a498c30e4e250c27a816f358261248ce893cb1a71c9c9aa894931861c9c897924132fa06a4d635227927e2d0ca1d92269c6338c4b8f58558f1261526f7cf6b1da16b8e16282a929ee086414d58499f0e6122d32cf8734c95afeb5f984e9d9b5e8465d58b196c262c2966c18f032a38b2d48cf63316550ae49e82d1285557965d395e512856b4e7ef9441309d6b06bb09ac0a0d324f4361872724f241a2c2ad97d1d623e1cad94fa58d1a38b27ced8c31f0e612449e94f71f3a5b847d29854b0936a2c41886090c1e61249358ead2e793e76a7b98c31f0e6a2c41885b9225e5e149b289430d9a0b147ce973d0c126b4abe5d84f2f953e1e365869332f9630e9f399990d86250c8a7912f091a5624c618f86a7cf66643618943129205bc38786cd0d96453c393912f2c6e4f9cc599a91127d3fd6a258fe6b04f24f48d998271e6d49cec3999229e43382c7904f1b916e43b44544f2d91563cb478d57798f125de293dd32f2366576ac92c8f7324949c620f84192be53c6e78d936eac7b65a4a5e599b98d6666aaf2d84f2bc95da6c2798f69c232e6470856e7832a063c91f54bb98ee31b4a5d8f0518fe648c66892d72dce5da27c8c16f092662ca7bfd0f91ef155f649e809f23565d7c8ec5207866254cac0bc93d082a605c903935d1ddd64764a4905b339e504a7d2cead1f49666e950999a9c4b2f4499455a7a5be569acccd999127e3894759878f0d1a64743a287410c1a55f43328f7f1f2222e48768f392bd23b9cb1e557db33267b449f591d927a5b544a452f9a5f26472712d999127e453c39385b910621a34bef8e250c0e1d0430a860d35a6250cabe8f5f104a3e4493887bd0f7e3dac93d9273268a3fd49c692cc9c4b1c9cccc893f2fbe20c42dc914f225e24f47128ecd333224fcb399ae3127e1a343938def276a43b49c398d331bd3b364a58ecd1ece475cc2a903b1d5a49ead71d673127a20c4d7185b90e4e5f7c29289050cca22e49c399bf0dd65bf47699012b33366643c49999106240a430387410c2a18348d889432c9e3e44d2e894aa05320c4d7185b9333240a47d792f110a21da445b99611da242ac7978f130fda4bea903d20734f1658648287c11ed643b4cb050298e4e3ac42b19029336d55f63e18824b333453c89799992afa1d044a19ac7129155f6abe9ae112916976418881d104a4d843de9a5caafb24f4b6a8948b0ab20c439398552af96b8e75c8eb730916b86418893d1c4a24f44a38303317d3e9675b8fa4a4a3252c279842924a16b763a09906a04f06548135a7bb4f615f2c61c16f12916666bb29027831e66da7d2d8091f494116181841d317d40a641a914f225e40a43018607127a049c0618f66a0d33d7449e906927ee647ab96cbd329ee2f4276bced72e59399e4a484f32666487a881d921217e440abc0c9431bc65e02d69c72d0ac2180ac68c7bf11dd380e7c28e02af3f250c5d39095317161560939854a97b6524a5e979ea9734254af155a7ab4e52e2af2cbaf26534254b8b5769a5b23efcbb4564597225b5aa87c4ed09ca2552cdad8ad326967c649d811f33e15e368c68cc719993ff67fe8942b0b7616cbc693329dff37ac6f48de32c8e1c943969257127538167138e04a71f1a4c4545a6d8f26107c1f28818b35f0dd4b8cc4931281664e3c9883307be206a907c1e900ae483ac85ceef128140aed688b91349141f6a7b907cb0931c9cc245545878226ec1e356e1927a0b2cb7054518a265142946cdd926824a327e8cc6d1fa140f68a7874120794f263e187bf24a5486e4a492211386486ad6cc93d10921d04b45502db3da4d2449f5a53840649dad04ce4f34114d669ac894ab52b2514817899d23a568ce249805f083268ca753cdeb1bda0c7420c9a88a6e320e4bde5adf9a9a221c6a7555f88fa557ad1fc4f3347d5aa6b549191128d4f76198905a9e0b5094ba858dd8e466372913d94b3089666ebcf942598ee31faba3c37913720dd2c52c2b3054624fca0e8944a37b56dc79b5179928e535c8bc5a1d86621234d0e5297883e104c41152ad8706103c1be578fa96e3ceab4cc7bf0f8641ea700c8330802206acf3c93b0546679aa62c941034e53147009698a6bb37846ef941329bd575649e81212ba9538e7b590c4b1d33e348ed9761278153c64a1809f27822684a7855338f260c74a9952958ae24a52bcec949073a252c1d0885d11ea5e74bb09320af3b0e841ce8f8d2781635ebb0914f31ad)) (q (ReplayFast.packedGroup 6 0x604ad47c6950d2669eca849a8f24f2250ad47c6950d262174a8486cf11ee6344c50978712125904d478ff7128d6a3e4a49839351e52ac78194149fef2524897972789265c9ac50d78731421b3c9b2914f1c7a250c3468ff7129205bc8329a7b051669cac50c7bf127e5e1c89786cf34f649e44a1874131425e1c897956934f56286c5086cf127649e44a18741266e252418184932d4261744a380491f123d7c98c9a8d0f2663acaa1908b09865c047f35279a36a130c9c1556992920c0c24996a11d5a251c4a18f89236a3d7c9c684c32d554bde7c39038af0f1efcbc38949127a5b54ab15787a25e1b3cbc399990e4e252449f92f72ad23edc49e86cf0e4e49e420a942b1286602483b83ef20d20b2c29085170a4e4f5c7c2908d212e3e0499782fb33c555a6763893caf0f24f449f9787032a2524c269045128d5e1e4a4893b127a4bdc42e978709924f04ab4841d32f555a642e9569121224f436780c3018a5c44b6a98fb10363c44d27869525f165ee97b885d2f0e131c49f84c312921b3c47b9427127644bccbd9a39127a552c42e9787127a4d1449e92f710ba5e1c4a4869509924f04b6a885d2ad2242440c881b104e4be2aa5c85d127e1b3cb6a984d1152251c24290bd2b5e552ad27c85d2ad2465c45452f7927e252449e912f0d9e69ecccc872725ee105493c942b12866024a9588f710ba5e1ca139a4f30b64cbc84682cb20ed616e4a488f7284e10546f38ded05f668ec857979b30b6251ac04c18f032a470297bd8c3270541d65de907517753aae6f68deb1ef15aa67508ea32d513aa67548eab2d513ebe6f18de51ef13ab63499641285258144a38f891031410645f9040aa174014a85553792961b3c94991b4a48b252c3679244b4f73eb44a586cf10ba390299ad335128d5b26b6494489f5b3eb449f99ed34f60814a9b8fad127e38f44a155379f5a24fc45c868d0e4a199476095371d5a3ebc97b88cf301269ecbb08f2ca14f429c8004ebd9d7a3adc8f753459292638cc8e4fe58e063f9289bcfbf1b1244daaa9c94931c6673caa9554ba25e552c8f0914f21193eb6d3d8fad34f64d1449d8049129269ecbb0912f09263aec430885f1f521d04c2e9a1b266e43b4b1b8f611e7e62f4c6b909f293e088c1109149202a4094a579ad52bbe1ecca6c95431ef53ea6822893c9d772524249912f2e4e69ec75d912f2ec224ec3a0933730ba2524249804909e6673c18194af1f121eccc948f5f10661e4cb1b9605354a385432f94912d3d4d1610289429f5b251c45b882d0f123d6c9e68ead1f5a4d147d4857d1eea3eaa7d6c9470f1222dc7ad8ead105a4f347d6858922a23ea4392868d2fd13e96b438f3aa92352449994ebb9292411449e52fd83224bf2b09c729116a584ac04c93f0e4a199445c868d1d826022d3dcabd256a69ec75d8b6d1f4a2d645b0988b1fb23adc8cc894734de2d147c5984f22fe24fc49d915d1d423a8cb548c77259615fc75c8ae718c644bc4a497cb34f63aec75b9199128e3e94d37893f225e252482299cf35b252babe5c943174e5f2c9938e191f222ebcb9d8bd115a23894cce92ff287e62dc9638cbd19a64b5c4a19327229e38b43498949237e35742498d3d06065c9c7c48ceb1a563d7c96c878f2ffe32cc9724fa5a332251c49e9045129169ee8cc9a7b1f4a46647598946b4c749d480499509d672524822893c9f4b3e944a48d3d198e50d4659893b2332251c8ae8c63157a4ad489791bf339e124c1818d5d2e4e33ac7c48f5f0f263acc3c7936b2e5e4f7cc0994af1286698c5e895771a562d647eb8b45359640fca5f54af89265c9c1818f891ebe6174b0286c312761d0499b9a1b09265c9c18198bd213e52bc181849309e624ec0248793211652449b5949f07023fbcd5f54af9ebe107ca5789b72b293e2620f8f89295d3e964a488490f665ff48cc8947127644bc2498fa51292124c42487b32ffa24ec8cc8947009244bc3618741343638f42e7933724e259848bd86c312761d0499b9a1b092621243d997fd0092642449d804908024d2418e94d312764ccc9d89a04a9a7534c80483e307e25dc4c1359099ebe64a4b1b9605106664f4c84909f293e4374aa193ab31923cea8bdd17b2e4e13cc1818f5f325248843c9960510665dd4adf909f328d3e964a1932709ea05bcc59914f1f4a38b4a4f8eb10d2658147b095f32c1a55749a4831d27620c14219933306f240247fa5947aa863f9a938c6c312761d0499b9a1b09262124024912f31b262f4a4f8eb10d265814af9927129b263ec18e9827aa866a22c04d80923d94c2e4a3930b326569ee49f868d34f654da7c5cabd16b26b2ad37c8b934dd3e9e7809916b4f73ab4d3d8fa6a97f4d44af294bea64f53dc993530b832611b4231930b1f154de6bbf9326a37f10a48ac58099d5a60247d353c9826259828ccd19912916b4ed698baeb55320b4d545699b3da24fcc999a5b116e3d6ad31da63264d46668cc9699116e13cc9e49375237d4f263c48eb1299e22a49c693c8a37f1e244168f1b0d265cf2b4cd1992d3262727dbceb10e393cb649f88bf0f121a348f88f2d26c969be392868d34dd46668cc8769120a3edc4a191bf127663fcc1c95eb1ed2197c49f9379086210cc9a495df304d4de64a1816f22c25fd49bc894302de13d49a49947128650bcb4e95792912) (q (ReplayFast.packedGroup 6 0x252c1ce84f308265d044a1893f0e821b0c783933726720c0c24998bd31aa1a4cbcc81e903ca3834a9c99af03964882c1bc90530ba13cc3a086c331de3e1ccbe993b106266a4b1b86951ec20e74a399805279e43b43b098372aad3c1e4a19741277f1d04361893b32fa1a547c38727120a20c42dc99a91ed64efcbec8f071e7952d6a5a893f2e82250c3a086c3129252844a599cf29ba4cdc99c84f30606124cc2e993b2d7e53dc28e8513050656bca50894b2d7e144c28e94f712865d04a5a993b120a584cc2e893f0e821b0c4a494dd266e4ce4279830309261e2441688b70ed262747af9ab130c21ef4cb0884b108a51eca3f8f61212e4424b269213271a39649418883276d56be4a38049295e017402b8fef28fe56bc3c996372c0a4ab489496eb1e763d8c93f921aab5f24fc02494f712920c0c2498f5f083e5454a3d90972b5e66348949a88a4ff1144891598da04a0ceccc656bfae82250cc2e94b5127e1d0436189492942252cce794dd266e4ce42798303092662f4c6a9aa50d263d7cbcc8f6b083e07a40f28ead00ba072c7f79539243552d649f974112861d0436189492942252ca6e9337267213cc209839d28e61444293851b296a68fc84b98d50d265e6649f985d120a6a9479c90ed0ec25e640248f6f217a3d6aa6ed4a1129624eca6e852731dd6ade49f9435168a6adccd998d92d7e2ebac9dc74132763e1c93f5315a62a50946685923998e4b546688cb333355096a129922b1ab1a54c6a5741927e24f402f841d2e8253dc16593f71f0a026ccfdd4a11296252427983030926673c0c7841d33f62524b6a94a112960c0c24999cf031e107402f957f060610748cf9885204a0d1c1bf557f905a1da445b894924720dd41c6957eb3f7251c8cf9885204a399c7f79abb33f6680aba0c9430d8624f4ba094a1129625249a2905b0f26514acaac38722715d0663b8b452a6a2b4c7e58fd935a22f449a8893f286a5d04c27995532d224f449d9477157a444cb61841d00be250c5d294a11b12252c6ae8cc7129234f49a292fd09260c0c82d8ceb128e0dd43c9882d1a5622dc9e79335072a604ca5d8b59332d549e45b9334b12b5c04d0152fd9292638c27983030926673c20e805f204a4bf41bf93331fde6076b80981cabcb24fca1a8b452bc9569e6638cd125aa34f44a48d2b25b25dacc398d2b1f5e5aa4c0995a6abcb5794c4a994b27822b4291ec6cb0d2666daa29d9b70d2666dcb8486951ed5469e6a68d4f2c42649c44387030b6e17148d394532479606e27984150596606c04a9ac300b2549aad3d3df2b4d5286a509237127e1a343928949236a124c181816f09f24e3491088f7309a558c33288b92bfe251c3c9887d1e924dacb6e520f9fce483c79d569385ee5a4aa50d2370d9e23eca508949236a124c181816f24425e7439396e726aa6b1c992912900ba3be4209954134753be69c68ef91f76689abced23712921b3c47d94a1060646d49c6893b2f3a104caa09349077e02749999480af3b48dc4a4979d236a4e340b7830309261b3cd1387bf339e10c426184cd313a4c9c4a3933b1d8e577420f8f5f26321e3c8889237129246d49c69a27339e10c418187bf2f3a62744a38ec72bba107c249936b099a132c0b786cf29424884c50914f267a4e5c8cb96432b0d4446c59805d1f76465c71a55dd8606124c1b99733250d3b1e8129a6d2e655e7649e958f2f3a3b1c49d5541873a0e84990579d89f20c0cbce9540addf1d04cbb57539ec238b291bd2371286252471e893d2ea6558a91bd23712865bbca13c85d12921b3c47d87bf284e16e441887e31e0e577420983030e4e6664a4083bf28e63d7440591112f3666a43b089471e7a3b14c0297d8addf252491b89431df323ec2dc88310f7e3b1c77c96eea46f48dc49d97871286605c4a4893f031e2174181952b08261b3c47b96f3077e63a47ae87413142217447b86cf0f7e5204c0291c9101e251c40a93cb116e5064bb958e985964eccd215817929224fc49e805f0596605abc3d2370826252418189430d9e23ecbc3950d31b66664b7983bf1eba63a436788fb2a1a636cc688909120e1d04c5098bd213a58149248f610e3e1ca48e48ef7108a545c9209052b1d325249a298e90f8a3d8495e5787a46e250c49e93452d2d48de4a192372f0e24f442e86cf129223dcb798741127624fc154818f29ee0c0c24987bf2d425904b4b98d1128e673c02494af00ba015c7f79a4d2c0a58dc9488f630de24884cef9775083e68ead26cfef127624fc4a380490552063c7af96db2a2a48bc7079a4d204a6214824834334795e1e4a490452d42251a91bc9430d9e48dc4a490452daa251cba786930d2a40e4b588946a46f24f4c5e909d0e3e465e349869520721b3c47b946f1212241c42e96412c0a5cf47b0882720161d848cb924190fe3c5c45758db90ce636ab76c8f72a8d66661ce83a11f1954363e39640af335e64c635269a4ce49a4a8659f58e3e67d2c50c6cf225e6284ccc87272dda252492081a9246e5e1cc5087270d9e66647db96ed0d26250cd32951b128d48de91b9ac6aa3723ec2dc95092c82546ad32d8a112925e1c89797270e4e1b3cccc8fb7129244bcd3292f7128e634c249830312863e24d34878f10314fe69fc9501212d62864a498a1225e2174d478f9f116e5c9c4a352799f5e) (ReplayFast.packedGroup 6 0x5ba485359ddb3ba251c91a9785127e250ccc38eb534b65332735cf3b05f639aaceed987128e250ccee950d31aa636c3b488b71fc2251c45b8769330e23ec367894933ba250ca8698db2de66664c6a98ef0e8224fcbc2848b2abe1efc77994052e625e448c990331e720c147a2924f243e3d8c0b58fe5277249a4abc4fe1af223f82ceed78512924f7449e527d8d9e1d0493e99dd31aa1a4cb765235b30e1b3cbc295912f29661ecc399ed2f0938e636187411c71661ebc28949129610a48da9785127e064ccc3955f128648d499b957b1ed266b291ac94b2f0a24fc0c98949330e557c21484f3127a603491a59ad8d8662f4c2e890533ba225ca528f60a46b24fc23e894b332248d47f799acb30f5e144a58949085246d4cc356999a9a353ca1c8459322d677645198bcb30f250cbc28949330e677449e87411296251c49f88b70852696c36184f3105a5a644828769279a6174a4a9a591ec64ebc7f2997329123b0c9b488752fc23b7c3748eaf23c167764a5841d00be0c0c2458373339e6772cc3d98712962524bc2842923694dd64a393750ed2241441688b721da658498059879296250cbc28523330e251c41691069f2f0c0c21484f31f2e0efc8978f5d32224722cc3c93d2aa65e1299bc6c30e824cda883d85d0d8662f4c6a9106a9e3513c1ba58b9974a62e2b9ac4f920860c0c209805d2e696886d1094f0b2a724ec2dc88f70e4e5e6cca988392fc2661ca8497d926364dcc32f8f0f1f9253c2aafd55f2fe25d02aafd7851292252c214893b2abe2524c40893b2e821c9cbef555f927a63bc8da8942b1035d8436193c0ae835e1449f893b2e821b3cc4089472abe66dc47b8727247a541c34a9546aabf5e144a4848b08525644aaf9a5b2b695d0649d97411295620649d974131021b3cbc28949336e20d4b64893d31de250ca9b87d30fa23d82c40c93b12965d06bc28949085246d44a198ef2aa624f2b64d05b0f7e460a7cdcf9b127952863e1979aaf0b5e14a50894b2d925b644a48303092653dcba0868d1c7a24f4b70805f083a0b2cd6196d5024222e4add9ab3271a05949418f3b1cea0dd2bc2d4a112965b24b6c893b2e825284b6488b91296252427983030926673ca7b868d0e4a38f4bc2893d2dc2453c02f841d2daa62047c29673356667ec1e481652fce4eec812837eadb3673c4a48943236a0b1410c843128b2571c79b56c9ae8252844a589492d92250c8da816f271a22e434696d8ad935d0436187252fbd5b66b269ab30f1e675aa1dd43b2db25b22cd5c8451052207298accc72629686e1818d3aae835d04a50894b343666ac1628219129246d4ae39459266566aed0d8b452a6a52846c4894b1aba2f445ac99ab1fae40fc9a8986d073a1f0c6758cb32d866274bbe907f128e4644ca489491a7a5794a1f976ab0db2f445a2953534363f5c81f935133562d64a50894b2e8213dc49f8d891aba61b44a491b5339e124c181816f2bca4e34218921b2c9624148098789116e52acc1c8ed51152566cd1f96dca027318c63592a11e0a404c6758c77287e31fca128cb32b4d404e20993492e6961b6c3697412942252c809841321c625248da99cf08625772809c93b0e4e404c418923d3516182c3028e2d24d61a54b9e5a1bb0da5d0449f94a11296686cd5e93bf35c64d84c9d84bf07460e943e1989d128e4dec8de593bb0da5d0449f9abd2942252c9df936132761d043619337058a53dcd0d985d09ee25248da99cf09260c0c0b78431350e486c9a28947009246f49de947f013a3cec73b9586b57b61b4c2e86c32e8252844a598bd31aa1a4cb028f611ed63d1476a9abd073a0e94a1489471292673c81295dcb57b61b4c2e86c3317a581476a8693354e591cd5e893b31aa686ca50894b2e8213dc49f894909260c0c0b799fd24365724bcc4ed5883e104c7af586dae82563c49d872730da53dca50894b127a3b5404f82d1083a017c49f90132c365d7c87897412b1e24ec393986d202653dc49e82d1083a017c49f94a112961b0cc8f90270dde55f493595852ce543c687883a52ce63bbc3c98789128e46acc2350f1927a027c16884f721e2476499781632a925becbb08eef2a995d0649f974112861d043618f07266e52d499c8d2b2942252c4a484f30606124cce78d3d231e2e945a295351b123574663985d306e2af47ea8fd935a238346758c77267653dc65996132322457402494af2596017402b907f1fde51fcc4b934518c64ef4be292d125b24f8cad28fbf19c63344ca4973b16b26adab09d6131286617427987410d86251c3c4882d116e1da4c4e8f5f356248e43de884b2a2a688c7b08f5d20f23d8cd59533bae8238346758b452a6a52844a5894312923c1cc1b8abd1faa3f64b09985d296a34ac1818493339e34f4361918f174a24fca1a8d891aba2f44c5e933b31aa6a94889869316b23dac7af973f35963ab420f884b128e318cc27805d25923fbcd1f91a6a77b25240b2977524354d16a50894b129213cc18184930f1222dc3b4989d1ebe1ef4cb0841f1ec25934d59938d02ca54e49414e0da96a52844a589432e82252478398371f5a2414b09985d127e1d04361933709e60c0c209839d077e3d7470694f7300a251c3c4882d116e1da4c4f986124723c649a291c92396212c4099a23277a492c83c93a91ec64e2a706c9492942)))) (q (q (ReplayFast.packedGroup 6 0x31420c99553466572c288851b127a017c4a4849306065dbcc07837f1e760e0c1c281653016114c91055cbaf0a4914ae587b33456031418e84011292124c72893492c524c441d38f43031a459ccbc96372d060c14b069752b29b67dcca69a629daf41fc9695133929210c48995767adba486a728d395127e5e149229a2b12923944bb386cb0d9a1b0cb1b8943276a05bc9c54e5192925e149228e5102de4e2c9ca97850f66241449f868d11721c943329a2b2c9a56ec408878f2e5e3b5caff4e519292124c9ca893f0d1a19943929785248a68ac4a186c31ca238f4ae5893d2a66106402f98ed340e04049c8894732d668cc1d483a72236548c7db5391927e1a349c887891e355d9e34687252ecd54ce49f831d2a66251c9c890eca72b68ac9ca97850a4649129cad785272a6a74aef893ca72b5e149ca99ed127e68ac816833132b2251c996840108fa012472d924523ea10e4866934120124ee4a2583f906ce4c2a9cada9d127a5e14aef9933128d6a76bc29245353a68ac9ca995905a20314bc2987d32ba106402f95812bbe123470195db270961f61989a2ab53b68acd4e8946a72b4e549229784a72b24fc9ca88bf0ed21994482987d271a21dac3ec93f0cca1c949ca88bf0ed22414cac9a2b2f0a2524245987d0d1a3b048f68f6f20221eec1d483a72fea4c74a448e592519404649f88bf0e4a199476093912f0a081433289051292122cc3e88bf0ed24044820931b275e542a9cad3952f0a252c3db86cf26414e564a3939534556566d15978532b2148c9225959af0a250ccac893d2c5e46fcaef8946a37f67b449f91bf129165664a497853456250c20c99ed127e65648169589066258bc482842928ba525cb698947105a567ca6f958132f21e2491c90c910026aa2864c9430d8643243d6866327aa21d445199f51dd56a76816993308724c42b17c94b121658ba775c9431dd61d0cd4e5ac1927a2124d609147320e5e248fd5a2bb4565e143d9989caacf1d049cf536780be250c168894926ce64ae4a1816f32554d9e9a9894312924d940b784f50926063410e9366b45768acbc295670d261a54bed88492ffa57caab3da2b12865e1492289472ace1e3c3c8972f33ae24f499e8e39009259ac3d9928f2ffe64a47a196eb10663d8c70ac943129213d47c8805d26ca5bec70a9a83245d4d964a4933322663cda71cd9d7127a38e4ab3878f0f225cbcd159785127e22e49b291f10e8a5ff4bff95e91dce5baacebda2b1286675c70c8948afb7563c4a159d7928e5e149229a2b2ace1e4c3c78791127e22e48f889490e4a017c4a182d102de124caa7921503e6124c4a184f502de0b44ceb97db034206947ff99071e6e3f9cab2556792925e14ab39a2b128638e470c940aaacf24f44248f5ea817250c1689785248a13d40b798892c9224fc39288b9276a47c49c6940b22e6575cbed9567320e5e22d15c94934565e14ae795cb2c09573ed1586932f0a1a54ae78fad208a251a7d6c93d10922062d15c94934561b0c71c97851f5a1c9caf7997d204e4424c8793e70e866a8cb1b91692dd53eb6d1586c32f0a4914ae58fad208a251a7d6c93d109262f48a38f5f225e3eb4b1b849305066a44b7551699ec645a2d51d5ef354669c42fa882b0be25cac87688a9116655bca8b93f51ed223fc3755a2b929268ac4a34fb7927e1a3439286c3247d68ae49f8e3d208a24f271cc947129238e402f831f345538e6bc29245127a252424589472f0a10a471c8193237e3edc2928e2d229e1d048108943043e08748999a1e9c732524214893f1c7246d44a14e39af0a24f442491471c72630c7d64fb790921a4c45286952b9e20627c3d7fd1f0e5eaa9cec727273a4f9c7db59fd8926015ccfe8f91229e4b3291ed7fd247a5eaad1ac93d0e4e5e1418e8493346668d40b789432bde124c49e805f0e4e647cb0a9a35229e06547b0816b211a3d1493d59dd9292386449e5785af0a67744a4842912961b3c9c6901cb3bb6774cf69784b3bb6774bc2893f22b253aca509987129224fccee977f2de15286a5099dd2f0a24fcd2d8947299a5e14ca989430e825284367894927ba0cc4209885d2a563e5c72054eba36a250cca994a1128e24ec41a872729d6509ca5054eba9d64284b375953b2a6606ccc3893d127e6774c6c94a10f7e133c9c1581baf0a24fccc3995333ba52844a3981b29421b3cbca579b8f7e5e6ac0dc93d05962524bbf98d92baa696c24581a7299a08844a484f32efe0aa41658415303644a47355953927a661c4a494a1128e0b2cca954a1af0a24fccee91591296252449f99dd330e5284bc9821926f15e4ecc3894929425dfc4a5893f2f0a673cbc983a50746692abc9d79312861d044a4894b2f0a673caa99987127e6774d2d907b044646dc76a8f96a94324eccee894b129213cca50579392965e14aa9893ca943251ca50906eb3bb661cbc28283050e67749cd89492f2666ec245816f05f60954a6290bab3bb5e14cc385252d2e250abf3c68d2fcd56e634595b8b587107402f9ac2a52744340969926a46b24fc0f382b1318d661ecc39785246a25240b7848b10ba1b3c3df8e41252643ba91ad23533da5e12bb7d92109e65dba91ad2352f0a24fc4a48943330e6774aaf91bf24f9557eaaf99870d9e217480e555faabe677449f9785246a24f44a4980d33ee) (q (ReplayFast.packedGroup 6 0x3e6c8a5894730ba45343df894909e66014adb99cf0606124c7e196b32d825e9c7f7849309e6251c11190251daa5552bd3d5c303aa3e2440c5341a68225126f0cde1127e063cbd381c930a1453692289452296251cadb8949339e655a8a5d24522961efca5996b0a29749144a2914b229a032c4a499cf32ad453645b8769120a491493b893f128a0aa4a738943031e3e6c858914d2c765d8441693cf30c2252427983031f8642bc7b181c91fca484ca448e58ae734b4c8c592d91a5e4b8c6a08d572e71452e4169ab122963e6c9229277128a6014c7e80c72b6e2524ce784f30606621424990cf2d820d5417793ff1daa68fa8a5d245128a56dc93b893f031e42c48a598f106aa61bc0e781c921dd4d86ad28d2f1ca24d84d1a5341a19e452ab45c8492d154d3e24c934eb5870b2cd615281877a331a93bd277339e4a049a08949248a251416291b52266130c8679a97209949dece7928126822524922894524ee10c426190cf29e949de4a1928124ee21749408f9b248a2514c2e8525129213cc7e18f630d9223ec80d96372bd549de940885d128625242798fc31ec63e6cc2e92810d921efc9a09245128a406cb1b9277034e570c0ea90432d62251cb2c8f5ea4ef3e6c4a1985d129213cc7e18f6325021b2480d963711f657aeaf5876127d16a5e0b784f3074a6a5c93b54cba9963e84aa85281a6822524922894525020b140b791b5339e44cc9c58f7d128e56dc8de8fef1c62571a940d245128a4a041d283a3339e46f44a38789105a6ac2940d24512863e6cc2e9341129213cc4a29281271a494c293938d129213cc45c886110be58dc8a994871ebe107c42483032e024a0c70f953900ae3e241ba944f26694a064a18e319f3661749a0894909e649144a28665120a22e4718852506064c14a52910b2bd6251c8a993e921061dac94087931e861b149b592052bfa3d8cbfe91bc9c6349144a29acd1c62433ca7a57fdaffa486a9a7c2cd269d5ff692696dca063030c81858fd8f6663f29a0d245041a2512ca6d0b315a166a6cd48fd4a26b357489a4f7da71a3df2a64d63722a65322995c52710926742bc4c73f0e92255ac4ad71f26c9529642f94a4b38f34aca165403a8063cf2aead897026a44327ded38d2b755aceb598fbc9f373e6c4a389490926491449e90b3127e251416580c311765754d618665120a1da4ce388752dba4a0a7cdd245128a56dc4a48493127a0b2c061841d35863e6c18199cf01363fbc8de9333204a5c1cc4a57f3afe63c6a8b9c94902de13d48b995d72f114f96cb48c6b324631fc96c987325be4c549f254fda9fa4caa841d63727d13e1e55e8fdcab9732ccc1d5a459c6a250a955d2ab1ea1527e249949eb2ab4b7ccaa52e1a55e4b82cd4d44135714e768f48f54ae733944b9c56a9999a5aa4c1d4f6d9f9651047b65137a5a24fc496c9136ae735ce47ed53e59ca23efc9f28fdab46b35547aa9739a26a47a29f2d3e523d14e566979394b3bb4b5466692d9257e4b7c7df9955a55e5d5c970cf551aaa44d49584f5199be3d429f6d3ed25c14d869f68d46ab4b56949705395ab4a351ad15ccd319c94b5666892d4a57f334467252b9a5724afa960d2b925814abe6c392aea563361c9584e519b124aba959cd89256547a66c492b09e232064788881aa313107c8a791889cd739ac4a459fdb3fa2502bcbd9212f2d5e9e6ec97a69c6338c44a5567da36e59f29ffd3ff127d3a6e74d91e8b3772604cdd56d9adb22502d3ec2d334f9649636499249fcb3f944a15729ae5225129a3c3a3268d47fe8ff8942ae1f5c3c4a258ddb1ba2512bb1cfdf2ec53a7674c8e9cab6f375cadb4fdf9faa3f7ac45d3ef1e6d3db67b6988aa48b5e149228e5134564e549b09955247a4e54cee8e50a72b65544a48e512f0a4e549229a2b12861b0cbe997390a4e63bcd1a8947116e1da49ce8789335243b49c759a9928e20e448293cf33523fcc8029a44ae7365544a197852e72251cae5893d0e823e1ab9cd9552e725e12caad78532aa251c72890832bbe6772a34d3d528d1420ebc29955128e577cd15893d2106252424983032d05420ebc29955128e577cd1583f332aa3944d158793128e22dc84189470ed220b4c30508387be5e144a18e51127a68ac9a49245018a420cca689489d13527c1ba8e89289d65564a484931ca268ac9a489052f0a49142008049063a655427a816f22664d04cee97fd27721eccaef99fd1c5a065434686951ec2581487687612c1a0c14aae922108664ccc804944b2dba396443f969b230a482a716c94932aa39449ca9a2b2f0a4914024831d33ba4d8470c99fd2bbe4d24899934102de13d420084931c5a453c7c8977134565e149228e5100926554cee93611c5a1d048a797fd129205bc200878f0f2258dcb978f432cd63852bb8d8892ee24e3486d9ac122e55dc64a48493311222a4b4d918523ea6b041b29220a7735e14bfe8e5134564d249229133268225240b784f526c2241406493b127724d4c77799fd2d3a3d0cb909771060a3da479d9add1c5a1a547b090ed1fe61d84b06889310ed6b768a79adcb2ab68acbc2894332aa212499b80c507ee69ec8a353379286655472893370e824b34bc285cf230e2124d15831d009210044a48493334e550c8619a7b07ce527cd445955af0a250c3619a2b063a25247289245127a) (ReplayFast.packedGroup 6 0x2514d2896552c32388c4a490072f494d364a3883910be218479c9737269948960f4805724493a967528ebd2f59595642e8947116e24ec41a8789216f251c3b487bf11ea4c02b0cc93b128e58646598abb256a2e44c9a8c6117a63f4c95b8789225a2d147ea9a4926a254c483f90b71aba33ac6959655127a2b44a7998fd253a5d8cccd9137287234f4c67513799d62f4c55d92b517224adc49d89470f1220d4b0c912d168a3f54d24935118c232ccb2a8ad1127a53cc94e999b31fa331c9e790b927e23efc6358d2b326a3f4ca98907f216e357469e91372eae604cb9c8faf199a32eca459872acab251471182a12caa063c4a05955927624f4a798ad115762e647b68940ac335a844a350b7928e1e2449d90b71292586483d50b7ad42251a711c947127e24ec2b688392a794b762da87dca823378c4a18deb26ee264cbf751e595762b44d6b916cae9324ec39697eaafcb5f944a2539992860b140ff9398a53f5a1c79b5447a88e4a7ab55c6e30d2648faadcd12f2b71530e4a182c522095296181952106f9407e6f18de535114b864a1816f058a13d4c8352a5853a4a92c62d9f731c63cdad23c165348d596e17f831b06f1615e3a098569d530a840c79212b50b6a1479d57af892601741998f94b0f313e40ff82c502de096cc3c58bf927a017cc5f8f8524c55f9e49d893f0e5a5f9aa2ac18f063a017406e94549eff2e445a18fd5173224fcbb18fcd2e2e540c5c896d72e2e697ca1d5a5784ae695a9f2c6db31794f1e34a8f6120ae4f1abfccad118ee608cbfc58cf998e31844a38c77226e336466d94332ae2202cc67971727c967766668faf30754856396868d2c29691ed239214a2435d840ff909a9cd339a41ba5935a56e4b02989d425262564bec979873326a4484c965313a6266772c9acc6118d631fcc9a5583aec20814ac15935b26a61cc7bf929aaff32e4455d893b2ff25ebc7548f4b2cb66312890cf4b1d524482952c2a529ad5ebe5c897f91d563ebc7bc97af254952f6ca494bd1d563ebcbd79716a54b43e49525ad795766b5c49d59ff972250ccbe199ff2ae341d4b2d9570af9b5f3479e4ecf9722653cc2299031d9e540cc935975b36665d47f153c78b5a4f1acc4d00533114fb69f692e0a48b34f49715885b10a252c9228945203e529442e94c32d56530cc42894b10ba23dc9228945294a0b1480f82a9031e5d24a8e93492e464794a089921012e4b72b55c7bf2d2e5aac0ff92a92d62206c04b9921128e20cc4188e052c16388c85b510d929234f48869954a98749144a294a5058a62144a587bf203e063cbca82a929862174b55947510664aa4c9081ff2d2e25240b78493060667f487d97973422394c373910a9bf737eca8c5485a7b647f2a52d8852d2e250a80fd01f271a6214b559245128a62144a5893f0f7e594c4a182c511ee407c9c691db11721994a529485271a5d8436a95c308d64fa280fd88512961efc4a49885129623dc49f885d1172407c92289452e1a4d647c699212ec21b543698943058a05bc8fd99072c6e51e4aeb9714a7df2174add580f927a1054c074f99819e503c79b8f9927dd4ece16593b2a03f24fcc42894b248a25140d388fb0cca22e43df94a51296217480f9871210549de9588f54b10b62149229277127e25140c78789128e539cadb82a926820b1480b80c7266625229a0d245128a4d04a7385130a3a621493b8789128e1e4c7cd894330ba58dc7a189452b6e24fc02482a9031e2524218849326660c0c867936b249a4ef495693c321623f9c79d83792282075490d5341b10a491493b893f128a1e244a395b72682539ac42d885128e539c9c69245128a49dc49f82a9031e20b49828905116e1da49e68f693072668ca3498611bfa3d24909932f128a2524219843105f6433c85881cf0392486ac42d4e7310a12fc25a9245128a144c28e95b72dd649dc49f8f9b12920c0c999924d2422425ca3d8f5ea42349dc49f80491292124c92289450552063c18195b729ce4ccc92699cf0862433c85896eb120a4e349089213090a3da443e925b1292124c02b81d52ecd496e7c48f5eb10b491493b893f128a56dca739341928a063c4a499cf08624d02b75d24529654fe60f481e503d6079c9fc54e7a48a2514a7387930f1224144a395b70f221e3c7cd8949236a673c279849312863f0c9b5928330ba5fdc7b1963721da197cb75889310ee21f43b596dd249a6212a73d245128a539c293894909e6496c26387bf2d62251c8da99cf09265c044a1992531e2031c81296e2b1e3496c922894524ee539c29387bf2d62251c4a4849321de0c0cc78525b929213cc922894529ce149c93b8f9b236a673c24990ef25065c04181894330ba496c4829245128a539c29385130a3a49dc49f82a9031e3e6c995882d0ed222dcd58881b30c2658474b90a31daa51ec70f948f212e55e472c9212a4b7251cadb8fef24b6453441989f5106249d4063902510323b544249554a4eb49dc49f804924e945364a295b71fde0c0c24984f30a4e206c3d998f1018e4094b71ced52aa963c649f89450a4e42c40ea8f891ebd452ece78ff0a9cf491493b893f128a0aa4a738943031e3e6c8a58789128e61743c787912c6e5fdc7a195b71fde4d0417e98f10ed62414876865f10ee224cb71969ea297491493b893f128a0aa4a738943031e))) (q (ReplayFast.packedGroup 6 0x24ecd67893d34ee62f4b008f60a3cf593ccc78948b0d75d841069794ac9f251caa9976112821efcb27979504266474c4e564f927624f4aa988f5128e1da43df9761116e1e2442e946f2f2a593cc3591e7041a2514c6e97312a5a3c7479458f396b2250449d893d29e64792b22d645286a3dfa711c9491c465f9c4a387891276250441a95532ec263cc102820d12865b2c49e894726ba5de2b65d8bd0d265b2ac79c94b1fd263cc4a18e1912794d7610882132826251c45b805f26ba3bbcc7e91b330d151b6bd297af266546ce8d9946c9c47554cbb08945041a07fc4a5894312161f2c71151dd929647748f14e23929621748f155539276251caa98e233372252c42e88b71e421e249ba894b2072251c3c48835116e217447a876926014c1e65e8cc733364fc4cb7930726123d947a859b99c46554c4a599b90db65e52cdcc949128666e4b4789411276251c711955312964fb449d8943129266e470c893d1282395caa9894b128e20d43e595c1230613e44a4894302de122c181996d2f5e56841be53eda36a4e349f68e41106a1efcace53ed92825634b9a8948b3735f9c711552d91e622f4a96521982c64862ad0c943091a5684b1f99b89c4724ec711893f128e20d42b6953c9ea33d449f651dd93fe4772711d5531c46252cb5089469c47554c4a0970f2d2e250a896c30328994fb6c5d93ec9fbf3f7c5d757ad92920c0c2499220b3c30b34cf0537590c24e3aaa9c9470f1224ecaa98769116e44749ba5935929205bcced51fd855a47f2b00ce9f0f7a5802aa9d553128a5b646598abb256a2e44c9a8c612aa62f4c7e992b71276251cbd689450a4e1e248968b451faa69249a8953120fe2e647118525116e1da488e98df128250d45ac9acb2dae31ac41c934d295631dcb9d98f7297a592478d9765216e4f3c6ae8ceb206e331c8938947116e1da449d97ad2aa6251429285270f12637c9a694ab1c46447499a8f191e3640dcb9f8ee11db63b8c4a485250a4e1e24a55893b2a7e3caccd5883910366ac482a9649128214742898769116e13cc1819a3f2a2a0f2443b8f231eba425c4808e5d0faa6334bc496b71dea41e2893c93d15a6449cc97981327be4c5465d8fbf199a34ac9b05553a06e24ec4a388390ed222dcbd68e232aa6574449e90371c462504caa8948aaa762743c4953d223a1ef43e08f6b225a4a549a68f61271e2714292847108be554c4a199e521d25c6c77293e12371554ec48893d2aa62502caad8e320b667dca0955d1928225244a3876912765eb481b89bd327e104c71199f7092613cc1819a3f2f5e574481b84132f5a26f4d1f851b0a22388c2799473212e0c0c1df8947116e24ec2918527327e5ebc24999f71e4265540b79821048e3d147f9916ab2ab251c3c48c6112765eb4293921529e6388ccfb8947116e1da42919037137a64fc279841306060efcd218ad115764a746358c7717a24ad45c892b732aa45fc9a8973b286a2d145ac992f262a32ccc9a8fd32a6241fcc918cc7174a5fe4cb78f65347e3574be491e711525d947449a3526e217b484e5a359a56569469e9a34aba3250c0b7973328264ccca2695d133a611227f9c195311d68d67288d2b2eae68d2c9fc413271a4e2c9a68949339e26540b28f4109e60c0cd1f9413289a39aa81bc93b128e20e4bd690371276251cbd68e232ef264fc29389bd0a463fccc7c89469fe725047f98948a06f2514293878934e13fcecfb89472ef224f445b935d2366124c790841900be38644a197d31fe61e4c3c39037341e57e47c24ff39c32250c4a388b72ef222a49c78ff2b27f251c41c8769271a4d344a497d30b5a1ee4c9f89429e431a543c688a89d13124ca1c989700ae3a227c2cf612382453c7c298b31e423e3a7f9c6952eca251c45b87692fa63fcc8f39415060a124c02f9683293e5d1ca09990d289d48660aa9218a6c34b4c8c592d926c15eb649d894710721da44a497ad09ea22dc92193a11276251c41c87692f5a25249219161128e1e24d2897ad1292388c921893b318a0e74acc53a1873a4e849c3947327aa60e4bdb8789128e20e43b488b7279e44548f35161a71a4d34ae8916132b5631670c87bf128e20e43b488f50fce599c42e88b7127a63143c3878d2cfe1fac3f893d52f72439475e91c6b18b1efc4a388390ed223d442e88b726015eb649d894710721da445b894924865eb4c62893d1db224ec9219a5112925eb4c62839d25b93b661ce84f3270e6544a3990e930724f5476c93cf2f92479c786936d1e7a17b4a464ea5a71e3daa76cc789128d4b764a197d3269a24f42e78741128e20e43b488b732a2566487487870f1a5cdc96e983931fe4f5476c8ea5200a662479e97e30fba41b43fa85e3239d631649d8e2334a2490c4a489432f5a25049ae98c533ee251c45b97d3269a63f4be49599252a0ea480494131dde5c0ac7ec789128d56664a38769116e654487493d52b3260e2bd6c94710721da445b885d11ea1efc3c49300addf5bbc49e58c5af5e631296ec80125b958660e69a0ead971a54b655655928e1da445b8789295a44741b9938f1ed60c14c2c9032b25f31846358c7f17222aecc97893aa44b48944a053718f7e4dc2921c947127669444a488b70f1259cc9c396a120f64e3c92188a8ab33251c41c8769116e4f3c91c90051e1a56643ee5a519c46) (q (ReplayFast.packedGroup 6 0x4ad47b68fd9172269249a88c772c7a4aecb2583032aa6464469e969d2e022e94a1c89490606511c2798493249e3d8cb80962d127a24ec3a09553063a104cb8989bd0a22146c1be9555225e07540e58ff920b24f443fc86312b0649748fe94d6a87333ac9478cc720fe34ac96c9439307661045ac98229bcb3334a1c9a2b1bca37a47df98972eae5694959939da5aa4e72a1ccccd34563efcbab92e31ca23d548f492d5226a50e4c41942ca53725242498413060613cc941970124ab124c18e947334824952c3dc9450a4e063c10682a130f664e2b27cccd34563efcbab92451ca23f6c8f492d5226a649cb27942cb197632c94d8c6d2d294f969f28944a76725040d093b2b1632504a3198b0a26b355c89a513d9aae44f2959cd5525654b566aa9134a54331b49504e519aba3942957cd5d255d6676cce92d4aea35d4496a507fa0fe4b52968d99d25a14b4ecce92d2a2ff5d44969584fb09e45fabd0d7a119795916b2382a3247d5f1ebe3893a9de33bc4b225a47b48e250291ed23d128952662929498a42b48544a251e5a3ca2502754cea9127d3ef62148fbcad175a2c49e5567aace25128b6d16d12815b7eb6f9552ad575aac4a253479bb64d1a778cf6d1de156b649f95ad0902626ac7bcf6d16b24a9c778894131ee5104bb1505d927624fcb31873520b94f169e2893ab44b1a34be997ab0e821b5cd1254fb885264cab16c9492aa641144a053c19a9e649c438941aa9c71e4441896370b5a538ac95c949208a2502a2cc9492d825552a4cc4292931518648287bd28c15386bc28940ab171efc42e88f52b1561fec3f90f29d43649c75094e0aa9f250c16389491282553ca2c992b03424d92a23d4472782252c49d88f50f6e599cb168943128253ec49f872d344224f4ba4932125521a3445c91210dc61b9492c90672812158412f8f3921ce1d84ce18f3cb443252c47a93c1288e1edcb16894134422522a7dc949288e4f044a587b729f6250c70c94472782252c3db893b127a4c8437286e32f5543ae49f856721d566a65c8894115764ad45ac99a917322b44d6b9644a88f554c9e0893b288e4a3c49e894b0f6e25144a488f52ca62174a3389432f660b1cb5797811fce250c16389412a9e5164249805f02de0684b2d8ffd1e6d511eaa9831d129623d49e087b7128a2524b29885d28ce250cbd9944708325abc163978135122502a23d3c112961edcb29894311ea2514a338941058a4f044a587b72ca6250c49e93c11092252c3e589490926554c18e972709f23984897905912161bb48ee53c58ac24f127b6cf6d1281608618184133041526618f9498b29f35346a795931a9a353cca78889288d4f064a0894927825a5cd1053c192764f0449e8941129657c4bcd8e4130ae24ea720c943236a4e3472086e50dc65fb2bcdcabb256a25045ac99a91fb24f04bc28b91349257c45e89351127624f4a798b9915a26b5cb22979b168a24fca1a992d18da4a84c359857174e250c84a99b5262a34ac95d964b1e0a331ca1292d525b625240b7894b11ea21747e78d5d2aa64644181849308260c743df9795255231dcb49972726d64ab4bb0910329460734a08915b05a6074ccb794d5221a055415a9208b0af252c36d97bf30ae3a747b0586b92824f04af8893d2f3624fc4a4986b12865634b479734b0d7252c49d86db0e825efc74e8f6123815e6eaf8893b278224f44a089491296554ca76894309f2124c18e868d2242496473055f192822524af889412782252c47a89492aa621747e7979b12860b140ff90e309263982af8c94b2aa624ecada95f10f26107c249986b203e52dcb4b94c2af37252c42e965ea7834f044a489412d2e68829e0cbd315764ad44a08b5933523f649e08b9134924d4495d8b9915a26b5c49d893d29e65914b2589451a7a2524aa98d2b2f3624fc5a29a81286a063c94d8c6d25423c14b4b894309f205bc16281ff30f25c3c8ff8ceb315a66ec9898d4d1a9e625cac980471c12483abcdcd2b17a62aec95a894116b266a47ec93c1172269249a892bb17322b44d6b893b127a53ccb22964b128a34f44a4969712862e9c27c816f058a07fc84a987931e647fcbaa8c6d25423c14bcd89412d2e250c4a2894930f24e644a495530606104c848579b99d662b4cdd979b262566eecdd8d5caf37649c4189662b15b62b4aa953c192762524bca97611282252c36493c1127a53cc55d92b516b266a47ec92c117a65e6c6318fd31bf64d44a98894309f22514162816f2256641c5688ba70daa331c69e955333763574659907f18ee464424997ad2e766524ba692d51fce408c49f8b45286a063c9128fc525fe5f14c4b943f316e4c1a811c9411292124c3df90230f265292811c85d0cca4fa445c913eb37702744a08945058a25240d399bb08d6408c9f5536f9e4e3c5c9b7579b92965e6c49d564fa866462a711d7011cd54c4e6639312aaa7554cbb0893b1c46593c4a58205041a08441098943128a5f9c8f38948afcf5f9c4a289470f121da445b911d26ea56cc4a09673327e25144a387890ed222dc88e93752b66504c4a088352a7a4a5445494ad2eca5a0c4a289470f121da445b911d26ea56cca098def083e2504d3b965531220174a035683927a5a0cb81975aa8db51b44a551e79282593c4a5955323ce08344a28205128608447119761128e) (ReplayFast.packedGroup 6 0x44bc87297ad239667e47438741254a474ab07c93b288e56e4d5384cb09864d8c4a484310866583c26684bb11ea1efca39945f12920c0c20983bf1eba554c18e99c107fe0fecadc944734822174b16893d127625042498f592e4e6a248978f4b02ca4394bd691cb238a67e4743903d102a448cbd8c1a92b7624fad53d5b9288e1efcb16893d1292554c49d894109266a9cb1689412aa656e442e88f5127624f4a2392cf25356a9e94795212b6a13cc1819a6b0f265162ac5d5b92c5a24f449d92cf90624b3cbd45363ab72251436d962d127a24ec3a088f52f7e511c3df89492aa647049b1885d2b166a9c3498941127e23bc99c97ed0926648494d839d08260c7425884cd2f62555289ecd51227956e64a095b92aa63bf44a49447085253ec4a2820d1fe13d6616684ed082e3d6294dc39d253562ee950994927e23efc7b29841307633348c598bb25c63944ce38fda9fe324eca2399cf12920c0c24995531fe240548dd55b9927658b449e95b90f66554cc77893f344a4a3c41897a92d7a0c7490a89411dfa511c1069261054a0a74a23820d1292124caa9893b09e669ac9a7935f294956e649d962d127a63bc49f9215106225244a084931dfa554c8c8944709e60c0cd3595b91dfa2524a2384f3127658b449e9215269e673cd3583032aa60c7494d8413271a10c4b079607041a4984c0f92a5346156e6adc820d20de2f4cca88d2b271a66a4874946130ba4172c77c93b106258b449e894131de4a3cbd49553127658b449e97ab28aa3bf4a238949127a5eac0c787b333ee0834804995121d2599cbe99006b1df2504a1a893b2c5a24f44a484931dfa511caa98cc709e669acc77944734d6252418184f3082651ccd2083bf1eba5c4c4a494472aa669ac94d84311dfa5154bac831d339e583cce08e9109e64d3c1fd94731d0a5a040c7938d08260c0c249962d127a24ecc3d98a92c0e4f6cd4097cf0902495490b57138826554c18e9a6b12920c0ca2384f3127658b449e8efd128a1d04a3697132122084c89799df1e9643d48e5881321ca43a4a2f58efa0de4e3469598ef269e063c106981f21ea1384c2794612f0a08dc9e29047306a667c801584f98ee25046758949060658b45ac9ad7157624ec49e94f315a23db495a8fd9309e124c659955323224b0469e8b91335263dccba8bd3258656e475296c3253a4b42c77c9412aa64644b16893d12762f44c7799a8a00f401cb5a9046afa71ecc49e884910625984be999eb327a4392a2fc767100e517ab03c7412c0d3a9645b989d0f123c847524efd9dfa5a744a04efd9292511c21484892c5a24f449d8523251e5c0418184f30a4a63bcaa9831f1dfa0df4c3b95549dfb548476a8efd114a1e44c47592d92822d64c965439b1764b8c7288f55338f47a4ce39134af572514be997ab1d2e3a7c3498e34a5a3318ca1e963d307641fc96c8de4ad3b5a749c6893b2c5a24f49689461278a2d64b16893d25a224eca2394390a4e6174418969d271a2524a30890520ba50d455d94f315a23db495a8fd935ae613c960928f29c22f4c9a892c32d8634ac63b8cc719d613cc6599553232234f45a29a81337a418cb1e97ad20fe05bc96c8ba51bca608ccc053c5920a617449d88310e6a4f14b318f0921065facbfb9402a5a3511cb4e8d2b271a50e4293955323224b4455d92b5127658b449e94f315a23db47ec8b9134924b04a238949060650e429384932b722d147e69763127e50d4cba92c32d86554cd408283051634ac9478cc719d613cc94e98f320c62e940b797aca5a32f4ccd4d62d127a24ec63b8b9115764ad4a798ad11eda3f6495d92cb34924d449478cc719d632cc69e8b59335258f483f92d91bca60eca1e984118c622dc3c4989d31be22a43de9153127e2d14c96d43532595a76b4e8940a15f1f046fc569da88e50e4293962d127a24ec418928f12920c0c2798abb256a53cc5688f6d1fb2124cb4e90af2e022e9481592d1231e6174a70946117a6444c9a896c320c65c5c7ef8b45278a19948a997f721da5a7cc1752d1a87258b449e893b15764ad4a798ad11eda3f645c892d11292124ca2394390a4e58b449e893b251e331c675830305160a0cadc8d2b31e54b465e9935125765b0ccd49062aa7f1e4c7af5063a88e149cd35962d127a24ec63b928f198e32ccb1e907f1292124ca2385272c5a24f449d8c77251e331c675830309e632ccaa991911a7a34ac96c8de5307650f463190632a7e3f8ca9c5a6ba88e673c4a484930606554c49d9a6b1fde405602e8f889fc7015c7c458f3968a24fc55d893b2c5a24f4a798ad11eda2e449ec8c771966554c8c892b51fb24b0469e8b5931e63f8c96196c3253a4054cb4963d2f8a4b449f892d91f7e3794bab983b25c66104728994f273956e63a0893b1062554c8d686d70db26a2cb1b973d2b723e22a1cc941196624ecb16893d128a4854c778ad1157653cc5e88b45253a4ad47b68fd9172269249a88c772c7a4aecb25893f0e82554c8c88d3d286a50e469593d1288e130425484bf1292124c18184f32c5a554c49d831d08265c4cbd785110a360df489793331ff2614c41893571c1e0efc1e5905910061fdc86253d199d64a3c663907f25b23794c1d984116b264b2a1cc93b288e58b449e8945242a24fca1a8949092632ccc778ad1157653cc5e88b45253a))))) (q (q (q (ReplayFast.packedGroup 6 0x5a1c9b597011e75587e06396a1204a251a903c68d11be238490387932c3e4ed2903d30f1292242c18188df13ce6484903852509866b6c4a3956320ca1e3c3c8964932565c049279459127a3f9c7b1841f0e820de48449976a40f56e4c4282a3041a2524485830311be2384c909207128e466c83296492516237cc90890b11c24c3cb0b9207128e466c46d8909120e279c20f841d127a1d0438e8721103e402c8329649117253dcadc820d12923d4c78b89412b6e4afc99984b131c2644a95fd36b12920c0c95695b90546083426e94e52e02493c2709a8527b6074414d528baaaa516421984310962391c04391bd128165de8979976a33767b44a0520792920c0ccb69adb091269642149701353d585eadc930f11b6237c4708413019e60142938947117e585c90383f90d1a20cc8cd928b35b660543ec8fa734b1585eadc94b312813e9eabc887ea61f2524485830311c256e4c909885261e3e9cadc89e72c8e0a8cbef530f927e0accbee839d099e12cc710930f2c2e4afcaa257dd8606387cd209267257f107cc4282b30112207ccb688191066251cd6492bf2bb13e9eadc988501122524485830311c2279cc908fa72b7262144a4890b06065f741d184cf09664c3cb0b9545083a24f4a7690cf339e2502beed5b9310a02244a4890b0606236c47089e73242619470f9a41083e1074d36881f103224f4d6494ed048a49340658f69342e1dac3ed9875293a5f727d3cfa7099e12cc7518e21261e585cbfd975d2a8a251c3c492969f4f387c933841d127a559c10692bf2ff651fcbae8f6f2a794afe75195211c3d3a8e259930f2c2e5484aa257fb9f425b1c2599266a5675d5c959513d98ee58f2959d2b3285a44f4bfd5277ab7a49dac98ced732624b647df92df2eae394496a97fba3d23d52b54d43d198e5aa2c42d88512816106c208fd12ff660eac9cd38d10ba64e289fc863227d5aa6b548ea3257d61fe181841d30fd4f060b39262a45b625c91693c0ac9f1eccc9458bb996662ecb278cdaa1a30e94868564fa5b232ccb1e9841317660ecb278cd8aea333ac965963d20fe4fc4ba85a2b99d63b5cc989750b3bb331c6598ceb2c7a50f483f92bf2ea34b64ba852bf998e32cc9f892bf33ba4f7a85cd8e330e95aa6659999b287a32cc9f892bf2d5242e2d65d94b265145d64a4848922e96516ca5994535955b8649e80c32dc15e36c98978d3455489e5688b433296489c7d358638f7e618a7d3cad1127a61147d3916caf6b250c0ff97b4a5db2514cb28f6131795ec60c797b0b20364041bb5329aed24ca4976982cabcf0834af354399f7e50e2722cc77198e318c4a19095174e5c5cc1e8cc723163914cff9a2e9d9b2e9c4a19095257149de9f89276a8733d94a1c5395ab4a4e547665751a5be3efcba85277a5b23efc9575751aeae3b3672892d523d23d527e8cfd11d9945fe8bf96e52ea14abebab95a5255e4b5493b55b9ab72511ca798943326a250290ec487070a0df2b27c80b2c9d608687f9554a267250c10c82c533b15ebe4a497af2266673cc1050db9286250416282191292124c89990db2a464872a79d4472b722504a79962d2f0a5b644a2562da9e624ecb16893d247a511cadc96d8a9e753ccae28bd1288e588cb3389492b72250c4a0816f09ea554c8c8849322664e2c18199cf2f5a69ac69599a930420f9c92a805d1bea393484c54f3957658b4568893b127a53cc4a095b9174e2d64d6b9ad3256a3db47ec951912864254cd98b9123ca640cae28bd12eaa4a844a294472c46599c96092c32c9608144a484f51a7a554c8c88cb3231a4a3cc7c99491dae0c741f38c63316e31dcd6e8d2b287a3b349849729326265c449f8b4525b650e4a1a92aaae5325143469728b5bb250c0b7914f35ba42fcd4455c5a88e56e4b6c5623acce2504a2389492b72250c27a816f2c460814aa98d2b2b8a56e44a19667129234ac55d92b5127658b449e94f315a23db47ec9519258225045d38b5935ae6b4c84a99b325862e448f299032c96511c102816f09ea34f4aa996d917a25d549508c77232261049398cb310624634c7c87b3307645fcc5b993126124b6ccb8975725c639447ed91e926ee3a8496a55c5b59a464424996d927160c0c6f999cf17a269accd49951303e608418e841309c2535cae2566792922504a23893b2cce4f1c852893f33ee56e44a1849306061efca908f152e660dcc02e9364a78f511cadc96d8accf599ca2384c32b72250c8da8940accf56e44a1962d127624f4b338941128a511c102894909ea554c24988312f524a3c3c987910f1e415c9e3933d1cc142964a290a521366414ab1566792822524a2395b9128613d410282c5217e4b843e5885d127658b449e955311ea20c4bd4928f2cce1e4cd4483e92de224fc45c99c52e0a5facbe68eed2f753f8e2498fe2b5a73db4d6957bfaf7e5fb2adcd5b926c64a6c4a0893b2c5a24f4aa994470f7e0c7c4a4842909164a3c8ea94a5083e13ccd35981ca53724ecadc962d253624f447a885d259d4a6e9b18941288e2524aa9842925354d8e9b195b911ea24ecb16893d288e1efc4a49aa70976132cb1c95b910ba23d4ac5960eac734a3ca9095b52c720c0c1e4879328be2504a2395b90976252418184cb077e3d74b16893d347e24ec26684c32aa6124c9a79a3135123e248018f4b02ca) (ReplayFast.packedGroup 6 0x2522962cf6f00923d6a960c6db28dd4fce9f98b9128c64adcc589a4925824b1496595bd25b24f64bab92451ca23d548f492d5226a5a64a1692a723163b3cc1e5483ab72520cc028946a90725042939483127e1e241ce9387288a083489d90e932a2252289dc527227656e4c42820d29fa52cc1ce9483019e1e249c388b7115e24fca22893d0546063cb46938f11521c4495198ff282e3ecc33592e7073a25247da946d22fa67ca951d88532424a8c87498ff282e60e47d9866b25d64dbaa22d4b329fa56e415180cf0a4e23d4903974f12824e4c3888943288a6342a41d4fd2906149c3c494b30d1a0e749c395baa90756e4c028946a96756e4a5989409f8f251c2b6953c9de7137c2748ef309b953f6a7e84370872250429395b9041a0e747e38331019e6704201948308260a8ca5981a72cf21234cf693db127e420423b81eb26923e6486b54fd866256e410682a3019e149c1ce94e50826520ca7e89412cf267b4d0e91951d1d53f6a5989409f8f3bcca7257d19c3a091289dd5b922760e74293894129665f4449f8fc7128e1e249c3941c9f8f250429380d905963f1c0d096e929f944eecdf89409c17251c3c48e0ab14f252cc4598a69c23250c84a8ba71722518c95b96d11c2158ae6ee8dd9129258ac244894b0f7e594c89d8942ad631efcb5851dd92961b6cc4587bf23b942f6b4d95b92ac642f4906893eac8b6214adc582585666094b225689811263941204e4f928e318c8c89a9325953926adc988512920594bd68e491c9e0912747c0cf057e0b347479688a4ef652493b58e59c3a6392b62c0c32d895d0e0ff97429c233f2c70852e99f662234974866a9d53010c0f48ea8b1175114b4b540fa81e622abbad775242638fc9104e0b905a382a949cf49025e4a4aab6c949091656e406380cb219e58acab654c183fe5302a32cad1127a2e449949717254e661683a99849c17251c3b49300a34724fc159969b217a4cc28c7cfd527b262145c852b9a5724b048c78b91256d669ecd39543234539ae06296c4a61f24fc4aa96810902497a86fcf452ddd481ebb2974ea88b2524a22849312815116470944534da64844a4890b060656e4c429207288a437c49f82b311c24c3c0218e6b0f26021cb7b8e0b10660f7c40d4e6b9cd656e449f80430f260accd56999328ca0fd4ab092331c0e37fc1ba5465ab72010c15999931c1539ae4a39025339e2502987d4450f2656e4903893f05664c3c4a4890b0606236c46f88e1324239ac2618433086251944a39a01204a012404396f710363804bc54e6b9e7656e4c4282b312920c0c90f8e6b08ae133c1d284b32d0a251c81299cf1281382e07e8e0b1bfe0dd286fd5b9127e0acc4a496c102aa437c25884cd216a4ccc7c98e4b1be2484ab42d685355a4602a22d207261e252418188df32425114c7a96252bda421c4a49207127e6484a2298f52c4a56e4c4282b30606437cc578e751281421e79d9465243e115c8435465a61e3cec4a4830311b62384265946507aa42b2af6d5b9310a083449f82b312920c0c4a394d52d82437c21884b12bda5deab12c94906065132c7ac41f082663d4b12894726d62502b12c4132c4a4c3cc908949060656e4c429207127e5114cb698af1e76107c106894700923f9cd4291f7128242c4a7a81d5098643bab12c41f31e947de4a395b9018e032cd468e671ce247dac57c20d2b720acc4a496c121be130cc57596d883a24f420f9445240e56e498788e1324253dccb68741128e6a344a0893f2b72251c024841d127a107c4a48303339e6a04b128f3b1fce6a147f791f733be39bca3e54459292481c49f95b905664c3c18188e1128a511420f841d082665b449e89470e824f9498c804910322504bb28693277a1e3c9b59977350951164a48303289a25044a295b9310a481c49f82b3261e2524485830311b62384c909445127a4f9473a8f41074a3d84a3290df1e766aec1ea8e73215a617cab550df842656e404396c10962391a73ac9e7240e24fcc90890b261e56e4a22893d0e824ce41598949060639d4b6093bd007a4cca73ad921261e25241818f3b1cea132c999946500ba437a73acf3b243e39d41be5445b39e56e44a496e9288a4ccc7f78e22a40f56e44a4830311be279c90389452ace24f4b74841d2cd22504ce7805f2cfa0dcab34c94909262502903c949240e124c4a05207a40e132c4a488b9074a0e8c987830311b6237c47095b93242487c7d389471282673c8de4fa7905a3e9ac49ce493125481e46f88db261e23849039a59117259a47219206acd3251c4168fa78ed260547d34e439216676cd2c8e43261e3f9c18f9921129210a424496692c2e0c0c9278ed5353d481eb3492072b720a8c106930f12920c0c46f992135b6251cadd88b9310e4a247f396c1098610cc21890cf24c22502944c9492b7259a490396170546083492784c3086610c486792611281493e4a483030f265ab449e88b9261e236c46f88e113ce648490f924f1ec64224b1b92892d7655d4abc87db10fd59a647092071ee62504ce796172b720a8c10696692c3e423c25689df2b72621415196b1128e40947a0991922a63da489f56699292250424999cf2b720a8c987830311c26484b5889472cd2130c7e197011fce5a1c867936b1f495a1e80b81d506f159a64a48493339e56e410696690862)) (q (ReplayFast.packedGroup 6 0x23d442e95b931fe251c024906524521dac43c887723ea5174b6c89430f7e54bc25984ad3382251447a95b90f221e3c4499057278220c43ef85ef247d4f061c380490566550c7f396dd24322502ce0d9c1070e56e402482b32e12550c7f396dd24322502cc5d98b127d50be4a496dd285e4f0490f50659292419442e88f51e4e595c4a18941058a1e4c10698ff128e56e420088330f7e13d497090ff3512107c40f579f928e464463b8c6312864254b8b943d30762e44bcf8e45316e4634c8d5657b116595cc684f2790661efc42e88f531fe251cadc840110354876adc97b12061419642e88f531fe251cadc840110661efc4a290650dca1b8cb1b881aa0cb252442e88f531fe251cadc840110661efc832881f083e664c49f89452582250c719945d040a102420389410606124cd18921d32c654bc26f934aa0cb52643df89452582250c47a8e3310ba23bc10298ff128e56e420088331172558c346906522161e4cc438f171e3e252479384b3128a1a34bef881f23821cbc390841f229e4034c104f27928a526434687bf11ea217447790651172442c4a48f1f1e4e3c5cc4395630f264b044a18e33040a63fc4a395b9080220ccbef881f23825b3c77f841f229e211487f9119127943cea4c893f2ac61e443c79057304a56e288cd1191bc6379c8794f339e664d6aa4cd499129154be1028387070254ba868c0c721a15266a4c9493128a10a4ac896b1128e64cc4a0545db10a56e2a4cd483128a3b2c49f99ed1281524ea49949928ba2502a4cc93f2932447aa2ed5b905460c0c27988f50912524c3c9820d08521efcac881a710ba5174cf6930108f211d4bf29261255a4f6ca7283a32ad9524e4a09493127a66fcadc5493a9063d7ca4194931092107c89695b8a9275ac44a3512d863e44b4279830309126214151820d08526964a4984b32d125352980c947105a1da445b87892601676e82b894ab4b32524d2c99db225a13cc1819a549d973b2c4a2948312961efc76589452b720674a41894b210a250cc458529019e5f5c42e91e2aa5f42ec159952f24ad3b2e7658940a25b12248964ecb9d96663c4a450af81fa18c49174ecb9d96250c85795b926fa6aaa86cc2b303264364cb34ecb8f7e4b02857d3492b714e6e4a18f3b27365042a24cde31bd237ac92b4e37a71a38dac53c94b10ba629acabc2a32c214b0647a988b2581443e0d381a9031e4fbc49f51a39172468a936d5b9011209147158e1d24d95a66b4c89409e03138426f91ea9cf70f4c1e693db92aa4f6c24c8e7aad332524b4c95b9286a24fc5b68b6b03ea3c04887995728920bec8578ecb2e861efcb0e88b910ba597c95488f5309a4fbc87e964d310e250cc9087930f1e0b140b79a1135124ab4d429a291fce5eb420d81c52b8645c47459140ac3b3b2c857995728920beca1a893f16da443c34f86990f7e2174b2f92a9128605bc249979722155d0e4a390af2e865ac2765d0af2e863b2c10690af2d3256e4a1a893f2c3a4fbca1d90169d975ac44a35017a0f624f2b0ed6d5287624f2857d7432d3250d449f8b6d215e252ca1d9045127950ee279820d32ae512417d9435127e50ecadc8b6b16da07d4b0e8f01221e411424995b71fce405c3c992ad21966a14b9281c5039a072c7659451018e5dfc99995c30892144c8a05017ae863d7c7809957286a24fc5b596991fce124c45c944905f656e41518f89219607140e681cb06366acc3469017339e433aa28c20d05465144b1d97b4b2af5d0cb4c9435127e2db45b581f52c3a655ca1a893f2d3237ac42e88b930f2250cc4594db16da50d449f8deb2f46217445c86992c61536e9f7965729b619749d688f528dd536e42e88b92c625e8acabd5b91296493485783030926252c10695b72666673ccab90251fde147428992ad316a2552857c9470f1222ec7ad882d0d3a1594857881aadc324f408f96e0ae875a64a41894b10ba50d449f88b92b72033c151910f16d6597c47a90fd2e861efc4a194db1152621cb2682c50f261e3cd1491032ba654741f39a0eae87252c34886892e865424b298942a1fb252cbb081ff21fa622c4a1551d838a0734a8e507b8d1a3dcc81853938f96252a818c2a320615a66b4c93930f861efc4a5820d20f625228f5c40f23d54e4eadc9699034e0a8c9c99699034e50d449f8b6b1f1a033ccf6894920d607348214f8dad3250d449f8f8d228a476c42e894a9f1b3e3442e91449f1b252c1068f8ca727250ca7494f727253e36cf694f4a28b50d449f8b6d16d64514061893d23b6252c7c6988b23c6595c40c881b1e22212c79288f121514516b4c9435127e451410699ed29e9476ea7b9699034e2dac10695c30392676a8a2c94b3116478cc539144a3bf252c8ef91db2ec2489ab4cd699136256e4294852512965ac45b68b6b2d32107c151845f08de11ac28f851503ea58742078955305a3a0cbb097949d07251ca1a893f33da252cb228e83351a251c7808b6b0112430483080e935293a0e1208e831d0245d2c16d6b92d2e250ad4ac1cd35295a66237969916d6119c1b981cb06fa11ac28f851516da07d4c16894729ae25242759596ad330c0c4a45227b242622ca08582d8a521e24292986312955196b228b9115a262c49ec9465305a50d49135135b05a5c5ccc28fdca48b375c6ef9982abc760c4af1514ba296) (q (ReplayFast.packedGroup 6 0x53044a257b1834e5ec2b62c2a32d893b3647a894a9f8f20c47e35863b0c6252a778cef112814e1e9c390f2a06340c44a252e1841a4b82ad8d8852b61434ec4290d2a7634ec4adc52b9a5723b3277dda4925763bea96fd2df1ca24b549588f54a63f017498f5a9996b25914d4c4f7196b259145c88f70b10b6214adc5499b10a56e2958d2b1293247a285ed0bd1295489e913894aa21f443c4a552b3a9324aca9f9d49927e5452ea4c914ab2635264c985a2ba93268aac5dd49931755d46a4c9750b3bb5264cee53efa7de252aa1cd49928713946a4c8e509bcb52646f25395a9324e52a36d49928d95aaeb55894aaac7558c4a55251a932494271dd4991c756ab6d56894ab59b5264d66584db09a252aca8d49932a162d6a4c98b4ad435a844a5581fa932607abd2d4992f4963fe47a894aaf075264bc15895ad42252aafbd4992bed556eaad894aaa1354244a5505fa932417a9d2d4992749403ea4c900ea0df526483759378dca252a705c7bf129543ce42e894aada31b8c4a552b5a56a5b4495b9645172162968a797ef12815cdeadc973731495266adc949905660a8c8798944a933526442e87bf11ea382cc9b989531fe197483d9637128a1b949cf914f11721a34c4397df2cae250c71995b928ba3da4d6494c70f26250485f894933b2547c0b79a891eba107c8e68e9b351a5564258967722e56256adc98ff1ed241ec42e88f52cae250c3df8e0b326e1974b1b8f4112822524adb9894a0f75264adc885d0f7e23d470598ff326e22e47b4945d2ac622a44a28941041a41ec49e8f73095a130cc51991926ae5aeca4c885d0f7e23d470599372ac625144a095b92b6e63fc7b48f451e6e5c7c4a456bba7d25aec86d4f73a93256e442e87bf11ea382cc9b9563128a083445c88a912823dcc348926123a2032c1628943311663448288f45339e660a705c947116e382ac9bd93712925ddc3b5956f0f2624fc76e93472d9a56e4a2e82b331fe3da43df88f510ba23bcc458943040a531cc8580873232250412284b126d645cab66d56f0f261efc47a885d1dba23bcadc945d127e0accc7f8f693116250c02491b92426120c240894105663da410294c7265e079c1c082f7296e5c949568f012d995ddeab787930f7e23d442e8edd11de5ddcadc945d127e0accc7f8f693116250c10294c7009225248d193d510fe506c419952f0f7e23d442e8edd11de622c4a184b1236a2502a97d52f34ae39fc8fa825904ba120c24094d123d65352a68c30323d65132a0dd5b928ba63fc7b4988b12860814a63992111ea1efca0d94d10fce08f478784b11e7a3d1ca1751a3ab7263fc7b491a3128155bea4c885d2b7224fcc7f8f692ade5d9445491a3128155bea4c95b90f7e23d442e8edd11de5ddca2e893f056663fc7b4988b12860814a639921009255bc90988a9115e250476d81e9265e3d3478b876b31fe56e4a2e82b31ed225044a189492e4205bcaeb963f086212c4c8c96db1e6e0c84c0c4f17aae64f5478b8f1f2dba4ba2bbbd4992b72517449f82b331fe3da4c458943040a531c47a885d0f126ab4bbb88b70ed2481cc8a823d12825924cd184b122e53b76a4c95b9127e0124a2e82b331fe3da43df885d1dba4b04416878935365ddcba790c7302a481ca218fb32c923b248dc866d069e4bd47d895b52cca3b44a539248a58363fc76e9761293256e449f804928ba0acc7b488f510ba4b044a194c72966251437296371282468c45488af2eca3d84924964924261d841828949265e55cc0b79593243552ce96096d8ac4f144cb1352c1928252643df92c1128a52cc42e88f52cae56e4c7f8edd2ec224fc0248f6928ba48747549a81127a3804bdf8fed12925c7c81291bd07463decb2e97dd094e579ac7fc8f529322174adc98ff128e685cc4598d10dc21b7c89f893f00922504ce7949910ba23d4d0b96570f7e4b044a294b331166344bb08941243a24f440c95b931fe251ca2e90650dbe5efc7f695b70dc244fcd4082a3204a46f47f7904905fa0e1c7f396ff0112129c710922aa27f217445c913f21053fb61518087018e48bad0bd0652932217447a98ff0f7e56e44a182052db22514d0b89410f7e3fb43c9885d11ea63fc4a3894321c65c24adc804920ca0c844a4936733ee24f4812965d267e384cd36969ab42f24fc45c9a172ac61a3489f910b0ed61e4c3c898872cfe53fc82b89491282250ca88910302de37ac17c9796ad37385ca894fed9282250c7f6969b10ba442c90c984320ca23d4c7f88770ed660644a384832b720124a2e82b3040a0e1ca978fe7070242ec25384ad09be02247029a7d07d203f290cd4b124322502c21d06510ba23d4c7f8fed2d3621dc3b59819128e120424196d9128a250ca2e95b9128254bc25384df095a56e41598943040a0e1c1c18fe7070242ec9a598429fdb23d442e95b931fe251c024906524521dac43b91f5230a517415996d9128a250c10283872a5e0e0c1c290bb094e12b427084df1fda250c42e88f531fe4194adc8947009247d491499c1070e1dac43c83e9278251744a1885d11ea63fc83295b9128e01248fa952f09be138425684a7230a0e1c85d82b3040a69f44a053c19fce5b7490c89409fdb3fb4adc8155234625027f6cfe712824d2cc21da7d2206107cc215a7d870a0e0c4a1934b34fa38147f694d6b383) (ReplayFast.packedGroup 6 0x543c837508b8f124b12774d9492b7a3ba2d36d523206152e64a18ba729713ba696c9674b4330e1cd0c58bd8d1a62f44249a2d0dae3ba2880da7110666982ce6d7650d1a484aa2bc41f103959d6b3a92dea03340644a25a15b42a507c9875a61927a56e44249661245269829dac8b9276a06ccb8d879328ad5ab64a096ad05ee67348808789128e0e043c7879134da32cc6f593813462625c845841d15a2251cb498ceb08364fbc695893f286a563c5a282f709ee31dc7278c632f863aac6f5912f00ba44cc7e5945d212a2e441de9281272e56f45ac874125b2652c5d38e112ed261148c55133a26657e4b7787411e861a4c43099df1fde38d4379947d2c4e5c7484b8f69306944ce7e58c6318ee517484a8b91174e38449ec973b329244cc5ac994aa2673b5c96c8ba718c631dca2e8b91308a640ca1e983b2265422e8458948ad5b67348808789128e0e043c7879134da4fbc34688b92d5a4e348da8940ad5b621cadf96ad013a250402e9352ad5b4fbc17b8947070222e434698872d5a24f4adf92ad26ca22e4346988712824fbc4a390cb09ee3c029b2c94100ba13dc4a38381040a2524ce793651e0205bc7f7808721a2694cbd69a1132a238d4b7d845122e23a2c9a5518bae76640cca4943d2d5260ec7df8ccd23164e52899d78d32623efc69d939522662f44bcf4f01929205bc22597aca197138426f83812b7e44bcb9282f7255a52dc86584f7040a3c04b5c82af1282582c9d1934b30ce072c12a59cda2021e244a3838134da4fbc10288a1112a67343e187b309ee0bdc71d90e922de67b44a0516f928e24fc23e804922de45c41e1876b05de027443b990b228567369f791010f12251c44a88a1070269b410299cd33da2502ce6c93f1d9611f498b9171103e1dacce6846308ce11a4cc8995f2e354406d3693ef22025c648809a6d27de6aec3e187b31daa6962d5dd89d1d9624fccf68940ae33251c1c09719128e0e043e187b309ee3b54a5b9abb08b645c2b8cd719127e67b44a057199d964c5c40d5101a2025c644a45101b4da44049f791f90d1a3ccc4a0893f2eca5364768841f05ee683aa6cc93f128e0e0402494d90902120c7bb893f28ba081473282ef339a39b4d078f5f104a01741f48417081a20c4d0296b91e6e054c12184df34cd3ddec0c88330802206a8fcd3ef040a0bdcd0791f9083e3ddc7a08ed11ebe251c1f183e70702403c8b8918505de39c401f967b1e6d47e61029a0f083e3ddc7688f5f128e0f8c1f3838106f244bc80791f91ce2251cc7f91851ede0124b958df9127d53664a3838122e24614ce694d8a01f56a48078948b41f683c1be83811ce6251cc4e8ed12e9621247c1893cae970e74ba551019bda4fbc3e087c30f7a1ecc7b084f705ee3b5488098891ce669d2d36da6d2e322522d36d3ef0f26252417c9a6d12920be427a87931bda1f0c3d98ed52e9654e4b998e691bee399ad36da6d1d9a3774cf98947063a3d7cb9988492dd224f2766cecd12924cccaeb902523b93b366ec832123bb251ccf9d89d07da0fd4a09809d33e5575e4a484f502da575ac7fd5a912920be47fd4e699ce639a2aadd58f12814fbe9f7955b21e663fcaad93ef23ba3b34b2390f32ac656e4aad93ef23ba3b34c2689470092591c200831d21e625249c98fe925525e54c9087f90ffa5d84b68993708260c0c3fd963724925c64afa9889289a0df4c1991052712453ccd380c52391558eab187910f1e205c7499a28aac7252427c83032b7261344a3804921e6558cb8c955502ce055491097751c9a5d9485e88a8b1ff24fc3469563117259343c7881731fe68a2aaac41306060c74a2684f908023cecaaa8089012e0fc48398e2901f96136adc984d0d2a3ccc87989410f12507449f94ab2b361a4ccd298a71292438c45b988d1f2a43cc3c4941d127e3864aef893c9f2b3e5427c894906065914d56816f2f5a4e6c6f49a0921d23e9c4a5539ba7360804af04ecdaab647748718ecd127e25249f79647253261343498695334a22dcd56955b304a5c64b5582f91bd637b46f3838129aa432c1f4970b3286252ab55d6ab071a4cd2b55c94905f2432c76852999292556cb8c9299128d609687987910f1e205c7499a289d9b43cc9f7955b2ac61e443c788171d9a68a2b23d3ef2b72591c151982505665aacc9b893f2c6e558a8eed1dd12854fbeaad8ecb127e67b44a0555baab62502c4ac9412ab7556cc4a893f0d1a4fbc3c8878f33b65e52aadd89533da24fac4ad035312a251a81ad5b9009225041598e0b2f2a5b44c9b9637103640d44a1955b21e63a4c95491df129246d4249816f06063f8cbcb95730ed61d849118f612b514e9e02482b303260c7c23e93a6ab4724fc15981532b4548a69fd85eb24653cce34682b3127d631e8da89429de720cc200964eaacf57e4ab35899856607a4c4c52b3acda4acac33c25730cd4e9649f81930566081482f93a51de643a49c6968124be2304c634f35ab720324cf9530d927e0acc0c9804908fa4c32798cf311e6a3cca942c0c71bbe4a12cf0c51d09326782922cddd248a251287ec20d21f9488e419882d2446251c4db9228a7e74fccadc579fa9325e7ab60d5b92d82486c2549892b14b1d04c52521da43a2512a65d4cb1275436686c893ea81f433ca0755d5abaa56e2988d3112b716806d0095b8a983)))) (q (q (ReplayFast.packedGroup 6 0x655c3a0808911725934b0388a922be1e3c7138e1b026238a4afc94ef2a765a7cbb657a5a70e499cb03915eb48313cc1ce9a40acc3250cb30904512815986b3097a5086610c4d005661927a56e404491a9127e1a346f58de9251e1eccb309957317a4fecbbf915ea1c7386c71490e2a3534fbc8d489472b72625402482b3080239ac49e89491de66254a4191a9128e56e420082b300923874b0289411e825044976946c9c3b625470e84f31de6205c40887910f1e46a44a395b929320acc2099483073a100471a8943012e512410294312c06137c86285ef2e893bce4a095b92352251cc4a82b300925044209839d2b72251c2008e6b1de668fc4a45895b12a5a04965964f348a51fcb40973d206a46a44a395b929320accc4a808900921e3c3c890fd24ae1d04afc8e35213e4934b1382fd128246f47a181532c6e0914cb28e272461589eadc91a92932251c15998950f1e1e44b40973d348a1e4c81a90fd0112495c71a96270e8257e484f871d0092250499c9a3133c2434c7fc91ad33aa090491883410692137c0969178a8ff6ac4d1f8948a4af50444a05a45b12a69148d49499128e56e41599895206a5a04b9e8ed50f224b2c20f881f1ed61f0c3c787931362593c92b808900921d04afc8e350e3a427c926947f09e62522a3fd86528fe48a42f48f69238a5a7c4a4912f29216916a088940a1fb1e443c790fd040a6912914c23b134a0912965d73d235252645c8925715a2518c95b95b9128e318cd499681232231dc9659035056662546758089009243e4a198deb1bd220cc41889f5245248ccaa18abd1c4e5cb49a18f6d1c420914d248d2b21d232cc9a893b52efa2d14ca48fcd25a63bc496c943d30764a74c4a96612822250294eccc71a7a3792b9ed1a929322e4492b8ad128c64adcadc894718c66a4cb40919118ee4b2c81a82b3312a0224a8180491bd637a434686930d2a2d147eb894116b23dac695994b349250d4a08976933665df4b9e9895128250443a08ad118ee33acadc808921f237ac6f499650b922af494e943d24e6576496c95cb106648a49199a611966473c70d8e29198e60ec20f954534363792ae5d89519d6593c6638d3d2b963792b9ed73d2c0a492441988311daa440418292331c3638a4aa25257a352495c4a44e999d325cf2d61c0c33585495e4a3904512815a068d48947312a24f4b4092570f863cfc4a45257a352495a79fc41d347d495e4a495b9056602244a38049127a495c40d96d5128140d68d48947129240d48d4938d12923cfc8768f4110c23dac4a395b9056662542798089009237ac6f498e5312a67dc4a058e5a04a639404a968124ae61fc20e95251036538c6ed95aab1cb2524181886123524e3479f8f6b21da251cadc82b3312a13cc42f80890092639410289430e82616493658e5a35256e44a3894910c24e3479f8f6b21da0accc4a84f3011201246f58de3314a639418198df251e5484cb294e320e6250ac72c949060621847b590ed312a13cc42f926d28222502839c3db012e41ca936d5b92bf217249368e1b026238a4a9d91cea4db48c4919909f1066227c40d4f3fab725264159989509e6022479f87911ebe107c936893d10920c0cd1f98e521ee3fbcbc194a8a4db251cadc949905661e447af841f1e7e62540448049012a5ba4b4092572a4a206c10881530f8649b28d4c9492352591441687892a123c8487694cf103a69c43e1841f347d3c868d48789116e4dd441696451e425cf28d4c949116e46a48798e931e423f3ca84878733b60c0c20995412e46387aa84c8b721e63c847499375128254248ef51a9a3520e744a484132bbe68fa70ece1d1c56438e1ce84f30606104c1e551a9ab7224f404a811f082a03148d489409e6b402479a8f36ae8b251ca4c82052e8a054c871894909ea3d5c1598089009237a49bf922f246654149d8812d025e0e9c8379ac50a363c2c2408e5523ea445c73e8ffa9de756e40448ef31bd637a4b3092292f5151261029448ad0356e402482b322ee100473550d3ac4e02246f58de900920acc1c283831ff2434c26f930f342a5a04a424ded8746376c6ef95b918ee393c4a391910092318c5c88de71bda5f0cb8396ad05de0e047bd9333174a45c4cd08407081234ecc2284812e4a32cc892990332614bb6adc878f0f220fdcafc954325da603a7bcd7c51ef249da9f8ccc72f8a4fc2aecd27322fd64c6a1e983b2c7a64c2a08c943040a13dca0856dfadbe470aa87d07f2dca3b5ad62dac52a1d5fcebf98946aa4f251c3c49526ac8b1f04c4e5035927a41144a05177a2ee017c4a05177a2ee32cca8182b30112047c81a945d2c8a556c5d28b9115a6518c95b9aa12bb21e3c4a187912bf21eccc4e8c771c9e318c0249257103e3faca3b8ceb012a424cb1a91892e5a516c84f939f26a225045ac88a5168a4a74b9d9435325a4c0cc65999b1fa259b48bf978d1a7a50e28bbc2b30112047cb22955b2bb21e3c4a187912bf21ecc0249257103e45dcb6291310d2625048e0805f012a462292bc833106245daaecc7b32e1269c441995d8ac8b4a3c77995d8b18f3f9c04483870702631c49e9645056640d40448049251e3bccb2792292bb259844a1820524ae129470258c7927a012415998c71de6593c9149660ad475a8c9e48fa0b32b24fc0aa9994ad2720b43c49456aa1f) (q (ReplayFast.packedGroup 6 0x547ca4c93110e82040c85796712b72100449f804901fa3d7418e8741020642bc8e59833129159c6209967123962054897894131123ccc8d25311863a24f420c80ff02024c44c8084df1c8d413eadc955b01920c7420093ef2906021c7a0951f0d1a413cb0889492f8e37e4adc955b0192547c9f794830d1a58440438401209e5f1c9239a051e82252445c8ddf1bae377479a94990f1e1e44b1b8e352bd219744a0893d2c9247cc02f8ea722ca0404d234df99bf26224c198fc0a6230c7420c931102460ddc28d94d6aab74fbcadc955b2dd224f2aadd51f2ab624fc4a488b90d1a4fbcadc80871bba375ca4c995731c64fbcaad893f0d1a547c7a088b929321e4c3c787912c6e57a4afc90ed0cba4224b24894122163d8cb6e58e39ebe4dd47de9889083e2124b2498e31fde13cc18196f71c466a2c7c48dff22bd5b764a484f326d65b74bd6555ba7de56e47a080492ab624f4b0a8e970f1e3a7c7af8833083e212499f8e131c2e544c4a44e97ac2a2af49f7945d1722556c5689463256e547c49e87412b720acc0438d2b009233ac7a08ddd1bae464463b94991ec23a5cb1b8f3931123d7cb24841f1092331c7f791c31bba4fbc6eb893d1fde3d0474b8f61157a547c3a095b91a56012463b949929ee679c8689285174a3d74659894928ba24f4424841f2c6e6224b248f3915a20c0c7c4912f1bfe5cac8e58ebf30624f7c5c89463256e6a842798cc7311259248c895b91a7a388c7de8e37168a22dc8c78c6333662d649f951c397a2470c4a484f30606544cb7b8f892e663d74918912f1bfe2e94659972b2396625c75f86a930624f7c5a29aa11f964d4495d93d9226a34f4ba84e979e823d84a8f893d0e824fbcadc82b3010e084c0248ddd1bae3a5cc9e86d71c6a427ccf38fef250a3d744a484f3239e668489791cb1e9a5a42cd0c949060666847c451cf929213cc6eb95b91bba3fbc9428f5d127a1d040438213239e5a447a6cf4d27f639244a05615aa3e556c49e87412b724fbc7a08ddd1bae20c47f78e9f1ec225241819a8b1d2e1b5c71a871d250a17a47ae9671239644bccd08f88b5173d0449e88311d3e3d846eb8ddd27de3fbca8f87412c6e3ce4d4598892c2a59248978f889d3f3a7c74c56159bae56e4b9585f30bce58548e58f5d2509556eadc96e927dd4a7e999929eaa3f25044a494992a3e3f9caad89432dca015c24983031fc654fcadf551fa7de51744a182052b7209640b1894909ea124ca8f9203339e5eb4181809d204a624c2268453255a601a799d5b90d1a3ccc49f97653329556e18e89492ab60e1c4a0805709260c0c7dc555b92864fbc4a484f52b720814b56955b2dca42ecc52816724063d744a089492e4e461cbd756e5a93256e4b568f3a9daf3b5cb72999ca9334fbca4c8948aa6b2d0ca9a893f1faa6ae455e9699209d5266a4c9645128e1da48d4893f11721a34adc8fc7105a1e248aa953d26ea37bc7b7841f2822212449e955b018a5fcccf85411873a68fabf9d957128559164a391a9127e1a34b22882d0f125fcaa4cd49928222502a4cd1a9127e526434696612b72655c87b80892b9a20cc4188deb041a0a34bea96c72d46526c71484a32b0d37ae8d48b432a6a24fc6f5949917224adcae68831157a3f54d2495b9105a318cd4989f52322402c67595031a5643e45e88f3f317a4d44569955b2d8631dc7bf8ba52e7650f47ee927322fe5d5496c98b72f425e347df9395196659b2ae6d1a9127e37aca4c868d2cc256e4cab90f7011257348d4893f1bd6526434696612b72655c87b8089051a37a420f881f2dc21ecc396915f09e60c0c93356e1a35224fc34695b91ebe1e3c3c895f90e3a25043a096e09bd35984141828d1bd6526487b8de91bc668fcb2798bf128157368278f3f2d461eccd38964f2b9a207c3c98791127a57e420f8941023e030402f96a7213e124cc159869229e462471797d0a01746a449f8deb0d1a5984adc99571172378c6a6981320160a34141828b0a3a144c9498fa10e5a20c48758fa334162504846964d310e581c32e907d06da0d9c1b88f6b2ae9402eb109adf1bd646a449f868d2c2a1cbc390900b235224fc45c868d0e86470436c86d72c6e22ac7958f5ea017402c8068f3fa35224fca4c966121ee68fc79f8ed5127a1e3c3c89566a01b1ecc806881e9bd7520c6f5894321aa56e48d4893f1bd6250c3469957082637acb308943137a56e48719a3ea1ab46a4827893ea1c70fdcb514debab72556c8d4893f040a56e4044966107ee13d420094830d1a37ac6f198a52386438c86a5661acc213cc8d4893f11721a346f58de3040a499449e98a512825044c3c816f238268b4cf79ab2a4cb598412d8205012e13cc9328940acc359848228940acc346a449f9661348252645c88ceb198e2d0ca9a8ba52572250c27995031a5643e4a1995b915a23f2c7ec902b18ee464418193d9196666cc96196c32b7a4b64bd2977f2e5a413cb8b8abd1fba5d5469e98baaf4b46a449f893d19661a34adc995701125e948d48b4315a23f2c49f949917224f6449e91910e82600463b8ceb198e540c695868d21f237a46f187c3313a5df4631994927e23efc71391a9127e526434695b932ae1d04c00938d095e581cb634e279c4e34f46f2975730764b7ca1e8fa332061cb47c34e27a35224fc34695b9127a) (ReplayFast.packedGroup 6 0x46446598d2b18ee6a249b5929f312e5f148688ba51dd25d44631946520aa2af2774cd2b290633aca98973b1dd1673e4a099cf1fde252427983032db2124c45c82a3041a520ca2e8f4930ca387c044924d281e56c491494ef083e103c73398751e8a43a43b58e5910ee220ca449a13110e21847a794c90f821724a35874922c56b7e5e9948328ba2e447b88b592a9e2b44c589a4926a24aecb6a8d3d129246444a292930a4a32cc695894119d64634424928f33a22af4631953135be43e4a8192e131ee5c5c6f18c7732616b7ea41945d17223dc45e98b592a9e2b44c5892bb34924d444a292930a4a5b5442499d118c654c49478abd231a34f44a4941f232232cc6958ceb35be2d6456898b11282252424989452b725a645e9948328ba2e449949465328a4a9c5d28b4315ce2b94162816f09ea5adc0c78049225240649fd80e734fe4382d6fcc7732622504249936b312d378ea418de310921eccd6f96213026207c798968b105e5e22aa7d6d51a7a25149498525283e4644adc82a319665a645e98d2b1ee22d644a0948328ba2e4467590b30186553c5a1953534924aec9a893b3231a1eccca28849251e4ca4ce896a52c96318c818922d2d814ece4a493b31282017c24995b92b6e517485c841d35865c0418199c934055b56a0f8941127a416c4a45031928a56e4106894120622524b6a97b0a83f2f4ca41945d17223dc45ac89452d3208344a0941f356a6ae4d24935125760c6c3c992930a4a56e4adb91910546144c28e8cb31a5633acd36893d15a2252469e99cf2e0246f47f7940f1e8243440438ba525065ec49e1948328ba2e447b89a4926a24644adc8d2b16b2250467595bb27d21a443448e9f2e7e20cc4188c63157a52c4a1b8c771df6519476553c3a78640bc49f9acb1bc256b4024964b33160cf419d8c6301fa5754b605283929213cc18189410926520c9c692831ebe3b544248fe32a71662e4a095b9127e012492f81cf0392662c18d95b70a2612d425f940f265e612c49f89b70f262504a418f5f1daa0dd4a3d81cd1cf61204c374de1927e01244a095b705460834a418de1204a3fbc04398b5261e101c207933f01fa4a3c73c9422a83f0c6c4a295b91282673c8675293ab722514106894129ea032c06389492666452aa65c03d0082554ace5c94708fa67b486c8947063e672aa58cd4d1a9e52c4ac994cb2526507caea522d9a9e21bc9164df39be61da482f84e12b7224fc15993a52426103c9fc54bda97a41fad2fd503198e520c6759a5f2ae2649cb3a50d9927e4cbc86c56a9ae762e44bb49329297a5aa29e9c48d2b725ba402f841d236e4f4c17e8372b4db251410696e934d96b2e5ac98b1127e2d14d6553fb80924fec9075463a8c64adcd249aa1330a3db2b60cc7732615c064a4849309e60c0cb80816509825b02765d7c53261520ea4189451d963ccad65c94116b250d4d654ecb9282520c4a28ecb33da24fa799d3ef1e66251c3c488b71292549c7de95272b723ccc4a388b70f123d6c7b782b302aa65fcce681e5128165fe9f795271e66251c45b8789129265fc71b96492e013ef649f868d1f7a65fcb249700aa4f3ccc4a388b70f12252441687692a4e52649ba8e9522aa627c49f96492bbe24f44a095b9289e67a402f913924c60dd2aefd3ef1e66251c41688b726ea25243c486951c6e3a54c4f95272932577cd5889412c922524279944f06063b541ba80571c454dd6adc8f33128e22dc3c48f5b1ede4dd44a4952727de52646f78f6b083e62748198849289e0c0c279839d077e3d744a097af0926673c9c0894306ea690c1fa941333260fcc3a0912f1e82084c043993923965cdc8575033928225242498f33128e549c3c488b726ea37bc7b5893d20663d04c4e991d27dd40ce20f88b726ea5264819830500be53c2799cf3312814a7e4a49333339e4dac7f79701253e3cea799c9491e663d5c346955b27de52647a18fbd1daa5c04d444f438f221e3c7a18f331eae556c827951f27de5264adc90450e82559cc0095b7237a4ccc17f936b1fde6784b839acd255a62d479d82830516144c0b29a0d20954116822893c9e874fbc799951f1eae556c7a19ab30f1e1e44b1b90df0d1a56e4cab8f431ed657e4a4c87412ace3a34a4e85c9213e5c7c9ab81513432677cbc794373509437e822893cb56705ac9f78f5711721a34d594f33a7de413cce790249eaf556c827951f29323d5c34986951e66437c49f93ef33ee252286fd0253432437c7364f57927e4fbc7ab99f712913d5e9f7945d2b7234ac7b88b911fae692449f9435168a2d64aad904f293240947ab93ef2b7224fc02482b32ab605549988eef0f2256a4b804eef927e413cadc82b3332a3bbc7a29a812ab6547c71a95f9127a017cadc893f0566665499c914f316605944a44f579fce68647ab8de7250e625c9a4878922e2606424084830802101c67596ad174a4f64a5b95bf2e4a107402e912515a23cdccd9994b1bd94d269f7904f2ab640949438f5f204a56e49a498e720123cdcad4923a9cdb52647f3955b2b7d437e897805d00be437c79b528785de4a1c7364f57a6d63ceabc7d5b9080220cc40f5a19883e6864bc7555b9292124c4a0504fa09e25042498948a09f413c49f95b92ab610049f7945d010e012406482b301fa3d5c6ef8dd71bba3cd47ae831d0426))) (q (ReplayFast.packedGroup 6 0x3de4c428b9103fe2f4c66391b509f2563c1819879271a34acc31965f243a56d44a38e4f174e43fc5688abd1fc6518cc4b8e6326a25df2887d5d9083e25240b793ef128a0b149378f7903fe443c4249863128e46d427c97ad06063f8c9c6965f307d443eadc8945127a030c88752a9a552443eadc95d9221e2512937d5b92bb24fbc4a280cf1ef22504887c2c5221e49bab4bd3ef128a5a5c8799399128143ce4a095b92bb243cc74993ef128a58ac70582a32982477cadc8e0b27de251406780c72552433cb5089471fce409482452a9ab723de49f78945019e20627bcce0b1ef2252424989409ef357643c489470f264fbc4a281ff1ef25a5c954943d26d60e1c1c08fe72176025cd57536babb256e49f789452c565a5c7bc8947054625049b594c129d25fbc063845f250e45c2954d5d92d2e3de43c4894727de2514954838707025fbc4a052a9abb24fbc4a28793255207fcadf9963244e2502cb1d5d92b724fbc4a287930f1234acb4b8ba71ef232cc63b8c63128e07fc5e98941058a4daccb1805f1cc2625ca908ceb157a4ad49a8973b23222d64a32543d928a4e644a05191ab72251c8c88c771c9e318ca1e8d3d24e55fbeaec81ff058a5fbaaecd697128549ce93995d930764b64bc68fbf255d3de627c89489cc7398c7bc53ef9cc64fba913ce63244d443e731910ea3bf398c8ef562b9cc658aac31ce6330c54abe73192aea553398c95456a19cc65a82b4bce632d2d597e731965eab6b398cada894a9c17398c70550f39cc643ca749ce931cc7398cac48789128d562673187890f265624adc89412526520c79999ed127e1234a4b917733955626a41929312823ccccf6893f2b12525c3d9893d251e64a449d931705666654c634e63a5262504a418f33091a525c7319483292e1074b7a893c9cc75bd449e805f1cc669c4a4192931e66525cb7a893d128267b43d997091276568c8d05a71928e20b4d385497a92e3b549498f33326651747eb9457128224fcadc847d063e1234a5b90d921ee68fc4a45457a92e520c9498f333266251c416945708de6ac4d2c54979fae56e449f949700924a4c7998941032611f48a199330a1e1464c0887930a4a271424687911142229444a878f22162524181905b255a24f4d098e352df2250aa4bc789128d3f5e9498f3333da2502c99d5b925263ccc4a0945d172264cc5e899ed2b1224fc7eb9497128e20b48389acb29722b44a3896e927a643348d78153116e696c5d29899279a578a838d497128e1da4a41882d2b724a4c4a08f3333da24fc159958920e222dc3c496931ede48e49c394712dd24f4c866821102a65f0499195f732be455c90981c908f6118426f92352b024804b045387a92e251c41687890ed222dc9498f3335624e1ca1a971b21d249444a45435a90633aca2e894125263ccccf6893f286a32ccc998bd11fae525c630893d18ee2e447b89a4926a22d645a28ad132965aa47df89470f1220b440d87bd0f823d84d588d2b257654c4ccd950f25b222dc9e695b90ed241c47b782b32b12484cc4c8df3237207acc098943174a11ec22e95a50e8260c4c22906f2dbe5d5427384f309de2af47e899411a7650349595497a526250479999ed127e5624a4b8948b2674a4c7999933087210dc4a081a729ee67b449f91b72b7249349498f3312820a8ca7b931f326608340d3829b25262504a418f3333da24fc24688b72d2611b422e908b24be586486c51b7a36e3cdca6595faa63f4a4cadc94f71e6625044a3931f25263cccadc8947300664cc21c8941041a0a8c0d394f705360b348668fef249a607ccf6893f261a101c9d3593392824a4c79999332b72452c4a0878925263ccc0d394f71bae37648db99ed116e57ec962893ea2972504106914ab26764cc4a352939282251410692932aa6653429281a729ea4914065894112924ccc8a5515792824e348a5594da526251ca41882d0f12554c4a0881b0f7a1f04ca689470ed2455c9f4594d927e65345e98b5928ba2e445a29acb32964a4caa99ab9128a5a64a41945d17225da46308c77287a251c3c4882d10361ecc6638bd31ee269249a8973b279e6a647e995311a5633ac659913d2d5252f47df8f651a7a3794cee927930754a4e695948319d62f4ca2e8b911ee2251494985252b726ae4d2493512576507c4a0893f21662b44d65964b232224f4d408abd18ee65a4659963d1dae4b649478cc716b22d14ca59699129234f4b808de534be61e4c5c9840b50325044a292932b72507c49f90b315a224f4d408b450a2614745e9945d1722252424992a1325a2b9c57298ab322e4ff409c907505f24504baa921b29f266c2950cd3d12922f4ca41945d17223dc44a292930a4a56e4d5c9a4926a24aeca0f8941127e42cc5689acb2c9624f4024818f35024644289851d196634ac95099493162463442499d118c63f44d158d4d1a9e1154ac99a152db2378c90758b19a56520c6758bd328ba2e447b8894525261494adc9ab934924d4495d941f128224fc8598ad13596592c8c892a11966652476b92d91a7a331c6f28c7730816ae64a2820d2d322d644a09ab931626ad40618ad0a83f507c4a292932b722504adb85130a3a5b54aa79adf198e673cb80d293290651744a0970117a62e447b88b5915a262c4d249351257625242498d3d283e251429295b92b6e) (q (ReplayFast.packedGroup 1 0x3de495495b92bb225249f78945083e443c9378849127a030ca9498c12a46397cb53526fabb256e469e894927de25141628c7724de33acb4b8e0b1966) (ReplayFast.packedGroup 0 0x4a093ef1c16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400086008204000000040000400000000000010009080000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400086008204000000040000400000000000010009080000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400086008204000000040000400000000000010009080000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 79, 84, 87, 100, 154, 174, 206, 213, 219, 229, 230, 235, 250] 0x400086008204000000040000400000000000010009080000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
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
    exact (j7.mp hpred)
