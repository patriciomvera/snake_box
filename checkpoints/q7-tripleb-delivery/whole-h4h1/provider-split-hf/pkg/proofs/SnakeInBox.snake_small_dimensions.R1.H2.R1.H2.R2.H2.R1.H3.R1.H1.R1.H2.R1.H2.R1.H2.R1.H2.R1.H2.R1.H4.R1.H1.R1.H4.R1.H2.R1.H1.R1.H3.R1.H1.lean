import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f62ec5989b)) (.fork (leaf 0xfe17c2781f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e234467891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be27c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b434865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ea1d439835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x20238460881)) (.fork (leaf 0x15e29c4782f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15224444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a22c448889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622b45288d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61b435863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021fc3785f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2e45a835) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1cc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc54839) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e234466851)) (.fork (leaf 0xee1cc31833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d232463889)) (.fork (leaf 0xf21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x10c17b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19631c61883)) (.fork (leaf 0xda19422825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16e27c4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x5d03a)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc2782f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da39471865)) (.fork (leaf 0x15623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d633c6584b)) (.fork (leaf 0xd618c2582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15629c51883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1e639c728e3)) (.fork (leaf 0x20220430841) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2d452835) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43b839) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1622b448831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c2344678cd)) (.fork (leaf 0x108a0f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722c454889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a473867)) (.fork (leaf 0x19e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722d44c839) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f821) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c638a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233464851)) (.fork (leaf 0x1e61d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1101c7)) (.fork (leaf 0xe21a433849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e25c4781f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045e8b1)) (.fork (leaf 0xd219422825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d432835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x124818))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1922a444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a625c49883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x129822))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x110a1f)) (.fork (leaf 0x15a2944682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc35863) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x2022043c871) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722d44a835) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xee1bc34867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc48831) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1d239c718a7)) (.fork (leaf 0x10f18d) (leaf 0x134838))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1da394568a5)) (.fork (leaf 0x1822e45a899) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224446889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec39863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10914b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d234464889)) (.fork (leaf 0xf61bc3686b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x130830))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2cc52895) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc2b837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x72064)) (.fork (leaf 0x1622bc56891) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12589a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1b432863) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d6394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x20230440841)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be2844f89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1021e434839) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c437851) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61d439863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce33c63847)) (.fork (leaf 0xd219c32829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e26c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xea1541a815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045f8b1)) (.fork (leaf 0xda1a432825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c63897)) (.fork (leaf 0xf21d432835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x85)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b43282d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x15226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c728a9)) (.fork (leaf 0x13625449883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10f1d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61b43584b) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4c821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846e8d1)) (.fork (leaf 0x2022043f871) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722844c889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c457891) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc4c839) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c32863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224447889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62bc5582b) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021f43d86d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1d432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x110197) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0x12c828))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6704e)) (.fork (leaf 0x1622bc568a9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3a472865)) (.fork (leaf 0x15626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219431845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc78881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da344668cb)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c62ac51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ce394718a3)) (.fork (leaf 0x14622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1722d41c835)) (.fork (leaf 0x1ea2f45a835) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4d897) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43a859) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x15222414809)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c43786d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a473867)) (.fork (leaf 0x15e27c4788b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842c851) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee39c63867)) (.fork (leaf 0x11018f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c234466851)) (.fork (leaf 0xf61dc39833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a232463889)) (.fork (leaf 0xe21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10e1dd)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1b432845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee35c69857)) (.fork (leaf 0xea1942a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5602c)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2b452825) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13623445883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31823) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a626c49883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21d439865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x20220438861) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2d452895) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17627c4d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43b869) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x1622b454831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12689c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722d454839) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16228448889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61b435863) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c678af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x15a29416825)) (.fork (leaf 0x17a2e45a895) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22644b889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc56831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de37c6784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822e45b839) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19431845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239464869)) (.fork (leaf 0x13e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023f460881)) (.fork (leaf 0x1de2fc578a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xbe15c27847)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c436869) (leaf 0x12781e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15e27c4780f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec5589b)) (.fork (leaf 0x10aa13) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce38c53867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219c32849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1101d9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045f8b9)) (.fork (leaf 0xda1a432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d432855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3746688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c718c3)) (.fork (leaf 0x19224444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f63cc7587b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846f8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xde19c17827)) (.fork (leaf 0x1722d452895) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646b899)) (.fork (leaf 0xee1cc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc54831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b899) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224447889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233448851)) (.fork (leaf 0x1e61dc39863) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d62bc5588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de3ac738af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43d875) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1b432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3ac6586b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x6604c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ca38c62865)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a899) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2644a893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7e881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c629c51883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ce394718c3)) (.fork (leaf 0x12622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2d44a835) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x10f19b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e43a869) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1322240c809)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x10a16f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842e859) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c53867)) (.fork (leaf 0x10d18f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c234466891)) (.fork (leaf 0xf61dc39863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19231c62889)) (.fork (leaf 0xf21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca1a432845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1d42a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10a16d) (leaf 0x124898))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x11e23445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xea1cc32863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c31843) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23a473869)) (.fork (leaf 0x16626c49883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea35469855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2f45688d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d63346584b)) (.fork (leaf 0xf61bc3582b) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c48821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x202384688a1)) (.fork (leaf 0x2022043c841) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2e45a835) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1a433847) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23646b899)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12620c09803)) (.fork (leaf 0x1822c4568a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac32863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224446889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d236464889)) (.fork (leaf 0x1d61bc3686b) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xda19416825)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c634c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1722644b889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x79072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b899) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xca18c22825) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023f478881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da374688cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x123896))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d6394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xea1942a845)) (.fork (leaf 0x17e2dc53897) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c23827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be2844f897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e42c839) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842f851) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023045e8b9)) (.fork (leaf 0xea1a432825) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d42a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d639c71863)) (.fork (leaf 0x19226444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10e1bd)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c72869)) (.fork (leaf 0x13625c49883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ea1b)) (.fork (leaf 0x17a2b45282d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac3184b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023846c8d1)) (.fork (leaf 0x2022043f841) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722d452835) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1a433863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c457891) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1d239c718c7)) (.fork (leaf 0x10e18d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b839) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431843) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec59893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13225c4a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12581a))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19626c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a839) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda19431845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa25449815) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc70881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x18622c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e434859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x19222424809)) (.fork (leaf 0x10e1b1) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c437869) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x12223c46889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1e234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b232463889)) (.fork (leaf 0x1d21c434865) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x10f1dd)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d436865) (leaf 0xb956b236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ea1d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5702e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a473869)) (.fork (leaf 0x1a62cc49883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21d439855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844f821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d639c728e3)) (.fork (leaf 0x20220438841) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x720dc1a833)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43b859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x18620c21803)) (.fork (leaf 0x1822c456831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c668c9)) (.fork (leaf 0x10616f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f22e45a899) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619431823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a228448889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xea1941a825)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19a324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422644a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc33857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4578a9) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca19431825) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239454869)) (.fork (leaf 0x16e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b435865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x13224444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xde19c27847)) (.fork (leaf 0x16e29c4b837) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21a433865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xde13c1780f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x1021c436851) (leaf 0x12789e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee39c71867)) (.fork (leaf 0x19e27c4780f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2284532432b8f1a2d6a194c24d0af905b60b686cd16b10c9e2918b5a864b227c43188c686472d54105830d10ee23a2190cb4f030613540f6431f96061f0218ec6df04090c6e5a786dd0e8d0c6610986bf0dfe1ada18bc39d0732081a0f8c1f1169d0c464728c1111d10c3e4e489cb04090c3647a88ef04150c2e5aa88b106132a44470430795fe2d6a182cb530bbe23d44654303882a14aa180c95b0601075e0eb893d0603257c10542ff8dba272c35b42fd8242048c10342fb8ac6147a17cc9151232081217bc8e716a9075e5ab893903ae24f217acfef1ffd095e12b8e4a85e7095c72442f184ae391a177c2571c8904360868d6085db04346af42e9821a3572173c10d1ab50b8e0868d5884a7094c6a942e184a6354216fc2531a9d0b6e1298d4c85b3094c6a5425584aa34d216bc2551a650b5612a8d3085a7095469742cd84aa34b2161c27119a50b061388cd0857f09c466742bd84e2333215cc25f1961099e1338ca0856f099c64f426984d2324a145c26919210966641828b04b231d215ac28b18e10ace5a4860885632d142f242af95fe0ab64418a10854f0fac1e142a1969e1d445ef874e853f1b5c3a742978eaa1b1439a428d8d4e1aa45b3427796b221ac51189dc84db21ac511889c80c301840fc4265822e2d2a131ce5d1cbe096e4428b5484af38fc0008e4083db07b45a7402d9696044c016811884ab34a41098d2a84a7351c3718d4884a334dc5ce8d38821b355410b8d5681f733f407d8cfe8017002c6878cfd19fe0944005826f04e2343c0868cc319a633940058d1119da33da128ccd7172a3362086ccff19fa32e45c58cba80170a34086827119aa09bc663826d196e099c653825504a6095c12d826304a2002c7fe8ffb186d002e0058c4484a30944629426384c6317212dc25b18d5095e12b8c7a84a7094c645425584ca3262086c27104de097c133826919d233ac66b8cd919a6330c6628cb9197632cc6508c93021a096412a8c7318ea31bc631810718c104366418c7d18fe043413b428d99da33ea145c28b18be0834630428b84aa318a13bc67f169509c66648215199509be12f826d1969097e137827104be096412a8c85190e31fc6398c7518de318c0828c6084e309a464a426f84ce328a136c26d04d2099464b426d84ce3292134cc8d0006323a133cc9b041e3272132c25304be3222129c25704a631e212bc25b04ae31a212dc26304b6316a131c26304ca3fec7fc8c3484cb002c621426384a2314212fc25304b231da129c25704a6319a12bc25b04ae316212dc25b04be3fe47fb8c3284bf002c620425b84a2313a12cc25304aa3192129c25704a6315a12bc25704b23fdc7fa8c3084b3002c61f425784a2313212ac25318aa095412b8ff31fe230b212bc00b187509561288c4884a7094c12a8ff51fe630ba12ac00b1879094e6258251968e311a005cb43187100260048bd90015093e0048bd7001509360048bd50015091e0048bd30015086e0048bc90015001e0048bb9001500160028b77000d085e0028b75000d08560028b73000d000e0028b71000d00060008b6f0005084e0008b6d0005083e0008b6b000508360008b690005082e5a48b4516c5081e5a38b4316c108165a28b4916bd07e65a18b4716b907ae0058b3d001107a60058b390011079e0058b37001107960058b350011078e0058b330011077e44d800683bb226400341db912e001a0ebc895000d074e448800683a3223c00341bb9116001a0dcc857000506d642780028367212c00541b18dea001a0cdc6f3000d06663788006832f1bbc00341958dda001a0c9c6eb000d06463748006831f1b9c003418d8dca001a0c5c6b3000506263588002830f19a400341858cce001a0b9c665000d05c6331800682df198400341598cbe001a0a8c65d000d053e32d8006829b1964003414b8cae001a0a4c62d0005051e3138002828b189400141438c3e001a0a0c61d000d04fe30d800682631864003412f8c2e001a096c615000d04ae309800682231844003410f8c1e001a085c5d5000504262e78002820f173400141058b96000a081c0070b920012080c0070b8e001207fc0070b8a001207ec0070b86001206dc0070b82001206cc0070b7e001206bc0030b7a000206ac0030b76000205dc0030b72000205cc0030b6e000205bc0030b6a000205ac0030b660002059c0090b62002a058c0090b5e002a057c0090b5a002a056c0090b56002a055c0090b52002a054c0090b4e002a053c0090b4a002a052c59f0011028e27c80088127101c004408f860a0012046c2ff0009022e17e800481070bdc002407785860002038c2bf000101be15e800080db066c002406983320012033c195000901960c8800480c705440004061829e000202fc0bb0009017605c800480b702dc0024059816a001202bc0b300090156058800480a702bc0024051815a0012027c0ab0009012e05480048093019c002404780ca0012021c0610009010602f8004807b0174002402f80b60012016c059000900ae0178000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x33b4678826919ae031466c444d9e061134782458796a2201c5fc880a838307045a640cf96b62c043c684c8819b033c06681f882f32d3c0bc81fb03ed15f66cc875d1b350cde19b8b588af7107c0fc411982322d2a2bccb4f0eaa0a7a2bbc97312f62d9a2baca930ae729a460b8a608a17142c64042bf857e341a1afc35f1f8515c61af8fc08adf0afc68444fb89f632b2278c4f1197915b65ab886f131224e22b5c749169d15a64648b528aa72d5c1ed8b5310de25022a7cf9d152a3e7a2a4cde90fae37aa2a0cf0312c23c1229ecde90fba37aa29ac02d040d14be3b482210416001410345279c4a09c471145259bee37a45db8dea8a273acc47b8eb48a1b25d45b344ed814202743e043b387862e441e640eb81da2e3c075439b906e2012026c04d0bfe2d2a1cbc30d09da082a0fac1f5169d0e2656b8ad316cd0c7e54c848b14c10b06327831e85731bfc383820485572c9c2f3427196a209c4155883b169d09c641f8b4a84df193c349425f87662d6a12acb4f0dc21162129cb4d021a0a440e04251806a07020b6c7170e3208120b5c20d0bb10476389870b040904360b5816d169903ee1c48eee81f32d2c1328b89023903461cd839716c9002e128850d021a094c1338d4504aa0b0415c800b04be09bc1388d251a26349c66b8ced01f2335c68980d1195103e66588cc501f6336466b8d151a2632e465d80f90cea2d2a07dccd3198233446738cf701f6342a15cc2b919c233b467a42c199da0b0467b8d0d0016349a286c4f91add09466c18d810a1a35c41288d728a1b099c6a082e105da0b5e27c8d6c84cf0b5c28682bf1a1a099c1608cf88a1b348c15f8d0719fa33fc6908d15172e344a15fc26719da33d2134c25919b9099e12c82b919c5096615f850d0a26099c134850b04b1144e27d8cae8a1b13c465f450b96aa142c5a58c7d0bfe31fa285cc7d009a31fa284ce31000e38ca282ce6b000a39b2280ce7916a62d544528e7a89ff13fc5a58f3307fe3cc227fcf31079e3cca25fcf9308ca3e521afc35f1f7e126c7de435f96b20d7c7df84bf1f790d7e1af8b5a89fb3f7c1278fe085873f9c0048fe885830ae467382c309e209bc66142b9858213f427d82b889fb13c466044fb9952022465544f99ac62d4438d8d6489ef1b8441887c889eb05ec0fd81f489e737a41448dea89e332e40508cba86671b84418833289df085410344ed90d2233a275c987130a2d9a274c4bf155614a2273c7d30fa20c32271c8f909c513965348c1914c5123e7bb848f1ef1138e47f820a89bf29e453344dd914229dc53344db9696190c34a81730f8d135e5aa8b4f15320c6c26d887f09ad136e24588e089af0c6c10244d396b2277460689de89a324dc5ab422384462d92267cb4f08b206343a544cb9e063c14204897d16ad13265ad8ac3183a2b2a25fc53d096b126c5ac44ad8a4a2d6a255cb5b15fe270456140838716020c1c744a9937226ec102449d91422d4a24dcadd0a822d6a24cc225044e07e2249cb4d03462d340b181fb038d12461138072891722b4457820488ab030c5a5404d88aa01345a7448996b2130420e845a890f120c242820688f310c421781f888eb12f42618b6488e70f3c5a544719212244c105414d96961a5c0a6869288df24e45ab446d8a72106c295446b93b22d6213ac275040d11a604380ec88cf3ddc5138f78843f25e44bf820a8147000c10f80a300d509061208b81048911965408b5288bf059419d44598e8e2d3a22bcb59090a059423044558c022d521adc56306b50d7e7de8fbf06be2b845ab445196a220cc3c6880a889b25bc4b4820a88971f8c5b3444586822b0a220c9c51386081221fcd9f1b6909e66f482791bd510f632187c688732f7434e411b82362d2a21bc94116ad10d64418a9d067110ce20a83be869f21043248793069d10ae43f83388833124c5b2441196021b643e087c90c9206c42084417969e07dc5d181f088232c04187840f942a304450c440d8d821ada205cfa7048e3ea20efc15103bd1026781839f1e09101e7bb8f79146228cc1054405841621a44a0411796962e1c08b44038df6299a050c0a10ca22d2a200ced51dd50d8e37d8a9911420d8a1fdcf3d04363cfa1fcca9914d90f867e483e087ef21bc5ac43f1935e148c29d8b5887df109428f43ed883614821f3c87904150d5e1ab8fd287c30d5c7e8437b86f62d5a1e8ca21143e2d9a1e7c99f16a90f0657c8af116cd0efe29c8528876714a45d8851e85a30b441d943bb8fa21f2a1dacb1d15f220f459843b390e62d621d8ca131852285a1d5c5390a450e8e29f8395845214921bfc41b16b10df629f8524869b2c2c1a6437b86d62eec1b64379953229921b2c7570e9d0d8e5338c2b14c90d867bb84871ef10d7e7de854f1f7d0d764758bdf11d10d6e114852a86b32d4c4638c1511890d5e7e6824d1f9d0d563708a1086a729fc450870314c90d463cb879504090d3e580834d8dc21f021a0c92106810d2e58d8b3086932024603880e868f1e4c3c88204868b162c532870316a10d0e4e082ae8683247c10241f783ee2d3a19fc74717e61d2219ec8f111e62d9a192c32516a50cee22f8bbb08c10cd65ad82290669077e0ef820a86732d544718c1511c10cde4378ad913b1075e0eb8b56866b14ec29343338f1a2c043e0433194fe1bec197ca99065b) (ReplayFast.packedGroup 6 0x2d6c29f822d09590e8e1d18b5a8d9f08c411781f88d9b2d6c29d822b0a411b06148807901d91afe16582c48d7b20b440985ec8d6f07ec0ff83168d6b06942b7429d853a17b2359c17d0b9d1ac60df8ba503811abe0fd81ff040d181e043836689cb1c0c53f84e4813b027403c8606852b0a5422846ad969a0a440ad81c08d5319b42ce43dd87ba26245ab46a786260c540fc469d937a26fc102469b867a1f641864699937a1a5e43e85fe8d2b21c45a946939e1e3c442048ef71db23b8a348cb510df2205c2d3468b850e08f2344c0f5170603ba341c08101e119de7ac8f6c8ce73d647b442ef9e9a3ca417746719e0e3c62335cedf1df119a676f8ef28ccf3ae476646659d1a3a8a16fce8d1d510af615e82de8cc737bc70146619bde382232fc4fd1bb119766e28dd88cb737146ef44f989f236d2166c2cd1b2118366bb8d908a5f0b346c545099aee362a282c5010a1237c2280c4fd0a0a376a27ec4fd0a02371a27ec4f909fa36da27cc2e309f23682171c2cd05c63632166c2d9059a35e227dc763043214ba25fcb510e1a20dc337880488172ca430642b5964e263212cc2591a060ad427d8d1a85b3096416c84bf1a090d7e205835e8c2b102c30a450b8a16185232ccf751f09195e7b98f848cab3dd47c146539ee63e0a328cf531ec919067a98f628c773c8417946379e023c52319ceff1e2918c67808f128c5f3bfc789462d9daa3bb2315ceaf1d8918a67588ec48c4f3ac4763462584c63a6212bce0f04ad188e70882568c43379c6fd461f9bca37ea30ecde71bf9186e6de8dd08017002c6d64619801636aa12cc61904b2337a30cccdb19e50b0e7eb82c285db3f5416142e19fae3f6a16bcfd51fb503160628d94856f03146c9400b818a002c6cb4267856e35ea062c61905ae0bb417080c504ce350a30cc2b71afd185e15b8d7c85873f6416143579f960d5a1afcfbb06bd18567dc835e8ae33edc2b845279f6a15c2205cf910815142e7c7840a89e33e3427844ff9f1613c21ffcf8907fd0bce79782f285e33cb417843fb9e560fec27f8f3687f70fec7a142639cb6098a174ce5905d10b9e72b82e685bf394c16f42579c42095a16dce1f05b50b4e70e82d2857b386415e45099bae14166e185019b6613f66ce84f99b120b8e1668d7485b3346415a42cd89f613e417182d91a76345c16644f989f2359a27dcd01097f336c677428b98de0a2a17acc6d05150b0e17a82c309fa3f92161c2c31fd90bd617a84bf09fa3f8a25fc2c31fd5102e2058fa5097e3e6a205c40b1f5d13c62788fa3097e3e62278c40b1f590ffe1ff8fa1097e3e5a1ffc40b1f550bce17984ff1e750bce1fd8f4685e30bc427f8f3885e30fec7a242ef85de13fc79a42ef87f63d02131c2ef05e2098c73442f18a0a39da177c5011d090ba617482ef04c6399a177c5051ce90ba62808e8285cf0b9c17482631cc90ba62828e7285cf140474042df85be0b9c1318e6285cf141473842df8a0239fa12bc25705be149c71742df8a1238f216dc2f305b6149c71642db8a1238ea169c2f105a6149c71542d38a1238e215ec2ef057a149c71442bd8a1238da15bc2b705d2031469f82de856f13e46b542b5856a0b9c16d82d31a790ad627c8d6885170af427884fb056e0a2c15a850a879f0f3c1ff8b4a8c2722845aa4491841e02642484153842606ac0be81528a1b3c0c78284cb0a19154e1eb8b5715b2154a308c20f0c6618c2039c20f00f201ca239ca7f06590fd61e483f508e5183e10780bf013201ca1d5c3ab16b51036109840c8c13083c04e80728c0f083c248445f96b2121422f434b843625cc4d6400980120d2a21ac43516a90ed61e783c2868b00241da42ff8b120d1214bc297169909b6002826c838b084c17f419d87262e241c6417b842e12140bd81fb02ca06720e1cb4d03862e640e245238a462d6a08bc11702350cee19d8b5886bb0d745aa434986922d4205ec215017918163a58b4e8a3f147c5ad45298a522d6a301c007109918063a78b4e86cf0d9c5ab45ff80022172123c247155117f64ed8b58849b093458a45ef800a22722cbc8e116a9093e12785968bdb202c5a845e7900e2d422f2c93f16ad178e49d8b56858b000416245e1927a2d5a2ecc8cf16a5175e4668b5286230c445aa45d591d62d522e9c8e916a917464728b5488b7116c5ac45cf8426054a1b4c36916ad0dae1b58b5686df0dbc5ab436d86da2d5a2e6c2170ded172e10780728063083401841f383e62d3a231c46316b1117622e8b5888c311845ac41ef83de2d3a0e4c1c9169917260e18b4c80d7000c03541bf837e2d322e3c1c51699071e0e38b4c8b8b084c35b42bb800e0aea2e1c9dd16b117064ef8b588b7f1ccc5a645bd8e5a2d322ddc735169916e63978b4c8b6f27845ac45b5918e2d4a2d9c24f165516c64658b528b5f2b1c5ad45ad95962d6a2d5c009166116a65618b5a8b4f20345a845a593ae2d622d1cac916b516865628b5a822b04545a5411382262d2a290c52116b5167e34c8b4a8b3b083c318459b8d262d2a2ccc69b1695165634a8b4a8b27203c5a845918d2e2d2a2c7c80916a115be4028b5085ab00242d142bf96b22a1c24d846a84d309cc14187ca807300e45a985e11699031616a80c51a3a347c68a8d1319da04a467e8d0319e209a466b80cb19b1031615f8cfd0ade))) (q (ReplayFast.packedGroup 6 0x2d641038487059e1172021c1c10086071a1cdc39b16a11fb63f887ed041523ae105863d10f2285a079c0f316f203c22f1c87f0ffd17862f18c090bc123a648d891d0409239e580886195b221821bdcb57062e0dea472cb550bf62a742cb48e39bd20a1c6f548e187ae0f221cacb5b0ac60e5246fcb010dc21f2246ecb210e39236e5ab83d706f5213e5ab8edb0812213a402cb510f1a2d44228883317ea201246cc4671efd235e7bb86e91ef1235614587ef05c610fc27c857d1b0d23460778b8101e5233e0c181f4903b153440e48cd96a2163c2d3866f06a1232e7538e871d2123261eb83ca918f153c7b888550cb2185427f88c586ae149c1f088ae91871f0c5ff87c091830f3c1fa83cd018e1a9a45fc58b0add22ee5488a1110fe22ea17ac8330f160bd245dc8b7117305b453048b7913e228c10248b58b162d6c5908b5091572284533461994ee29aa005c7ef0c3222d46c288b31156002a45ac2b7001522ce4248d7091633d244e38f4a8fdf34dc0868d38890312045ab87ef16a51fa63f48b52915f3f7416148ab84ce031244ec57d1ae5226e5a68035098222660b481c0912f2af455a8a10912b2d6c2af84328dd328fc51e820a89b707ec374431d9696190c26d87c10bee0c72449c84b0e82081a448cb0113822b3a447c2e50732067242fc85f10ea17fa094cd150252344a443c88714311e963d28b4e8633081422086df0631037607180dd06cd1f8e01a80308223167c088859a8eef2d6c58187e28077190c3bb4033806600ec018488d96aa0f3c18687d90e0d222e26a84ba836327045808a910db206c450c483f94ee20fa403cb5316b2201c53b875d10e1002657e800891132d5454c85fb0b2d0cfe19f8b4e812321fc1024075812201d2443c1d3142122162aa852d0a5521de35186a116cd01a603482068f7b2d4c18687bc8f473b447748efb0f4521c65a9830d041621ac2ec4861936216ba42ecb010f75216e2b0852a836306c43e4485995f600223aac7550415215e7b886590f3221567bf8f8106c23d9c7b5485390c217fa40ec087103908466cc82111b3521466f487e11bd5150e2be8d870a110ca62a18328909f3b8c426cef71e1510f618684e708790bd632487c084b333b412c428b85ea00e4145476d9d223a9a076cd990eda366a020c0f1008203b2425cb5701020e741bd48499b32080c6cd48479e060ebc7824845969a081c35780370e851e763ce8b548f0b2d5447a87848d8b2d3c36b8a19033618022ddcb4d0d8a1db42dd48439eb63daa41fcb5914fe11944058b4c907702843e047df8fbe2d3a3eecb4f04aa1b843ee48279b321da46cd48259b823722411cb4f0daa18040cc87ca90432d3c36a87c90332180240fc0350e8520760b4823e902314ec295480f91ea1e1a406c11b01060bf235cc2b90d711f966f487e51bd5087e781821f1e09202e0b48460831f1f1c0c787c080132a5c004480994fe298a0b8c43702e211ba403cb59136e21bc53b81968fff218c2ff47f996aa174460782f68feb17c42e8436394fe0d8a3f7ce4d05a2393a3f5c2cb03f11fa679283dd1e4d120672686951c9d11fe240847e8d731ae42e247e38b4630ac2d747df8dc22a4c12a87dd825618023eccb55079e0fac18885f116951e8e31b86930c763c7432082f10f451ed63e787b48f7b082c1cb886917b6175a3ddc7d10e8d04ce68a8d13026604e410347b98b8a08123dac7d516cd1ece77d8f0e80eb01d42e5412f825e043c2ca47af96aa0c3410588770ba91eb61eb83c48f5716e409885ba8f532a1c18247858f0a2d523d2ca9304a91e8e3298f510f323d7c3cfcf6f1efd1e764418a910ba91e6628584ff06ae149c16b83e105d911fe23f8b648f271f4c10547919b9237723c2c785181e1e423c3cb530bbe1e1a3c8cb550be62a6417b478794fe15a62b48c090b611e165aa85f31532174221ac5fb08691dde3e987c68eeb1f4c32387c68ee72d2c4cc8b4b0c9e17ec2cd419788d6065c2db45db8bb605aa3b7c6d50fa21f223b5c1b103221f223aecb5314ee1016437813f8b6a04fc2ec41d796ae075c180863908091d5e5ac8a77135e1c122a8c53f0a410afe5ac886f0d960afa25ac55109691c165ac863d0e091d465ab8aef0ad91d3e45d88b70b6d1d3606380c903f105060a085bc8e97081439a816a8e9308c411786a68e8f1b643e44745951629c45354743969a17245cd81c88e832d5c167839906dd1a6e5ad856304bd04f618687df0d3504ee09e813b16c91cf62b78bf50bd91cee116822b0d4d1cde5a78a9d04a91cd6386870904091cce0d381f88e6320b441e83d0828705342c881430c791bf638086fd04091cbe32187db0f851cb60c281870c051cae2ee816a8e5300d4234472782b61c960bf85ce8d83031c360409d818e027238fc15b033e173a38ec70f1532298238dc217062d1c4e0a781730b3d1c2e37e840c87771b641dd470784160c3443c85d48e0b2d642db85c110d61b2410546ff936626d410246fb90ca17fa37bc8170e0620421cbc39716a51bd632187d30de71f2c5f887c68de307e424c81528c7b288c512820a8c2318f430846ef84e217b22bdc70314f229b220ec41d0af511a614884688d6f2d5c35b86af01020dea376c0350192068401846eb85d60b12219c43316b51ba60b281c68dcf0dec35b81c68dcb) (q (ReplayFast.packedGroup 6 0x15a2524c54d047d274623289d1138e116a521c82317ca20823b8cd990ee2366a51fcb4f0bf620dc26749039d66240c75a47738ee621045a545378a6e093a51eca111842284a51dcf7b1efa119c7ab867291033ddc7bc8a3311011d662f987590c0928e6002820a946f204c41585a688e33acc2388eb4946b1b7c2e248918efa2242516c4b50a7216b2504c09f07d60e2a328ce150532384a062c651018a28146c740c5818a369a502cd991b36361c5d68d8491033ddc4408f7893f72a445aa49ef8b121eb24f6cb590d9621bc4f5c5a5184211aa4f2c4b515b20daa352c6a50d56082a0c0c225085206024f0c087052208fc4efcbaf047927765a68039052207222e0cb590bfa302c2e043518cda19bc10240bd840207f45b2405b936e0d445674055848a0f12025c05500b6012c05e49db94d62fdc530402d96960fac01649d99ae618345a68da31b4a21246c2850893af2c342af8a10823b2d3c08e845893ab2d3c2fd89be93a70fec4e7cf0b1e1a15047778668939b1b845498a10937f2d3c420825493773dec27848fb9bd20a0c6f5487396ae0db45c2836e8e6320cc2b7462196b614ec290461d8c4218746f48deb1bc22edc6ea471b8b162d6a320c0cb0bcd126e3828b590c7a126c5f58aef0b8609dc439820b0e360dba0a1cb4b0e62050a31dc9f307a218f44fb872e8a6b2d2c1f580830a69120631d848085e70bcc24042e785e61902169c2d305cd0ade15b8da68ca303146d4448191f61942174c8fb1ec1098e174848104c63a6a4dcc2e91d2d26b61748e948ecb10245ab821f0ece1d9428647078e0e2d524c7c0db131d239e218841f11ce2d62303cb570a9a181a26dc4db1699178e44f85e28d7b1af45a84699923e1a623c0c7810c6a1aa2393c19f0e4d0efe4e08b5b135e271c1df8b588633035c18c4977808a25da440c49711011c9621487248bc317845ab4859932e21622b4c56916a51cf639e8b508c1b185c30649ab90de29dc2da49a995be168a4d3c7830b4126965ad84790a41268e23c82c4934321bc5a9486196b6245c57f886085e33c74178499f8bf611624c9c9c7138214824c7c98f16b11dde5ad891715be1df43bb498f8c7a1b242fe498d8d8617124c1c9c116b52606443820a8b672bb42d944218842108c0fc4319817602dc3bd831892fb2d2c08c8b7b023525ee31d864092ef03040d087e284870b8c480843f10923612025c04b00a2090a2bdc9af152215ea47fcf0b07f723fc78d83fa92e725bc2b7405b80b2017c121405580aa016c12147558eb21d524b7c78b0f1208124b6c021003e04ca4b5c833169525a62c78c030bcd19c65aa851316a50bbe33882ee92cf2d4437c89659062169a4b1c5fb0ba1258638b89c514c12576450846514d50c2e5aa8883061522963e38bed0f890ab654882ac848b2d544528b5280af08fc02b824492b337542a48ddd1be525562a6808704910b6667682d889eb13d45a741cb806e07fc0e5427584e609d23f3c53f0a551ca61eb80c90e51148e5ad85610452148a29ecde91bd614f43f38b668a4b37e42928dd51bb911b62b1846c8dd7109c375495190a21f9410544199eee3de424784188fdb37a43f68dea929f026c2e54881892a081c518888092973c3c7bf89459e3a3dbc178894391f63d7a4a0c819150a16ca49fcb57059e0da208ac113171e0452392c1ab0e4924f608685a492771b8c2e742d185a22d4a0afc15d02be17f21b4cb5706de2e0c1b44939811a081a49bc8330f8124c64988b58926b027c1c749338f062b7c56749318bfa2fa42db492f8f1a2c04567492d92fe18f4495c0030752081a440c003041517fe44085fe92532b6c5674927969e07cc5bd81f4924b056c491c291047d206e53f8a6c855f2a74157458790362d420fbc5870bda09c40fb481b90621a42077c81710362d3401b80ee9227205c40d85c883b7243c0168083040d04fe2ec813f03b6082a488cb010b51243e5a58121012a046210ccd991b360864110820680cb070403285c891b32d2c2c88be10b310496092812716c922c6047820687db2d6c29c83ec809b01345aa472b80b6015411e46e596b61cac37284788e572d6c29f852885b3096416c812919f91c0633787010bee1caa42bcb55169e2a7418d809106711fbe29f83668fd3085c10547998b16169a2a7c8c9178a2382297c2d1116e17fa27cc4f90a9e215a27ccb590a9e3dc432c88d90f310a2e3f78d85051633b42978b4f087e227427c47a38a9e1fa44588ec31da63af43d142678fde361c5a78b4d1ae621241338d8f1b4524362a787988c771fa431d42ef91621fa417743ff8a9e0ffa1fdc7e907f5185e3f78616857b120415e42e789020b9a282c7ef0516141470442e989020ba2312c4810c490ade3f782b692171fbc13342cd85161fbc16640c58fde031232fc7ef0516197a280c7ef05161402484c28b0fde14ba483c28b0fde141470149018fde0a2c27c42e38fde0a2c17142d98fde0a2c16c42598fde0a2c12c44fd8fde0a2c27e8dde8c37002c30d450b8a9e142a1afc54f06bd18562a7861489e3153c27844ff8a9e13fa328c8b10ca11906458864085e31fa417842f38fd23c8c17948ff91623d3a47dc8b11ea11a5606183d301e10b4634a82d116ad23e6091803701e906060c085ce91db2d4425f88370e1e0814336856e8fe3) (ReplayFast.packedGroup 6 0x29dc4d78bbf17fa299a5dac8a117692fe65dc8f788b9b1b6451286c90fa217324a7c0cd129d2fde21f8dca97e727445324bef887e19725f6c3eb16aa27545a54be988ca299216ecf031e0a211c16e4a4994922d6a5f1c57107c122b67498ea685bb25fc16e46dd915a2d3c24586dd02392f8677b8bdb9d7a2d847714ae195b22b825ecc3c1159d2f5e4378a9e8d8b1f743624bd58c7a285a5e9cb6f000a2542314ceef1bc2209470582db135a37746f986291d56381c76082d316923a443168bcd9d4e1e8a597cdcb165d2f2e1698dcb1c0e2cbe6ea89591bba2cba5e4cef711fd2f1e70382d2978710fc6e58ddc978309d412443f1938e27041f84bbf935e18625dec5550a6212b229bc2930a6d26062328a6a8d8b1b144c04bbb8ca6250c3cfc79f12192ee624a8497040d2ede4d784dc976b26bc5da8a9117fa18625daca9109b92ebe4e384dd16b12eb65ad84210c412ea65aa83010f5e082c1868c0f10d217ba5d3c86f15b205c23acc759169d18162f98604955f3b9477b89cf155e3c2a5d1c28f0b91263636f898c974302544be4aed86a208142fb816a95032704590881b8e06206a333c86f14ee199a369c2a304c917a62f48b588d771aec3698a808d6708bc35945e995de1d5a205c40b0bd1224656f889095cf2bb45738b66973f038c07085c8973b0d441cd4b99840a192e3258780873720dc1cd8c010b1d2e5e4378a7715de11aa5cac61104092e4e1a8814c966f2cdc5ac4b8587b22d92499c9c116422bfc4994863970a2d62333c6c913c517fe332866683a3218c2ff41bb83a206ec21b4b8f92be17821e3c3df078d2e3608a8b4a934f2d6c56f89a69687122c5a14b8b95522d6a5c4c04d006121d60b085ce90a721d4429481b9142206a5c3c86f09a12dd65f88b7490cf36144338b4e970b1d743ab499b91062732433c90913351a5e433869696e7194c4a18b72970713c44624b81933a26541e84b7f96a22c841cd4b7d908e081c1d4cf0307523c125bbca77114229b24cdc43f113a090a2d5c99b0b552dd607e810116d92dce7b78f5b1efe3dac4dd88c492573c0c78288471256087a0bbc0db01fe2db20aac17702a92b86437846e8ed32d644368ae083a7074c58b47638ec61da41054b7182b606025b7cde9050e37aa5b6c63d1436103c43c8b6b8db2082a5b4c15b0b9d2d8e36c840e8aa315445ad4b45968a082a1d2cf03074a3c12517ca2b145e2d9a58bcb5505ee2f742ea4b0f91fa082a557c4091db115ae098856a94773d9c7b58a3a8a4f149c1f048af962e22ba537cb1714dd090e5878aaf048513e658b84f8918f2c5c46347a39d922c5c3d1428b955e2c3c14548d5961e2abc46a490d962e2432333cec90ccd14165578b0f0a0918b6764862c88033b2420042cd955e0b3232fcaaf161e197a280caaf161e1402484caaf1211241e5578b0f120d24065578b0f12010b8e55782e284b32abc12c443f961e10fa27ecb0f155e13f230dcb0f0c35002e587800b1b7a374a1abcb1706ad0f8658b83e096c33b247684b5f961e36ea5aecb0f1b712d267648ed287f31c3c53b8b21136e22841fc4b4782da29b25a2cb5510f21c1c5ee82f6887310e42cf4b4396aa26642fb85968a5b2d6c29685550a512d0658589af167f220c50d4b3d96b614a45d9852096770f145c983cc8f271f443c94b3982ba173a4e6cb0b13992cde0b4853b08b52cd61f583c2918b2c5c30a88c4966709e46ea4b31800e2d92597cdf51b821972596ca7716a52cae56c808716ad2ca65878aaf121210fc4598900964f09fc5b24b25938215d22f5c5eb0bb5198633082d29493270406746f782c22922047c08f00da081a229c8330ef21bda227c44f08a60d9a591c9b70c3105560aa85ce963705a45244b179f8a2c347e345259bc6149258ac30d16a92c4e5ad8b21138216b2143c2870506081a588c58b0bcd1c5638a81a5169d1ace0ae86b2961f36bc3c78db096132d6c29c85208f1f1e3c5a84afd96b6158c54b43ed96b616241f64a8b9516188254bcb5b152e147a57dc3dd16a524c65aa887912612bde2b18aa095eb250c7b74af396b6158c1d5440394fe100a572c70f0ae92b865ac8a230b6d1cce0d4873295bb198c15e4acd8cd20bba498c5f905ed0e4e5ac8a2312610e461c88b8d07252b2e18b83709593106c29d880a958f0f2c5e283c88bfb04342fe4ac581860f2a561caaf169633fc09482e2957705840a942d985b22abe66b80cb19b12aae4d68eaa955314e420d83ed176614a2405cb590982202a553c3d7154b030c1e44aa38b120fb21d1c5630a7e0c9c5e883a29543106c2c48810953f2d6453b85b6952f2f2c2564a9588361882545c78f16a12a1654989af14cd2a0638b85c494eb04340b4846a878f0f4c1e342dd875225e416e488f82461a223f4c2d31be6381a328c317111e0e3c04a820686df057422d405986ce01641b742d38ca20b4a15ec65105790b6e32882da8c47194431142578ca2095a16ec7e9040d0b1616e82c494e727045488a6a94df3d9c1748f6f09f219647ad890d1eae119c7bf4689806e1a22534c18308f9014e1c980530715296e116809b00e522be7718efd0c6e25ec329850b06ae22bc1f0852709fe3dfc7b7894305e22966787869314a7150477748259bee14942a4882494a3162c5908528949b2d4c18683970bbe)))) (q (q (ReplayFast.packedGroup 6 0x94264ec91d123605b464e4c8b9dee3a4c6454ca587a60f7c5634ca396b61e345808b12994333b45614c9f85e215047874c9d957a2ae42b94c9b8036006400e8844868f3b0431642c19db219a20c4c34703120b0264ccb5b082a157c1934c95857a197c64a4c978a263a2264ac54915b9324e4378b36979b2d545a98e870a263a44760862d17992fce5f98a608c533a745aa8dd516a63a1c31449a1934216d24acc95916a9221e3e088870f91324632387c48bff2d5474e85130bfd221e0a78886991f1f9447184fa875b0f4c1f183c8874b3c141d683a4975f2a5c5d7851e991b0fac2a748998522226250cc3eb01862b1a443ca19110e1dac1054c8b9d4e2f6a170c95100062dba161c2e10585252e04a811a921b194c771890d1dfa252a4acc30d12b11f4641887790fa11fe65aa88f50ff2043c2eb4c898d4e1d343044505861a1412643c4db10893216324859a990708a43f3443596aa266421a443795de10da504c25b110628225c7c3eb126915b6044856c8ea32d2c3a88aa4886f18e45c7413f82e204fc21b494f8626253c3534c8196aa0c3438385f106212a0e5418a1f0b6d31fe4dc8eaa98fb00dc0e14c7b8d42082a307c2310c1d25662f982f68fa31b543e8895898e731cc5a74be5969e20c438685f504a91ee639a87b88f972f943e54c79834e2da25b8c1a716e131de29f835a926b158c49a4c75896a2b642904c738e6a08142fc883104a931c63bc87930f6d2cfe25a8ad90a410bb657f8b3e85af0b5c1764b758dc2319207ecb7501f92f3e5a887791062164a4acc7cb17ca1dba3b0c959178d1a9668a86a51a251d7e3af876116cd0df62a88bcf06f931be5e78520836f06dc20b4c6d84b21422635ceab18d33b045af413b9a2a04ec68949038abe147a3f6cc1516c2240c33287ed15b91dfe743877e93a719ac4e94c659616220c51e4b2f9b82372432d8b2e98ab3bf47874b498ff2043c2b44b2787d6027c4be421d9b3208746cd477f85be30545b085131d3e1992291c4150a76148a15ecdc10a022b7459982bc8ec714fc29144f39bd237ac2798b2689f713ec6cc46bb9b321d8c6cd4623938a1dfc35d42638c46098a12bc25704c51896311862486af095c31242e186ae0b8216bc35705ad18b65a4862c989f2d247744b5f96923b9a15bc2b716bd03160628b5e85b7383416d4b5d9b4a2d7202dcb2100b51b7654886dc989b31345a84c4b989e2d425cecb9d16a12a8e48b8aa2977b1c646324ba798aa2d42570cae116ad2bde5de8b5a87370e6c5a84a8195222a02564cba716ad1a5e48a869695532aa45ad43a387462d6a4dac22915ed0fde5a9846509820fdc1ac498f81fe263a297c0d501ae14ba445c4130346130444546b388461aca14dc58105351dee4da877a94b7312c5a8402995922d62013c027079e00a41e140bf817e296a380c8a30e011c2e3c489b50dbe1c2a557caaf109d023e02f808e98cf00dc09181ff007e01aa3a8c3d70ea131965a785f918c720c43d246d3969604943698b6498c31c3c62a434d8f161934418834c958b1b7c49b469580f2183a099cd151a262b140994289851209fc092869498bf12d429d856d16b13176061896b189528be5178f78926f193c49b4c5196b608a46284c5b8a76148262cc2990bcd124603e84908d5b2d340cf86ac90db3ecc4364c578342241e0cf81f8857b241c15e4bf997f23dda515ca2b1ef12cc658588311661315641887790add2eee6f9866090db3bf478782f105e62bf45dd4505860218f4436820a85a714141694c5396b229dc437846a98a314ec210852096872d544418b4297773d9c5ac8f5508ce2eea3cfc6530f3d304e2108b3c9737108459b487b887e196a1f0c4ff07c121b643d886d0bdd2cc637088c2874b0e94598850c8b8f071c5bc85c684cf099c5ae49d993b22d72588c79917ce2c425b0cebf16c115c617e897c8a6715246f9419d85ca0672263cd151a26304c09943e186be0ffc1ab857105c20f84161446396b2118c5cd845c8537131c29983d90536093a627c779189b0d4439847818c921e02431cb5915de218a625c5ed17fa164a624c4410ae50476590892e82130814084811c988f1bd43dd820a988b2b7c5ad4c43961a2c0454b46298a2618a2331c663057913be7bb8f79080e125c24a84ee950b29dc5424ac5800a1a92475c7430392043423546b3833e1aca08ac3eb1589040e04f82a5022903f608180fd020223aa620c49508c530fe1788943118d2a961f58aa4974707f45d1498d85d23dba159c04d0565198e5f786628ef71dec4c64b0f9d663ad44818b0e91cb21fc4724c3d84b60e2a61dcd73169a2d3c6c388491811306e7538c14982f306c5328465182d30e661a80c312d530de4508b54986b032c2b746958d2a2d925bec17b16f92cbe59782791be5141e28d8507047d186659089fb136e18644508b549867095c3128628979b2d5474e8513179930c65ad855f04bd074e0ee81d2985f033459a4c2d9c160b6a615cf77144e3de2611c3eb079530866d18b5c983729946118a60983314c42954c1796b2105459b44fb89f6366a60acebd16c1304e10b86a498232c347bc840713d2190c3e04a0194022c5a607c2290ac60fc2606cb4b108a0bf45d04c0b851a18f2604c509087d301e115822d03f1301601c85b497ff299c5fe8a6a97f7) (q (ReplayFast.packedGroup 6 0x866419821891631094458454582da151235cc0bb0d710b4e48082d292d325a45a84c8399a22d6a4acc0db12b11fe63fc8b5298bb032c62e466795de199a22ec0b508b931862608cf28fb707a43ed4211845a0842229c9b308a5317e65d8b509817302c5ad426f84de2d2a60fc42d19790df61be8b5a95072a0c5ac490392062d6a21bc43716ad26266308b50922b14fc62f47638ec62d6a0e8c91503a124ce48b89328b432d6c2d68c1f0b41163e2c78b50838b1c240e247cb93122d322ccc7cb0f91107e20f85988b2b16545a54c29996a2d4234ac91b196d089e11386948a47148c5ad464b9232192a1fac3db07e9150e684854292c7258c5aa44458172035c5ad8aff0889302600e801904112f66011801f041102165a68b570a9a070c3a080850d5d2d1e5a582a500592ba65488b768acb2a445a345598aca156405e4391862e0e42034c46100d2071a51bc38917b101de51b8b5080c301dc0158060805b2d2c04f802c8d631ac45a64ab18f1e12d4558852089d32c34274477f8efe2d4a571cae315d22d9a433c867181130066148b5a8aa32d6c603855089132d642a68b59059612225c1cf7b1f622e0a5a1c6a713dd2c6e5ac89b71a1911561e7899908aa2b1a53ac2cf08c5277e0b4854d13be2c6a458c5890ac2320a398c2d114e91b463c18adb0b5901a60218068888f2d44590816d0f1a032c398405988920594223836900b222c2127c583049d1a0e09086828d731b4435c445d96aa2a445a141f5859611720f6c1f5005e07b22c7c58f180215ba5d2cb4d052205a444c8ba5037d017602e8a6483df0a145d281ee9a43271c20d8a9111550216042839d873a0daa68fca7716a5150e2a189d88d3b1a745ad45af8f062b6c2d749a3934607e268ec07b0c1d346e54882fe9a3332e45a84d178f6a1de437948098e062022688cefd0c6e25ec329850b0586149c27f8f7f1ede250c1788d0f88123c3a686c4b50a7e16b2685c4b515b62cf2684cc210afa2762388c71116a130266c28b4f169a35c42be8c089a0f1c0c5a64d0584b6220c1c643e59696049c1f281189a0726c45ac41c58f2a0712169c2d3178d32fe471820887c32f8c1f08677197e0ffa680cf0d07f524a63c1892899f7010418b4c7d98fa081a67cc1fb0d5e0bf467bc08101e526260d1898886df0dbc5ac480d901a2d2a4a5cb4b0242252a67ac07b01e5298e1c48ace8bdb2d4440988290bd928ee41988c281d70a4401b80ea89132d640b4848887c33d9c7ae8f6b14763e041f0405d984e298a027c05d009e0e3a2a1c617169e361c6c78542904b37246f1882496eb2a745ba4ccd85321e3c2f34bd7969a13040b486af0346171a4c4c4c109b51c8e4c48b528a8b122c576453397ae2d6227ec545199910a6086829900721c8c0e042d385b2185c6c78c211b9613f429982d2884f10a4213874c97472e8c5a64cf388ca0cdc5a94cf189fe172a4b4cb2102da25a2677c09d16e21a9a0c0c09d03021a9a1d2c3a51e052f3674e89b917990ee65a583eb0d4e0ee404d897c99d727b459d831301992e865a58121174128be5178f768b8f171c5a64ce980f20a5a673c2cf0d5d33965a58cff02522422667cb590826121c40548c5883a333a3edc7db02791bee74385fe8b971854462852719720b5a229c87f0df508663bc84530d6a2d32108c07d0b9508266cc8d9b04322d342be8b4f04220822488cb5b0f1a2442671c74d07ae0f12599cb5511422a445994ce1862e0da215cc2b914d9337e1c783cf0b2d226644c8b4c91372d34148889a96672d5444189990b2d2cbe5a988a108ca1304539424d871209324f6c3eb158d19866768b4b19fe04a415e450182b205bc30142d385b2185c6c78c210a1210fc5978dc10a020b4c5998660924723ec09945bb93da2d62139cb53150e2682025c27300950a5e0b4892283e30a5c2dd81f099bb0a0c11e428584e20a12345c07f0d1529e65ac8a79135e134a66dc2291ba93366200862e99af11e434d4cd585520b52363c74d0789134e5ac86c7144a134a669c7b50f911d563aa8752880b10145a94cd1980e316a378c10d0de127b65778b59150e27b2074c0e919a12aee5ad878315be30a22c8c591029a287a025c2750096081a2ccc225157516562cc8be70b293346072823c999f07e424c8aba8413082410349a996b61e0c4d44be187f62f847854ccd850208f265fc3611ef509361268b6697330be45cc473f835a32fa142c6e30e7e07b2140c2850502081a393c22b0e4d150e2a18ccb91663082664c8290b4d331e385820498071f0c60187c4998b08b40394cc396b21b1c51285c28b271e3c2c9404b80fe012a660c55d16c904de09b806a981708a42b18326943f287c5108c0a8a871834610854316b909be419826e82cf2d640b3824100da118265ec1ab045605fc43a427384e632f2515ca2b1eed32fe0d581f8997b059c1204cbb8f06205c65a47d991ea1f625a3c8a114ee26bc5a34cb98b162c845ad4cb79392178a614c5a3185216820edcb4b01862d2c152809f07d6076a65ac5e717ce169a067cb5b1362033a659cdf305b532c676c88ae97372e6c5ac4c4982da3122657ca5b195b1e843794bf1938e298250bca1b17e2285a562cb0b158931ae4d68c6a979b3aac5e64cab935e03f25e6ceef179932a602b8206994f028437942518342) (ReplayFast.packedGroup 6 0x37046e48ddd1be637a442887e5046623e45a98d5716de228469b830d0ece04c40d48995133a15a453d853c8d3f301c0d080350e86354a163c0c30b121a9c59a41a996ae0b1c0d44581953a275228ec3cf1aa9142616c8508846f0b6411b45178c9e266434f45118f1e08a412f8b0d0edd08de4ec8bcb046e144467f8129051514464ec8b51179630ec11b870f10622d543708d44889716042c28b64827b23cc47887db089604f2254c00f002e301a11bcb53005e2d4411b8cb9164230c211bcb5513b22f2c61d8b510e1e14441228d73169a212421f8ced158620c411b878f0ade12fc2d3866d053212a439d8c1716b22994038816908ca301c01286b08a2308dc4ec8b51179630ec6b98b4d109210fc6768ac312ee301c5a9870f000220c43c783eb0766162c2c488bf097e19b4624444996aa22843d74443888611242e342379526099c5e582d91875047e04a811e805f00bc1338bcb05b230ea0d4c023003a33845ab40c196b221ac511883c80c7139c379402f805e2f2c16c89d8805f2d442888011001a145c031851d01821a9c01780cd166900be20d8b590942144400680630d4e2d340d480110a2e33f412c803501921b1c3d687e313b20f6c5ab875d038600bc11b40c19bfe2f1c4e3870f1526299c23280c10a222a4c008851700c61b84413870f106e2d34015802516aa17ec6a282390385209e6178cfd04b2353c1d94237846e355a28ecc3716a508e61018752818303045ac8cff04b227645a88bcb0a2208e45a58cff169a2124094828a847310fc20d870f1526271c28e8a6708ca2d3467f82591ae614246c28035174903065a88239169614440608517166a35cc67f825913b22f2c6ac8d850a1210fc4138c091aae14445a681a9006a127c11b42398e1e2d4c11c8a849ab32d342888b4b096625da28ec61316a514466ac85110a3a145c1168d2b08422d646ad82d913b1356e5a88bcb05b230ec3878a8516a5356661b8b529aaf37041148dc91bfe37546ee8bc717a637ca11cc8a116a908de11b82390381355635383b29aa72d645da8b5291cb23945aa4d519b1e3082642cb4b06a232141024d4f969a301c01a8291187620c44ec83cf0e1e2d4c1148dd5169a2d5454c85fb12c61fd447789510dc227546f98753034237741018dc9039208e46e04d4d9bfe30b241ec83d16b12f2e1148dff1795352e5ab80d106d10bee2c482fa9a930084011801d16b214e453a418d831a066c20749eb96422704572468993d62d6209ac0d1062e0a3c09a8688984f2b1c1d68b84942b2d6c2c486cf05f5284e50a8c271425296e5a8883314b5351e6f08df698372d5474e851318350e3e028805f071d1d5637c87548b87170c5ac4d459532267a6a0cb211a81350e23c8c769a8305b469a4a7994f2082a69fcb0d188d34f63c685ac86cf12d45958366943f18f450b41eb83d61a8450f45918b222d2a69dcb5915b214ca49ec55f0fcd0fbe1f78b5a8b87043449e8c250b8509ae58686e304d60bd269ccb0d0ac616b269bcb55114232024ebca9113ad33ce17d8b5a98f717c46794521896a14825f5cb2116b52c1609685d4951f082c3c986470f9920b6419864f031d1c7e0be871e8b3f2d544cc879c82232d2c5ac87690b6e065c1e8882d022231ec2cf483d8b6e2fac2e1477b8e2e1dea2d5cb05107a2a3c2d545a18b422d6a69ac48b197934ce3878a9314c134c6046883e933f267c5a7452f939221fc29743038a720c0a5dcc5390ac614aa3a3c78d126d0b263f08746858b0b2416245a5950e169219dcb590a722ee4620833b02ca081a620cb59059e31025facb57073b14e4449408196ae02041ce47ed982a1fb475a45bd97ea16f2697c3cf158d1bf622f86fd00422eaa696c161002e301c29d805684df2d2c4cc826e8607157c1814973906225ca1f7c55f07dd34ae603842f04bd34a63e4814f0f8111fe5ac841508fe11820e8c9c303a1255e323895f12ad349e5aa86f50f7610f45a24d2396aa11742208d229a4b2d6c2c285289a472a442458a668b4326dc2d0437b96ae0f5c1bd4b77961a1b8446147758eea0c322d0cadb0b4112a62548b769a130f5c5d546fd88be1bf207cc03f01f133ee18a897699ef133426c8b6499e723d41884cd199f60daa20ec1f9083a2ce23facb5511ea1fd2022cb4f03420a9402281789983162468542ed95220bb23ffc8b70ffd32f64e08a9114c123f605c80b51173270454888b88fdb30543f688fd1d6532ee186863d0db2287265bc4091e1532d63c78783103931be5ad8c6f095929d65ac84150dfb2d64103848714e916e65a686fd0b71324e1688c9286372d3c2fd8a9d06350d2614c8348868b2a6c1a24c5b96b610942c48c3097570bf467b8206804f01340138596868b26741a248cf969e13544674aa996b61624554481d852220724c5c98b0e061c3c5a78b4d0e2a13044d38b570a9a2eaa5ebc55519812eae1eb88929317262c5ab49a7969a05940fd85c693171c0c3878b4f07ae212c00e8bd691ab2d6c47489a690cf0b6443347c391aa090c5a646a598b62d6a0a8c18702a21f0a080c10101fe04a43528b4a8e971d2c5aa891b123a2ae420d8b590aca2d423a5c41b16b2271c5a8874b16422d423a5cad9125d17d610285f50e950ade15b8d99018a242c6b98d711756366a480cb5707ae262a158c0390561))) (q (q (ReplayFast.packedGroup 6 0x7341f5851b0a1e161440e88910e82224c17e86b7181a000c01f8b47006e0a3c13287c10f8e1b8c3c984e70fae249c43c82f701460acc0e281350c160b4422182ab056a0ca4158844b0bae086c480451d829605bc3e3402587d6032c4648025039905fe4d382fc810b2d6429c8d491882285a012cb01005227040658b210732112465e8d33169e2a444ed8b4d0e2a2d4c06a851b02fe2ed45398465169e147434a8b59076e00040fc8025010905fe590815b0b9e1b8c0bf88ba8a3b026c108444991422d4a1ccca91016e02ec06b8c4916a50a8e3238953089100a60148b570b12032c0e641cf873224fa0e6c3eb11c1071615182a91a95053e38485c50f36169a083c4d905a900a65aa8b530b120124540802880931c8c5524029969a2d4c2c480cb038a00a4024820f028a052459a83eb0e761a9c552854f122a2b844928b5901ca13045d2404996a600a45aa858901962cd412283eb0d2a2d340d180bf05223554109815b06a208145d081070a3a17fa014cb4d00922c045a78333028e2d543c68b4f0dc220c46948695153a09cc39a882113961f740a7820b0c7a28c401441c596a601243c68b0116aa1a540e283eb017e2d340d18adf0b12032c4e0811d166a2a946aa891b0e761294109815b0d5a1ee42e3835101c207340e78264838b2d3c27b83330f4e051c0e282728bff0c4c2c48b210cf212942b284610adb18ec03444918bfe274a153c66b139d09ce5a78a9d18e5012602489b1136a2d62024c58901960124153891b123a27b4122831307b626d418a8b5516b202fc11481f908f2084c102810704e62d3438f8a9118e501262c480cb0ada12443c380488adb08a42b185890f1a032c2b6878d160212d45908ace8adb1fdc473841b16b20dfc59a83eb129e2d4c2b68ac68fef08a42b185890a550dfe2c484b515b20dfc295441d8e6610723c3c31516691cbe1eb8aa483eb07d45ac472d80021b3a37acae516a518ee046845a8b03271c4e08cf287a316045a741eb83d60f422f1c7031642317a280cd87056e002c1338dcf0c3a0b6461d8dcb0a4a30b4131862b0c5a3b047558e87135911ae5778b8682eb21bc5a9415782ae05d421885ce87cf3b6c5ab866b196d08fe3a68cf480fb2d6429d8b4d166e05a41658c0700ae08fc034807d120d0d6e4d986970372178a182cb050b2d077e3bc88330de9065e4248b4e827f16242364117832e04fa04acb5109660c54189858d16422d6c6038c75012904465aa8b5311ea2d2204acb19163e2c845a9886f094a12e425983150626295c5238a4f14ba163404a8313062a2c845ad8c070b1a12cc2a88b19163e2d4c4378b55094a12e452b8a4711ea23c43108a1508d616dc0cb825f0c7a0f4409e8829161a044445e811707a218f443787f70072094c390872d0a02134208bc6f303be052c2684111963e291c5a9886f14ae16dc58c83d1105211ac08683590e462a945a586430e5e1f1c37188010b9e230408840958ad217643918985007202543fd811716b6301c54a411788d6045c3c38252822f21bc2db8a15154a2d2c31d8b16812b15a45a9886f007217643918b5504be320c586846b0b6e094c1828aa512d6316c50a8aa5110e2d2c4fb8b168093162423c853f06b500f601e8049022d013e5a58095009e25f20a7ca9d0666237c58086e10fba053c41083e71439005e00b800f00262d6c23c8a14904f14fc3f1c589084a14aa332cb611d3a19923edcadd0b7f30243b88bd28b7b2d6c29d8c9889bf26bc26f45af86261a9c3a6807b0c11152e1ed88c087ab2bfc2d742938b7a16fa127c54b05260f5412747cd96b22b6454147b988622da215cca7f15220ae23b9cb4d038e2d4c23284c1115516e65a680b9016a2a1c2ee85b88ecf2a245388a6c8e4f2d2c1f581188dab2d2c1f58c3917411a7e12283ca8d1b3c0c4ba8f048d0f2d6c48b89a88cf706a474389ac8cf310c42598c2e8ceb14ec60546278dc21d4a2fec9ab16a514765a9853b0a7e14745ac40f7824600dc07b451d94ee26845ab451187d60f0a254cb4f1b0a15f46a8443f904a30b2216cb5900ca070449685fc864f12b45e88326858f219c32e428b8e1e2a4c5364261832e082a121c9b1125108de216872684670f5c36341a98c4e3a7475541938b121472017cd7303522d2c67e825913b22f2c0178dc1045237246ff8dd51bba2f1c6f9885111f604cc67687c2805f06a467e82591ae627645e58c3b169a2d446768243169600bc2c5898903262d4a017cb5316aa22840d48cfd04b227645e58c3b15322d2c2fd8d73169a00bc5a88ced0486345438788370f1e064c3b98b7f04660f3c33d823716aa2ecc130838b0106096c26388ef05ed08de5bb825e84672d5408089630a220c320c9cb5511422a642fd8d1502021c3c41b878f0cda19d433786790672258c18684e70daa1f343a9819313fa21fc3dc41b19bee336c6f041a9835233fc12c89d9036206a467f825913b22f2c6b98b4d1092328421f41b199fe2f2c094828a82270974130811283530b644ec8bcb18762d4411b8a930e1e1b845a68291045a20dc254802f16aa17ec4ea82c70ea6080c34f8b550f1e08a45498b510e1e20dc00081a90dea2d4c0d8868d0d0e32ba0d8cd3703621444311858b189906a611486e115262d44387883716aa17ec3a980c31bfe2f1c6ea82911762) (ReplayFast.packedGroup 6 0x12d456d84ac904f1de42c3480196a22a045aa47ff95ba08245f747fb90f61fa438f860784f21b4a2d6c3d70c0d0f0661088b3047d0e261c483c10b591fde5f788b30c2d0e9e2a689e087432b64032892e833b1abc0ce86af07420e9c05e47ed8abe301c413467b985a19ea3f3c5610452209a3eec50917dd05ae54386cb0bbe04ac0b546d39baa2fba121c8310f8107a61e986d283cf377465941e58e1e15ba0f1cb1d03ce07940f181e90782090a3e1cc070cf108fe11f8c2116ba2814636457d89da363c5ae84a91ae631b20cbc60d17ee35cc2be81971ae110fe30d843e8a6b197437d861d085214d20a7c14f16a10b3627682cc8f733b0c5af47a79d86313a316cec30c591e567608c4e835326e40d4478993723ab23c3c9ad03511d064d68eac85b737d416d471f9bea2f1a15bc2b71b991c2615b8dce80170adc00540c5818a373237dc0c51b9d1976062800a8cb71f0c32d46178f861972306c7c31b950b6616c860c84b30b6430b423f84b2183200ac015047d1bd62b18a088dbb1e2c3c48c7281af035c3ff46d192e62d422facd2b16b50ff61a885f4839f0ff40e7446b88d62d5a0abc1ab02ad1ae60d387b885f70bec5ad46a98da22d6a1b3cad906cd04764e0811c8cff2bac4a04679952a2d6a31dc9af15d1182e2b18b768bfb035c35c40d981b22562149c29316b5178e2f18b50887310e45a54327864e2d6a2d5c6490f161aa2112c2250e3d150e58f85aa89cb003c696434981960d220e8c8a703a1117605b845c88a7227c22942b99bfe0b6430b80c5169633fc0fd81290a860ae412b8779185a13942fe87c30b0e35ca2ffc70314fe01722fecd87169e2d2c67f81291651040e1f58102887f187421f45c59142237229acc2d04ad10fe21f825689bb2a6426e45039a8a2d3a276c2590c2d13966e78dcb0a4910a66ea85491a8d0ae60058dcf0c390a4e59089c1122107ee5a58cff02520b320e2c2b71b82002c6e6861c83832d5422e848b15221104530416b85262d32032c91d00ca2d3c48d8b510e6a2b0455c883116a200942b740659236247415c84e509da2d2c31d80650aba15543058b51157200945a9850303462d541f58ac102da15945ac81c10186329450c890f07b2316405e85ff02d61d0a0e0c63b09da2d2c2c483eb076505ae0ae85c4820f02340344065820e08ac48b82b909da2d2c305863b0b122d4448d891d02da041c5aa84e5157a2ae4675806516a622845a5858900922d442fe8b59018616245a583eb166a013c353809b0a6a1f2c0128ccc80cb068c5a583eb0186243c1d98d5500720ee404d80e30a6a07ec03281c9021a3182083c63b0b12182c2768b4b07d60ae45a88b5509ca2af45608ab9183a247448d8679042623a45a988b70766030c6528a1907b216242188107034612940b6802516a625a462c816b007210a40e0815d18a505ae5a580490bfa05ac5ac804d02ba22140e2467989da2d2c31d858919d60fac1d98b4b0772037c4a7463b96a22ae45aa891b123a22e44508b528c172b0455c891d123609c45a8816d004a15ba2e2c0e10771143e14c8c2886372d3c384831a89db2d4448d891d02da00945608ab9106615ba18dcb4f106e0c6a273ca91177d13965aa8b5115022d4a15ccb55057222845a942b9923a246c5a68b55157a2ae415c8b528887155460c43f7821a1a221f0c6fb16a50e6674e8ea716aa3a1c3f641b7969e2eac67c82a5111e00fc0db436f95f603c20f7cb4f04e21b8c0f74329954e2d5a16ac0870a7e08ac49242b590122d4a155c015001a301c674421b91422d52039c55d017900960128b4b0cda19bc5aa807316422a4410d80d718922d4a10dc073004a2d2c10d866d16a62c845aa8d350e062d3438a848b14e611946a08bb50d2a2d645ab8539134e0f5c0408029052221120cac6810cfe165a039cb55004a2d2c065858916a601cc1a8869516ae23840ca89ee80e71c5c03986df004a2d2c065858916a62d541a8869516ae23840ca89ee84cb27bc3a485ae832b0c545ab83d70e7614fc043836b06ee0dd466284790fcd01ce0128b4b019616245a98b5517ce2c040398265032901ce1a8869516ae23844f7878d16aa1a545ab83d70b1201cc39d853f010e10c43f3837506d50aa64ee83f70b8d09965488b54832b035c1328795004a2d2c336866f061e1714065858916a62f9c580819501962c040128b4b17ce084c3ca86a709da33120cac3b5136a34a43e481951a6d09965ac802516962d545a9866d16421592039c6a70e7613b4039421b804a2d2c336866f061e2f9c0658b4f16aa17ec10d826516422d3c36e8d3284cb2d542c48b53113e1a544728b57079e238210dcb4f17ce19b41a88735063500960128b54839f0aa42ae858505a907165a680bd0da613142e3419f969a2d640ae819f06de339c2e3413580da0902051cb591eae3d6c42a84ff06be0f841614029839e2d5a012c02516ae00a434a8b52805300a44e08b210dea2d3c1f58b53004a2d5c0148a911642270406584e5176a15cc450895d193a2d345ac871702da29cc497871506a2083c25a88990522269c5d08035108a10846988b9a804b00a45488b2113821e3458080cb0732112447e8cbd14e634cc4ed87fd08ca2d3c5a6871516a62ed453d8b590a72028c01285190e5d028e45c83510292051c4d3829b07ae)) (q (ReplayFast.packedGroup 6 0x2d541f6835b094e2d2c205877915de013418184370836030221bc4370d4a0302181cb4d102e1b2c38585b906060812282c4f10b9622447d940c1961621bc5778a77135e06443ab80c1060218e425784d107ba2cea21bc88300ca26c421b8a91143d129e3bc8ac51229102e1eb840b0be22a945a5440b87ae21bc2908b0b10de2bbc02681a3094e271c20d840b131e0a1428244a787ae11545858883094e2c245518a911362255c5b644a794ee129a290cb4d05be2a945a544a787ae0d6c4378aef0d121b0c48a8aa5169505ae0b58b4c850b1de432387d30509102e2178431094e08ca1f6c3ed16ae102c63b8b56881710bc21885af19c50fb65aa8b5707ae0acc5528b4b0bee17c40ef88330c7a096a16fc1df0c7a2a1c36582df15b626c44f142df87da102c16f89c70a41102e0ef87791066258a0f7c81310521f3c30140c181821c143c981ee87df04b42d843038c6a0c0c4ad8c7083df191c0f743038c6a24642f042b38566157c54b830311222d5a159c55f10a20acc3c18b21136e0fbc69d89f5099110165ab86350f021d421f7c55f07de14fc5ab43ef8fc62ed45aa437d862a1bb2159c55f11fa0df41f78b56856310142da82b308160ac2481c74911150fbe4818a9707de31bc4e38b59096a2fec4f88532916f2d346b880ed116d23f64508b548207040c5a548d596b6270459087ef11fa23521eacb5b13620d041ea425b8ef22a444d7877b1682285c12d809092d734a4105496990f609e24b1cb590e0a030469f885091732d6c25588a1124222e24acc6651dc5254e6c783c08e731ce46c3494f96161eea4a0ccc109d21eea492cbb5124a009c0b645a19642168249fc78f0f062c2245ccb5b1642270422288b8925f06942c7463f81b603fc38242ad8f062d6a0c8c8831522286c0c882ac871718344598bf682a7056c0a9425b81fa1e4c37980a10c7e192450f8b6d1696096c58683eb071524a63e9863f0de5249e1fd8f6f1eb63dfc7b589bb0b952496590863a923730543d3491796b614e4609455b8ab60fcc66a46d998fe1b623c4ce910f1124562fb8b9892232fdc43d490f8c46082a483c891149124060d281a3197905be0b78b5a91232c84032889091d3157c20a852891cf301c5d648858bc62d6a3c4c789110923766ff827891832d6c4748aba9163162459a4897978a1d245dc485f923a2aea426c4c116b6106c3e18071166d1fbe54889608d532d6c4d886a8874708a41d146758cea2d6a34cc89f0d310cb6232832d16a51cce5a681f90e66226a3e1c7c316b50e862c483cc819f26c41d080ce8d2320dc3488d7305b113262648065159d1ee620d842517aa2d623a3c3fb1dde21323a0c5891715012e29d804a8db3232c3dc427984f21fa2335cdc10ff516b67ab8b59054e19ac1fd8f111eb630fa2d2c5411dde3bda2b8c0870fdd0dbe5a684c1134d03d607a836f00722682297c4291b822092229cb2116b6157c52843e79d221d020eec1dd14250e765ad8c0706f90ca649b87470f1e0fb20e5c29102d213040d181ca85bf16945ac4295840a05b451a424d969a2d5c26089a7073907ae5a583eb0ae106d6425898b0a1e21120cdc6a71115026e2d68b56804f009c5a9407d801e1b3c0a9402796aa026c5ac81b5004e1a545ab8453157214bc2d6402796aa1a545ab889f036a026c5ac841b0336272443f8001169a068c26080270b1201f40078315118101f6000819b013606d45aa869516ae227c43f8b5908362a4458b88f511de162403e86cf177101f65a8869516ae2d6420d8b4d152213044e4887f010a01f2013c02703d6301c5608ab516aa106c5488b170b120c0c44b8a1b0dc6064459c830d11622d420f5c52f166d009e548889f10fe162418a80270dd901f65808b4d004a1e345908833188e0a5403e41b596aa06d45a58b530d2a2d5c2c481cc83731b645198a1c836b2c045a5819b000203340d5809b16b2106c4e48b5510fe058460f822b0b9e1b8c5488a10830b3a4c16f409b96aa21fc1f381b503722d4c5488a77013623d446e409b96a62d541f3806516ae2b040dc8ab9139221fc2c4809b030a0fac194418596aa2a445808b4b10be2c5c47988f11696190c5808b5108a600941a28833169a296c21c82d5102620640c2817303d6093204dcb5515222d4c1f3806516ae2b040dc8b01139221fc000809b16962d44458885e91bb16c417b48b19696190c5808025106610e40b9874d04ca1f1a42fcb5519762c5a04dc3e700ca2d5c2c48001019a30bc353809b042116c608785b088a72d44012880487cf2d542298b5283372d545a98b4f153a227c43f80d916a20f9c0cd870f169d066e58089c9169e2a7443f86e1143a2d44418878d0d2a2d5c44f80250c0215bc0cd8ab910be082c4588d289183000461743e7969e2d5443f89c9153a0d5658083548653019419442a7854e0f9a45fc5890d8d1c4626a8a688d33219434c41af835e1c445a741ef8f8e22940f787c4917b37fc61648bb9dde2aba238c47116a512a616c84a91ae522de6368bee8afb36142be48858f7221ae74e8ea690cf2e945ac47a392f61e8c3cf8eef193e250a142c7c7050a300a234c3d708d103e65a5812301f10ad612282b482df2c84524414b829605bc60142d985b230845ae8a050a110e6e5a8870f073504de3578137040d21566c38c6c90a3) (ReplayFast.packedGroup 6 0x29ec19e8b67132a0c42081c833190900a65aa802915222c844e0844913b500a66b9890b05b21bec2148b4d10922c844838b5708123b6c5aa8a911602270474e8f871dde37fc29a8c2d029e009408189891ece361c2848bf70ec206a463f83ed08023bec3178f0f02d62c844838b57029e00945a68b550f062cbc014883304320a744d383d719362fd2014cb21120e2d5c5a6814f004a2d5458089c10f0628b40148b2f16960f5c061884b089224044d3884505262fd20b5cb591eaa119c5da817705ce194c7448f171d220bc475389431ede3dfc27f835f05862f8c1ff8f7b1ed63d6c1fd884f02d630540ef847085270a7413880f8829f37fc5a688491ae62c8448389c116aa1e0c7c38fb106060a4c5ac8f571e2e0e640a482df1b0e20c446f86e11a66053c245439996421e0c1818b59120e2d5c5aa83d710963c5c65184b500522d345978f571f6235cc48582d90df610a46ff8c2d0a6a21242048edb1d3a3e1c77789891b0e14245fb8761035231fc1f684011df618bc787897b05e2250c4638f5b07f6213c0b5883304320a7464342df92160b6437d8429185a14d45ab84091db63a745aa87831dde14245fb8761035231fc1f684011df618bc787897b05e2250c4638f5b07f6213c0b5883303be21745878c151d4e3a1c748416b99da0b642848bf70ec237545a58cff02520b7c32f839882072d540818b59176a2d4a081cb21004a26244838b570abe2d3458089c10f062cbc5168415005210dc22f83d70d6e11b408180c3111e00fc224829d120205aa236cbf5169600dc52d8219122510de5da8b5288171ca43f542e990263322081c3eb0ca1028e0518b2102061c0c62f410382062d5215ac9a70815040e5a98b211382040c548895d176a2d645a688a11202269c0b88037174905c65ab808706f5040e59089068147028c4e08b4b16420fac061890716ae0ad446440a3809a2c844838b571696030c1f583d70d3e028c5ac843681472c8408189c1120e2d5c5a58f1708123bbc76d8cff09da35cc11f86fb169a21246508bf70a4a15246ea8ddd1966197430e8263025233b46998d870cbe2eec0d484010c5e3e1c5a98e871d221e2477d8f0f05e20bcc2368b21120e2d5c2048eef1db633fc2768d73047e1bec5a6884919422fdc29285491bba32cc32e861d04c62d2c0948ced1b0e197c5dd81a9080218bc74387891df63c3c17882f31d222d4c7c383611bfe32543bf884f07f60ba432a86191eae3d6c7b880a302e111b67b3846d176a2d52236cf5712863dbc32c8b5708123b6c0948b4d109235cc7778dff192a1dfc42783fb01460bbc33483e0886f18645a944339bd61f846f4440b93f62602202c8e1018e35521f7c98b0c762d4a1f6cc69192e1e221bec09116b62b6c651435b96b61e0c2d0430396b62c0435442df9d0e3a42159c35b16a50ac666582d884b728e410441e392e217ba0d8c3e10cd105c61f08acc820b2d5c76d84091599030632f8dff15b90246060822916aa2a444d780c10f1e1dec0828b5716a62ed44508171169617c42fb8bdd1066077c0488c811a4e18f421286c910ba250458684330b8105c61eb8aa482d709c420b410596aa2a444d78b5314ee228443783ef020a2f740ef8171190104165a580c316a621bc4508bb514ee2a444d7804911620d6404a810502d505c631e866682d7206c14582b0825b1bec0d88d4c81fb10043c4863112f62432060c0c116a5024607e879310661de40ef86f3143e1924048412b97ee18344848d730b0e361a087cbd9026503060608bb516a9030602680c1021e2d542f88102821f03041f6804d16aa040c2fb8bdd025a040c5aa837d021e04ac21784310b5e08ca095c46d02062d5457782fb0ef2019401289250c221d5a087c10f15fa2a443bc88a100ca00944d8812b0c222492095c63d0cce1c1a087caef0b76043c4e3842f086211e43a6860918a612cc250810d078a039c07286b0821f21bc57782fb0ef2019401289b1004e1f340f1810f0c72184456485e1040a261c0c385770d8604aa096cb4d136a16ea095c8130f6d043e4c78b55061a1c145488a4b168903061f6886f16aa0304096810f0be22d2c024830281830fb4437816b01823a741598f171dde2d5428983ed10de2bbc7b38ced04b221240958ed902e20fb45aa877903be20cc2f48c43152222846934171969633fc0fd8129009230847438dff0df614d4214862b117a10045558c691df618dc12d841b18862a440b8862082d72d3440b86cb0b761c2c2dc841b02d60f5c16f8a19169505ae0b58620860722842eb417180ca26c40b88b6c84b73a1c74e8eef1baa119c7aa85bb12f635cc329860d0ec23a447538c151dc6296477b82f112863dbc7bf85051ef63dac7ad83fb1e1622ec10f83e10b9a1ce464a416b80ca009c202820482570f5c50c8b4b03be17dc419863d04b503065aa83ed056633b412c835b16ea361c6c7840b1db2129c5a58cff19ca04a41e0838b018204b40958d9b02d6144c12c8b751b0e363c1e086fb0a4a19746ea85490c3e22f41318e9d0c561004094854108ce3d9c0d18dff0ec231fc63486310606106c441886f1522228463285d50dc62ce42a587f886073c5c6ea8ced1eaa16ec4bd8d730ca6197c64a8e9307323b8c77e8f0f05e2250c7b78f7f0a0a3dec7b58f5b07f60f8415340c18566))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c1a88143163220640f7413196a630dc5a980d3039e0a344c38130851b073c0ef80d3053907be4c385b28263077c5aa8b5916a621bc57789af14ee17a42998a91150623d43fa8a21170215a44ce828d026207ba14ec86316a50976014858916b5092e3bc8833053908c6348826681a700a45a684c116b6106c0d18589053614b41cc801715fa09743a4824b046212ec26c8d5507be33dc05e828f17460aec06980e107890e665a9802916b62d542c488a11522073c419877907322c3469387d907660c5418987c2873300a45ad85890836097a1c5cdd50cc50de61b989a2839f073c0148b4b16b60fac2c48379154e2d5a1bccb5900522d2c5a989af14ee162430983eb169a068c0248b9710de301412984a50765073e0148b5b0b12106c296815d969a0a6c2608b4b07d6030c2c481a314320ecc1d684af039e02f42e3815d173e0ee21afc4b51945096e427892681db03b43b8825a8273345468981010d5604e424d42ff90d61e9a11dc0a11475007e010801f0032030c684421989961a3410c407796b22d3429d829102d220fc0838b36805300a45ad80770ac62d5411d870316a6228453f8a91176a01745ff8b590b16271c19a42939702164211dcb5504762d645da8b5284a31c3c1bc423b80522d6c03b85630476162c1148a9684772d545a98077005208d65488b5b169a158c33a8229013a0fc40b482910842257412841eb8e0629f458c805c80ef01dc3818b55152208d45aa877900ee205c18c870300522d6c54881eb16a6228453f82ff1156270c0758b4b07d62a9a11acb59093a137a0f5c0770632205c5aa8a910ef22d4c4508a7f17fe270c0758b4b025200a45ad807716aa2d4c4508a9114fe0bfc5ab804919da3b6474e8dff1baa152412c865d0c3e3a1c1ab85130c5610043818d21176a3d5c3bc8f171f663e1c7778cff03f60f0437d8429185a2aac6348efb0c6625ec12f8c31161a08d460a8ea71d221d841c589091b0e20c4370876f1a522932075c35114b501de7438e9d1bfe35cc48582d90df610a46168aab00ee00a45ad8b5516a62ed45ac85391eae22842898409169a21243bc8eef02d2021c14880eb169633f478b823b12860bc47878efb0f2a30547538e910ec200bc5fb824918da1f5c6c384f703d6162c621423b96aa2d4c5da8f5700ee102477785131d3a37fc6ea85491ae6242c32e861f1d0e0d5c3158ced05b21bec2148c2d15560d1c317877901d62d2c78b897b1066077c67e8029169a21245ac88a116b62a447d98f87047618343b08e911d4e305416f8f5b07f62abc1f08c951b0e07ac58f8b190b160a4c44a8f6717990b7e463858b09f108ee5ac8fb316b63454689896d0272220432a8cf11efe3dbc7b3841502f503ae5a680291ae6212403b83d70522021c39484091dde2d545a985131d3a37fc6ea85491216197430f8e8706ae18ac67682d90df610a46168aab068e18bc5da8f5716b222845ad87791f663e1c0618129017e03ac341842117f205ec7b38f17154a25ec2c5865319e23dfc7b7894305e23c3c77d8795182a3a9c748876102562fdc11d8cfe82f72d640b48b5b0a7216f40bd87f0847714240f58d86846b3d9c7778ee30d263bdc178894314de1e7c1fd8f771ef23c2c5198497125501de6b9890b05b21bec2148ed9169a21240148b5b16aa2a443bc85491d3a3ecc7c38eef1bfe14d46168b531d0e2ed428988a10f0e2aac5ac8f5718d2100477d863300ee077c4198235163e2c642c58bfd1e2e25ec29d88e91ece0a4c5e686290f3e00bc5fb8943188614241788d270f76361c78785f10eca189a11ac07703be3bbc76c8d73121633b416c8dff0a6a1bec2148c2d1d0e1e1c2008e9d15562d545a9851318d23bec3198bb51eae2d644508b57169a21240148dd51f663e1c0f58d870a122fdc3b08e911d4e305477186931dee0b9c78b82f10b5a250c1f088c71eb60fec78582911e063c1442383a912f2220426388af192a3d9c67e85bd018608ec11a88f916f90a4e5aa8f791456101c47a87f5162e26544f989f719a508663af876480ef3bbc76c8d7312160b646ff85350df610a46168e870f0e100474e8aab16aa2d4c2898c691df618cc5da8f5716b22d5c6ea85490cba187c5a6884900522d6c7d98f87169632841f580c317ee2e843b08e911d4e305477186931dee0b9c03b858b1e2e0bc44a184f91eb60fec7858f031e0a25fc4408c330a76086203bceef1db235cc4858ced05b237fc29a86fb085230b4743878708023a745558b5516a6144c6348efb0c662ed47ab8b4d109232845fb87611d223a9c60a869305ce3b8c77b8b4b025233fc5ac88a116ae1de46ea80291f663e1c78b82f10b5a250c1f088c7192a3d6c6c383fb0e1e20c403b8f0b00ba169c53d8a710f42143458384f6843323a47b341eb8fde1c3c38e89c3173905ee11a817a82ef3a745aa8c7f07d900a601489c116422d54548849d13b505c60b88b5480532d540148b59176a2d4a0b8cd0519bd05ae0618c2280532d345aa8b2102d624045aa8b2100522d3459789a702e200dc5d2416b91422d4a0a7c31105ee0f3c61e402996aa2c845a68a91138200a40d2857316a5028e5a580c303d500a65aa8b21169a2cbc4d3802911422d4a014c9c116421e0c56f84c915e22be40148d3916aa028c53988d5004a076c35e8b530e8a) (q (ReplayFast.packedGroup 6 0x345a09cc22f02a5045641a885881d737542a481e681c73d5c5ac8fb316b63b9477e8f0f05e2250c16f8f5b07f60a9c44a8ed8812f0c4c288407d9066349a031c3cf06b900a65a9802900c62a045aa402980c62c845a981db022a06d45ab83d7046200a45aa8a910c761c5c03e80cb06a20df4697842a80fb06d45ab8063046226c453b81db186e0a2c5a6811516aa2a443c180e315b601f435e809710320df40dd87b10b81025e5aa80290346018c11880eb00fa060c2b384d50f061bbc09c84f5119e07b418b8171012e1abc1728391079e0ce450687e70d51076e5a9807d046200a403185890d52281c50689f515f22bc408a80e313622b6c3c18a9f0b82219436183510d7a2d544508b170e9e19fc19e4115836a2d5c01482311696045439741b580c62c840da41bb93f227c45c08338836b08c40ba80e300c626c456d807d0f0613244fa8b2d1079038e0148b4d034603ac03e856700c61e0c0dd836f1642038c0da81da846308c45aa8b531502018a118c06316422d64071802901d601f40dd80630f0606d40148b59169a068c1b7807d01d6159c0ed41b596ae2d340d1836f07ae06d2071c0e316a506ee209856705ca120c38840e380522d340d1836f00fa104c075818300c61e0c56f81bb00c600a4075858901c608c20ddc88b138209142648a0704760c4c18a8b5504621b3c20e802500ca2ee410781ba847703ac03e856703b508c611d8b5483c721e4477826c80fb078c03185e300f904fe5ab83d7083614e409f8897045e0e8467186bf05960dcc1b4407d80c62c84031823100fa0094181407d846209341258b5716a62d54031878303c61af41a2802907ae28644d88adb01d62c0408a8303106611441be881905261704207810d0f7e166c1e783a1080a0c4c218807c849b00a4125823107de2d52125c063019e08c601480630f06078c5ac823116ae2d340d1836f1316143c64d808706f508ee42f8695068a2b7c3c188a115222704589816d15e230a43b38813103213ac1c4833d132a0c4463d85f71182188c5a28877069506ee3c18adf1382132457886bd0d2a0d140b68c290ade1d9c40c8a3709d60cf44ca8311162e31ec2fb867d037608141a5890e8463241c03141e380c6078c5aa8a8116a5078e03181e316422d2c061802907d6153c5ab80cf00c5078e0148b5901d6038e5a582a5013e030c1f28727169a068c1b78a1903b60f6407180e10ab21d0a0a7ce8716a62d5474e851318d504c643481e281d72d4c0758b551502018a075c06316021e0c0758b5915b62c4c0758063046200a45ac811516aa2b6c5a981310abe0df453b88a1029d08c601480eb16b204541188b5702862d2a0fbc0ef03ed045665c8589060503ae1188b5700c62c040148b4d03461e0c1b78b211382262c51680eb0a1e326c08a40eb81d608c45ab8143169504561eb889281d700a45a681a306de08c403187831972162408a80eb1316143c64d411584622d5c0148b4b178a0f5c08a4231849a018a098c0630476178c031813116b22b6c651813116b2096c5ab823b00c608c4014814316a60094013837d16422d644d88adb16aa0d143c1883308a217b440c82930b821e6c37986490ac904c60318b210476077c12d8b5707ae212c44080630f0620cc42e8029169a068c26089a7026610247778edb08e208c474e8e871bfe35cc485814319fa08fc37d8429185a2aac6348efb1e1e15246ea865d0c3e0d5c31584010c5e3c5c17882f316a63d9c676860d0ec23a4460d884f07f609745a6806300520094125813084bb3ec41818f5716e5096e031824d9642241a11dc063164208ec5ab823102862d2a11dc90700c508c611d80630bc600a45e28f171bfe15246ea8cb9047633b412c865d0c3e3a1c1ab8b5300c61e0c419885d03be16241818f5716b23ec47b38eef169a35cc11881a30df60dbc2148133185a1e1c1268cb9120e018a126cb571db610241eb8401022a212c3178cfd110225ec30687611d221e2477d8f0f05e22dcc1fd884f183508ee5a58cb90052018c1f580c30a9e241c5ab40eb96ae0f5c1af889281a72d2c0948cff19ca1fda031c0d316b600a45a9806301d608ec5ac85bb0d962a1c5ab801707ae101413280c9018e0ef423c8d0b0d12021c168837906d908ee03180eb16b600a42b1841b066903ae5ad85890051018e5a980d304762d544198779102e2a4418c8a5b186e03ac43f819500c62c5a11dcb4b047609340a18b56849b08ec5a58b5301a62d6c01485bb018622c418983150f85028e5a583eb01862e847bb8f7917f2220424a849701f21f4c0518271194d08ee5ad8589005107be7488c1a839f2d6c3a48afc829f2d645aa81df135e2a4431f8b1505ee053c5078a0d0475050e06181cc81a72d6c0a180d3005210942af825e828700a42c48b5a827301342fd832082632d340d18c9b0499034e5ad802902622d5c1d18b5316aa144c74e8e8702622d5c2048edb01a62d642338f55039e3d9c6b9890b0cba3ecc6ff80291dde37542a4861f06ae18ac200862f1e2e0f5c4bd8a190ca633f411f86fb085230b44d78a77155604e46768c690c1a3bec3b08f0f1d220bc460d894304b504c60698b59039e00a45a9825d02620df461b814316b61d2425982fa82870ecc1e783eb06222d4c5aa88f116b22bbc548833910fe26bc53b8b970a66) (ReplayFast.packedGroup 6 0x9457f89c100ed006e21a8b4d1092361c6b98dff05362d544418b1711ee23bc4cc8c7b16ae0f5c76d8f171f661d047c3806b0b0a021400c801b003a00dc64d84c7026e0a3c16984190271021676d8b5709de021409c406b969a2d5c29c8b3d138e257415a8bf503fe00dc64d806b0b8e10ec06e407d96aa2a44450806300fa32f42c4813e80fb2d5c5aa88a11522018c0228b4d0e8225840e0820f00f900565a58b57002a347401d8b59025e2d540228b4d0d6601f2042cb4d16ae14e401782910ae2021c0b480f3049101f65ab83d7081615c2022ca910e062a043a08472802b2d2c0618045005200f45aa8883152204bc5ab83d700762d6400f8015034a1c0c042802513822cbc17683430dc601f428c8aa4810b00ec5a580c3008a3b6c67f84ed19da07ec15886fb085204a400a87031ae61834075814f16aa144c74e85490cba375430f8e870c4a18ac20088490e1e361c32f8ddd17763a4460d8ee31dfa18dc7ab8b571a1e0b9c09783d71f662a9478b85891f0e37fc0da85ac80fb00ec5ac8779010a0cec67c817f007e07da00acb4b018601140148b5511062a44450812f00762d645ab853900fa32f44e08a81165e240420d89ef010a0dbc00a407d96ae2d2c0618045003e33b467f84ed03f60ac4014803b10921de4094803d1ece2d54548812f1db63ecc03e8b550a263a742a484ed0cba375430f86fb08523a1c312862b08022c2c78b8f5716b216247c385731bfe04ac6168761029e3a4460d8ee31a223de444089e90fa6324203ecb4b16ae0f5c552404580522c2c3bc8b5511062a44450812f16ae0f5c5a688170e0629fc239845513de0c2c3ce8305097212bc026807b050a09c40f88706807b00ec5ac841500522d544418a91114204bc5ab803d0a86117458b88f111e6018c2b080450e2e01f42c480930f0600944e0834114e61af453d8a36812700a401d8b5916ae105401e8b55152222843b1806280fb150c29c893f167a0efc0128aff00ef0d0435e8a62808b00a45aa88a11522018c5ac8045169a105429c80770b1232f43b14077882a2cf442d89031979018e5aa899918f61de4585807c808b2a443818a81103611cc50189ff0e820ca201ec03b16b210540148b5511062a44450812f16ae14e41eb8b4b0186050414d8d4900ee1acc2b08d1d168601142b9832d077e1bf42c28c67012623dc031803c80ef00ec5a581411d0e2d5c00f884919da096432e81fb05621bec30e80c3025233fc5ac841516aa2a4428988a11d3a04bc1eb8edb1e2e3d5c6ea84290ef21894315840102ca16247c38dff02561d8461681771d22306c7718efd1a1e18dc17380ef034a1c0c3878d731b0e06d42d68fb314e62cbc03b40ef9bfe3e1c3bc8d4902522d6420a8b550a7211cc1968cbd1ae6115c37e8fb305fa16b407781b502a61e620b2cb5707d62a9a0a9c8311b0d05065aa88a116ae2d3453f8d1b07d62a9a09cc1bb1a21011667c82a5034a1c3c20b8045007e2eaa049cb4b1a3a2d643598d49082a14e40228bab036e27ec633888f065a00f4049828f08fd01165ac8165008a12140fa81f8802b2d6426083d7003e0bf40cf80150d4d04be5a98b21116a2d5c01d8b59005204bc585877916aa2a4406180c701922d2c48b81df105a266469b412f99da09640148b0b007604bc7438b550a2622844418a911d3a21245908bfd116a2d645ab853907ae3b6c78b83c9079e1e74182813915522cf46ff8f87138e105469089cd032229fc6c3844d061a35cc04885010a12040437d8bf70a4a30b40a7863102822d5c1eb8aa4828333f41698e9118363b8c114886c82732d5401488a1116a2d5c1eb83c9079e1e744798b1f1632054c5528b4a825f2d4c5a68a7f102e2c845fe88b500762d645ab853907ae00a45aa8d21127e14a462e8385079104661668c2081e70b3c13a40df880218c204cc84917ee37fc3b040919ae60b6201dc03b16aa2ed45a9405596a63a1c0f7403b807600a42c4835a80772d4c01d8b4b00522d544418a9100aa02441ad405596aa266419c403b80520d6c5aa80290076030c152805516a603cc67d837d08f2026430780df11062a4419c40f381e60fac1d940f396a6015401d82a5018600a45aa8091110604e435380990c1e037c548833881bf0f3c4cc845501be046202ac05506b600a202acb5300aa00ec5a689b50b7501563978b56807700a401d858906b500ee014803b00aa05043bc8b5501e62d2c0488ac5025d05065ad8b030d0d03ce014805501222d4c5aa8883018626bc4508a771522165c1f5811105ee2a9c079895f0c720fd423540f38c7a199c186405580522d5c1eb803b060602445a98b5511061154548833880771de4014858d01e62d2c56281db07ae00a4585877901e62d2c4168ac503be16345aa899906fa09bc06588030cde01541ea8b53007605020edcb5710c202445aa812f969609bc159835081e71de401480f310c2030c458809501e716340a18b5680f72c2c4a7877480772d2c5aa826f0cda032c4cc864f0b2a20cc3bc803b087a0c8c2e9812f0d5621f457680f3042601ec5a1414196a62d3454386cb102e00a4048883316aa0c8c3d581411006145a07ec4ed1ae600bc11f8e91025a03f20ddce9118363b8a0dacced192a0f8207ecc1b01f905065a685df0281054e58587791066193c0ef882d09c6))) (q (ReplayFast.packedGroup 6 0x131423f429d9b8235c416c8dc9169a01ac17187e911c637043fd87e901db1f94076427b9dee19c45ed41bf9972271c5e88ae481a309ec0684047808e06fa14ac4410ae90a4e41c882b0a190a3e4e38a10851b2d3c10f8219053d0a166e0884707520a143ff424b9b8209246e48d85169e2d346b9850904950a1621988fb12550a06410896a84df2d3c4cd8bbd088109b6659860705b5015602a8ee284cb2d3c54e86e1067d09765a988a1100d08d67bf8234849f092c1278969113a01aa12dc87f061e2a741aa424f84f2092a126cb4f0dc22a742fd8841067d092e6ea8ddd0fd2323c3fd424984b212a211dcf7f1eb63dac11ac1b5170508c676c814e845f2b7c3be8b010991089e5a583eb174107fe5a58cff025201aa0fdc153058507de00a8b5083e30f3c47041e783ce0b620f7cf8709fd07b65a988a1101d07a629c8aca83cf22cc6a841df82720b0a08cc23f116604620edc3130e9232220e7c15305ad073632b81b506c23d9a0d2cf5b0349070674e8b550c56325c3c341bb96a63a1c0dd41b78ce63df20dac9430ca906964a18f70833f3bf478841919df618ca0bdcefb1e2105e632e861e82ef197430e400b801618720b2c61b0c3905767d8850a82af3ec430a41539f62149a0a0cfb30a1504fe7d9861482733ecc293413786620d8c38d412f81121672095cb9103d1049e6688b56822b271c3dc4111909a2d6207ec441052903ce5e281ce81df31ec5aa40eb8b0a156a071c8e916b50376260832c81af15c45ab40c185722d42051c0d501ad02661d18b5a8127209c5a8407d8456055a035c01b0cb500ee261824e805308ac35c401b85b2183200ac01500522d6c4e0878316421114255892102da2c0c5898ad315ae1ddc5ab83d716aa04545a982e916aa2d6c590833d043622e422a879c802b005400d803b0b16162403e4045852205a403f804480770054014893300d600ec5ac856304522a5a042ca91115501f6014864b16aa11745488b5303a2312203bc0390a8901ae014801500362c2c3bc8ac51066192c5aa845d13322a44441848b08820be45cc830510a6311a031cb19103229ec2d9401b96a6006a022c2290a762f0201ec5ff0e8606fc38a8be8803700a401d8b590036005401e858b0b122d5445085ff126608d201ecb4b00762d6400d8015005224cc061803d169600ec5ac801b008a0054014893300c601ac2328ba5006a089c628406b80362d5454888a117fe08a42c0406380362d54548870314fe22ac1148580808b00ec5ac8b4d16aa29fc4508d1b005200544998b4b0036030c01e801b169a1c0c5aa8a7f1142346c54888ab0452160201ec1cf1669006e6ea8cff09da19742a4861f1d0e01f46b9823f0df610a431280451092005401489331f6600f43bc8b4b0252150478b803b1eae2d645aa8e9d0a2618ac03585891f0e37fc03b8c2d0ec22aac748834718360bfc318897b19da018c6ff8dd50036021464a406387c23b9477e85ad1db2024c0358b4b008a007c03140939ece028c68840858e1e361a035c07d00d6375467f84ed0cba152430f8e8700fa35cc11f86fb085218945aa85131d3a18ac0228849002a00a44998fb3007a1de45a585411e2e00ec7ab8b591f0e33b465088bd01322aac748834718360bfc318897b01262d5454888a10a9237545a5812919fe3c5c07183e1010a0302049cf670286028c658406b802a00a4499803b00d62d62042cd8716621f443c282a280fb011401e8b4b14fe00540148933018600ec5ac8b551142346c2ff8cfb109a2cd2022c03d16962d3453f8015005224cc061803b16b22d544508d1b0bfe2cd404b83150089018e148803b16b2105406183d7010e018c07b817a80ef33b43064063810e00ec6a483d716b214ec0b48291082a030c28d8955111e2eac37e80f1050209ec26281270895011605f88e6807b2d5454885131d3a3a1c01e8ed916423ecc5fe88b51baa33fc276865d0a92187c3bc8b4b018600a400a85411e2e00ec7ab8b59075a011414d80631ae608fc37d84290c4a18ac051806b1f0e0a440b4853b017e23a47b380fd175a2a5c4c98af70342157405e877280d7106c296815c80c701145aa8a910a26228474e8e87007a3b645908fb317fa22d46ea8cff09da19742a4861f0ef22d2c0618129005200542a08f1700763d5c5ac8a7f1a42044467681fb07821bec2148625117a18ac0a784010c6225ec0248b350146018c6c3890901323a4460d8ee31dfa3c3c178894318623d9c3cf8f8719f60c4c3e1406396621f4432387bc808b37fc67f8d71047e2d2c0948015116a33b4306803d1db23a745aa85131baa13b432e85490c3e3a1c37d84290c4a18ac200802916422ff43bc80c30a8200ec5ac8c2d029e2aac31887611d22306c7538ee31dfa2cd40518045062a0c4c3e1404596b22d545a68a7f1a42144c7d98f171eae3e1c3d18c311ecd00f645a8b4b0186073200acb530029006e0148b0b0ef237546ff8c951b0e13dc41887a10f3100560978edb16ae00ec7ab8b5900522d5474e88a10a262a44441803d1ece00542a1845d166610d458b8063009a361c67688f711e223cc0228259169a35cc13388490d66142437d8e871bfe2fdc2808525185a053c00d812f169a00ec5ac804d16ae14e41eb868f0d0a0a94633892f02f2224a00dccfd00fa069438b801b0f06) (q (ReplayFast.packedGroup 6 0x29dc45083f7135e1a9c3a68117078911f60c184d50ac2109423e868905d61bc2242cb59135e16da190cb590ac210943888a2716b226bc56c8a770b6d028e4de887f01450bf65a580c305fa0c821d3c169074d120e2c4809d19ad11fe586825f017e11e223ac4c30a6d00ce064803288e70a440d1849318f904ce5a680bd02650d0615b81e7104905ee188817a84632d4c5aa85131d3a3a1c7778aab06820644204823088e30174236cbf1107d022e4f2808b06cd035e04580d688bf2b445ad445d878a0f1c5c2443396b6279422543f787ee173a1c9cb570a7e0daa16dcb5913620e4a163c0151b8233f41b4879108661c7c42482c6826711d42e3410f99fa0da43c884ed018a20945a58cb305b623ec0998cfd021d116e5018a0b17fd116629885570a561d2c2564457848a02542bd42a985522d3222acd1f0ed1113e2128c30889b1b84694444b88962d6a181c8250605112e5808d3c887b0a64148843c8893153458d424f8522341c12744458a9a340c686443d92ce2d3221dc0c5104a351c65f8d5081a3034411e43db904a30b40a7411787b60f5c08b8b56886f2d5c165809a886733f45a58dc106fa1fa4484842b8866248a160c4330fca1ef2136cd0107aa0b02076cdc1196603b413641e586261baa08bcb5916a621bc08b417996ae2d3422781690dcd00ce18a81ad006505de0bc81770a923704062412196a22c840f24047969a0a4401b804711a103c603f812101e110765a684c1113110665ac854d199d0aae5a58129158633fc0cb82d3002a3612142cb59169a122439941f78a760aaa0d8ceef11fe340414281b0826b1c5464d8b4e80cf019c09a409383ee024c5a7441796ae0f5c06b4015802a2d42209c41b0d49103e0cf894484b72bd412d4221969a00dc1108742881b030c4478b5908be14e400f8a74865b22b4196435b8db23a72196ce870659096e1ad884304b50b5e1ad825b84b60b5a205c77912c90ffe18883fe863f2d4441b870f0b1e2e74336831e8803037c62a897b05e2194c57a814106aa0b5e09c82c385ae3464161404596a200546c28b4b025233fc6ff82d31812011410443ff8eda05ea1fdce8706f10fd65a7821f0eca18121cbc217099e208c02680a110190d76694839683f73d5c0d48cd903f501ee5ab877916aa2a743708b0b11062cc42cc807b05da03643e787d506ba2a3c5d48991132e251c5148ae709d6075a1f8c7a916a509ee5a58b550bf62a7464088e517250576634815c83f725ec0fd417b9dde3b640bd827a83f71b640fd43ef98da0df21f6cb59098205a42b6880a82bb0a745ed82bd02b90bee67f857d1b0a2d3c67282fb113a2f0a1f2c03917110e5e5a98b4f061a0e5c2b485f30ad50d965a7882f06c90f5677784091791067e62a85a5033d043e484810e858f33f46b88c6d116e043e67e8b4b17de043c16343bf9db20efc5ab433f9d3a31fc19f423b931a2d647aa846704750f063f485bf06f90efe3d9817b050a322a1dec4671ead002e1d1800a87730adc00543a383ce1c221d0c3690e110e665488cab14f10e465a7870f07a1033e59080ce86fb244413cc27906f90e266ff88dd06fb1b4c38f437b8a8e02f218fc9c3063d0cfe74e8b55067e0d0464b876c86db3a745aa88ad06d905764bd82f102b90de60c28958866b0cd45298344839f2d647aa8467039d057657a81b502b907ee3b687b305e207bc47f8ef717b619c20f7cb591eae0d820aec15d06aa07ea0e6c1a5039a057416b81ef02a508e611c8458839f06d40d2815d06aa073a1b0c1a5039a050416b813903df0d540f783611ece210a1b7ca99147d0db648d8c97065909661918c970651077e48d8bdb04b20af40ef429d88120cd212dcf7b06bd096620480de844725bc1114249955631a43d982e70ca6050416b813906aa2bd478b82f083bf25ec17881de832f37040cb829c83bf2bd40da835b06aa077a06ac0b901aa096a0f3c25903ce09221b4c57d09da254a0abcf8102ad04fe7c0813e83df3e040f7435f9f0213c21adcf7f027d0d567bf81ee86973d747b543479eb619da0a0cf87028105767c3815c83230d1c0c843458c5a06421a1c40103210d061a3862e867f18b431743358c5a18c200dc01b0a490cb633287a6865319947724323982a3b92127c2990bcd065e0cb824e82570f64095430f832e0c3a145c9af051503f64b780fc86432c9c5a542a5854a2d6a163c7f7058d03ae27080ea832f04640cb406b8232361c484819700d62d3a0e0c26303810c0e616843f038101ae43d88b300d5088e1818204843b36646cd821d0445046608c8248863337fc64a430b969e361c18543119dde10243d9430f8cd6212414e410587c20412185c8490fb90416777810486071b6c20642ff96b60bfc2d4428b94ee0a2a17fcc250b45062648f818906810bee00d8ddc85f31b8454e875285ef2d5454e8f79080e279c06c42ed8c8e1f4c45242e99142139a16fcae309a10b364a889050a790af62048c548207040c5a542bb944a2d8a15ccdc116ca13cc10e8662856b20c43708a9d110d0ace39a875281db238c07642b19b8235c46ea8617169a1f6c15e42a794fe0212003c419000e28ba152c797124216a2066ca9117fe27fc50182f50881014e0e8816d00b9013e5a583eb009e014c17580cc85472d64262845b08c202342468206853f) (ReplayFast.packedGroup 6 0x9e00a8a77004d07361cc8b5882e716240b94003839a000c1b041db802e076a0abcb4f0e1e0dba031c98700c504fe3bc8b50827304e409f81568493346412441df94860e5a0aec15d0006077a224c5890006113a1a0cd8706811116244800308fd088e37c822280df1c0c0374029802a00a21a7c4731699075e0eb8b5281170d3c0458b5a861f14fc22441cf8a7e11145ad41cd839a073a0cbc30f032d125e6078982892729445f544758afe11d2235c46b16a512362ae80031a490afe15f8b528847108c00186cc8907000c241448b86622d4a1aac825087e19ea0cbcd85169e24240cb42c395ea0506329814106aa04e609c82c2838b361c5a780150389054e6c38b4f002a370415b413982a6000c09c4135800604d212dc00304b511262248b5a89132c045ad44018006100216bc00305ad07ee00181fa827f000c09f4141800605020f7c00303dd09260018248890b27ac5ad418983122d6a06ac0d516b503ce00180f2873b000c1ce41118006044204cc0030131038e00180e288fb000c33a44558d322d6a228c80116b5111e65a8b5a888717145ad443980061f0a00bc003002d109600185bc864f000c19344138b862d6a208c00314290d9e1b38b5a87f3000c62d43f7800619e21a4c34916b50fce00185f487e3000c2a843ed80061a921f1cb2516b50f4e0018c8287632c8c5ad43af8d2a2d6a1d5c003175d0e7e0018522872b000c5d6437f80062bda1bbc00318610dce5bf8b5a86c72a045ad434f96562d6a19bc0030a590cce0018af28643000c57e430580062cf217ec00315150b961fc8b5a85b727945ad42c980061882157c00313490a7e00186e484ff20145ad4261919a2d6a12fc003072900260048b5a84bb0d8c5ad422580061a6a10ac33316b50796001825e8373000c1d541b1869e2d6a0d5c45116b5069e001851e8303000c294416793622d6a0b0c9b716b5057e56a8b5a82ab272c5ad413588262d6a090cb5b0f2e247460041179696190c08b87c6823b20cc32487c6819f2d6414d8b51187231344be8b4b07e60f8c14f8b6480fb315c40f406f8e1e04d2001cb5300062d544508b51164227045398a9105d227ac5408cbd08ca2d645a78b4d0e2a269c00a81f70a760a440b48037174a00d42108b9b107e0234103821500fe139402b8507047a07e428a808f00a201c40378d05071a2c040af830503721eba032cb4d011a2cda01bcb4d006e2e92014c1f7046e07e2013cb4d03ee14ec2328ba5006a10845cd883f02ce24e2001c161169600a45a888330f1a048400a8b010b12000c5ac841b0a762d545a98027169a068c14883ed03ee05a454881551142085403f823d1aaa0b24446402796a22d4c5408b54804b2d2c4198205190a0bd42f88b6a80072d4400180cf16ad000e5aa80870a7e01941eb836b073e16240c1811d018e11e40128161169600a45a888330f1a2c045a981810b12060c08e80c708f2048400a8065082e0b44043853f07ae0dac0128161169600a45a888330f1a2c04189873b0d4e1cfc3f6852b042601f416a8317169a009c001873d0e022ab455c8411040a16ac135851d10ea0b6c105418187660f3c1ba852b0302301c00081e30336069c0c78649088d069e5a98b4b04162284077419b9696190c38987c6823b16240c180870a7e01941eb836b13de0f2439d837506ee14ac1088478804b00945a8406582c22d2c5a888330f1a048400a8065155a2b645ac8181103a2d34012873c80cb019408e8b5083032d642c48183010e0f5c20d853f045a08ac39d8c071aaa1afc165837306e1035e06b836a82c305845ab8589028505860cd818116a60fac09080150a76106c05f802916a21e345aa8b010b120ecc6aa83d907a61cec0d5816110ea110c40882410dc615740d380b1150204ca0d3c0c3024a309c13f87c50f920284419897c83370604391806516aa16245ac8ad916a6050c564825c830316245524173802a307c0fb819a81472d4c54380a2824304845a8415f879e0eca0aacb590a76106c272815482432d3c418878d004a04820aacb4d034e05ca051c5df06b100a60148b4d16a22d4c5408b5480b723fc2a081b080532d445a9818116aa0b94014822507f22d3a014c0a316a600a45a5818103ca05d456c806513622d4401285890ac62d5401383b3079e016c55b8ab3186e29dc2b28229154203bc308845504c1016e0138b550302079456c806516a22c8402d87190c75028e04e86a680530bf415782fd16aa1d240c081e502ea0b9456c8065014626c42c481a702aa00a45c78aa50dea154c1d7892d1522057c49d83b0855f1a9c03c860e80532d540c080a3136200a4371817d055e2d3a17ec0c311610b960f2874b16a5084606382108307003c008818283cb2d5c2c4809d18ee350c217843103070c541194181936a2d620b9cb4d05220fb208bc1730871028e5a98b5501462d3c5a889b507f22d62051cb55030607945a988a1013a1cfc1148561084a162449e8b5706fe26d45ac806516a629dc08b8b53084a1624114893d16ae26d45ac886f06420b9404e856106fe29dc242806501462d4418a8cef0d4e060423e8b4d042601f408683f105fa0cdc374870106a22afc5ca4117935e314c08b810d0e4a1b1a0c1cb55045215842128589127a2d5c1bf89b516b2027403282d103062d4c19082eb0e7e)))) (q (q (ReplayFast.packedGroup 6 0xf22007c00f0e762d5c2248f671bfe370448580c5047e20946168ed9029e162409a8b5908ce3d5418a82451d0e05941ab87870a26120c6ea84b303ca03ec1a1897b012a194c145885506c1003e1b684790d4e07941098b690dc609ac37f820510fe275a006c011169a00940d1829116a61624006800f0066029c05580af0162133425e8133114212ec0b4815b085e11e45ac8233117e1d3403c8d1f16ae038407a40338b1200445a6800d07663a1c6ff80151b8235cc48580c502ca0d5c67e823f104a30b43c3802503462d4c2898f17014602a405980ad03fa04ec27983f909063d9c74e8dd515561e443f4876d123601ac2898e871bfe37046b9890b018a08fc4128c2d1d3a2aac5a6802509e61e443f4876d123604ec0b283570f0e0f5c1ee8b571db20aa4676833517b605a4171819f16b23d5415c82f105ce119c1f081b5006501ae1e280c708f233b40f282e3070a0dd41c082b91dde08c41ff8f0307c20bc419484811dee23fc4c6865700d60bbc3348ed9002608cc14286bf08ce01da051c011169a162400683b3004a16241f483df17ae2d941f9837e80ef3d5412d406b86960b5c09c83bd036e0d7a019c9d304b500961ec8474801f00445a682910346003c2e482010d5a094c5d1841d16b200345a9805b16a229dc4d782770b120ecc1e7848300660004217896f01fa079405d8b0d03360092019c3b307d2301c3a6837f08b9003e0088b4d034610745ac8589001a0ecc1e7829116a62d4423284c3152222844d784a103ca2c34052848307f20f7c3ec855507060dd45b680bd06da0be40e4886f02b623ac0fc8ab10002066a006ce871bfe00546e080111ae6242c062816506ae33f411f8825185a1e1c5a58b4d03462d4c289805b1e2e2d442c4800d001e00cc064889b0dda00d40c98e9d16862d647aa804d15562d5c76c846710de31a41fc83c3078e0f147b383e907b20f740358dd50f2201dc25e84f30fd21db419a8bdb12f6067c32982f104b630dc3ae8b3305ba1d1a03bcb4d034600d444d8b5914ee01345488253063a040c05d80fc80d72d340d182910452097c1128459096a271c05e81c308ca23aa018c5890a7e060c157401196a2162400883b306260c5421c8b590062162400883b3062a0c4c21c8b5916a2004c22b8b568063101422b8b568023016c5a8858900220794218841b16b201ac01886a7041e331a018c06b16a6162400a801103ca106c5ac8a8708ce3d5421784310e9a271c1f58cfd16960f3c1fc8f6700b63c5c6ff8b51078a338c1ee8b571db2134c43780a306b233b410f803900622d2c2fd8a9d106e0ce443c820b029a19b411140319b0e01dc7778883070e0c0466281e308f21cfc10580310c8a01342ca83390d421a8c0ac8a9b151a0b7a03bc5131d3a3a1c6e084ed018a05941ab862b19b225ec3298369104a30b40a787b305e2096c47f8ef7152234dc5ed81010eda24240cb406b96a6162400a801103ca106c5ac8a8708ce3d5421784310e9a271c2898e9d1d0e37fc6e083eb19fa13b4062816506ae18ac5a583cf07f23d9c78b889f11ca21940778d8719860da44128c2d00d6162400884b303c901ae1e28ce307ba2d5c76c82c110e21a5c10f814f020233b477782310f6601ac4bd82f10fd2194c3b68be104b500461ba82f916a20fac5a58563161a2d4c2c483cf00b601dc0078011035a032418a86c714fe0f74184841b05fa2a4418e819b021e066c5a5804d0be200c401c835910d20094192820a821f040c1928d3680ef00541ba82f91e060e1477785631baa2c345a985130b123a747438dff1b820fac67e84ed018a05941ab862b16960f3c1fc8f6700b63c5c5a88077180e2d4c1e783eb16962d4458685630f1e00040cd8833021e19240c781cc821f2d441e783eb161a158c3c7800103362d2c5a9805b040a2a4469b84410bf901de09a8b591eaa119c67680770002227c47289b31b0e0aec163810f0eda0cfc555891b02f625ec178865304b623fc77b845717b63b64009823286db031c6624325938a17f218ec87f064a0f9419c430996a616241f58375062a004400786c707ba06b453f80c905f2158c58683cf07f2016c5a88077113e21fc192803900620134184407792de01da17ccb5707ae021c1c941cd952234da0cdcb4b1066066c336831c80ef2d2c4198b590e16040c1a885f10336073202dcb5300b62d2c5a880770186083405c80b50b12159417c8b57082e1eb403884b307e10d162c4814285f302541f583b2831b1e441e0407780b62d2c5ac841b018608342c4809707a5016e05c80b5016e2d445a98701169a068c03b8b5116a61c045a681a3114617dc05c80b5016e162402d8a9d106e1c341fe803907f21b8417c8239038626bc25284a1076607941e783eb161a063413d405b802a2d445a9870104ce370410684831baa1e444198dff1ae6242c062858906063a741fc8f67104a30b46c38467169a068c451866f0bee02e405a80b71e2e1c642a28b33152226bc65585db00723bbc4a8841d061614243f48f5515ba31fc456836d068a05ec4bd82f10ca6096c02d83d700260a7c0a186c103262c340a68b6c80b700545ab8ed900aa3bdc02d407796b201dc20e43619db22d5c7438e9d1b820df41df876d05e22f6c12d8ef700b508ae0f2815b0aba02f41544013802614fc2c4822b055d) (q (ReplayFast.packedGroup 6 0xa4c04ac28d01b60fd203dc07b16a9024e7b382c28113004c76c814e80f700545a78b4b0bf62d443878a99137d00b600b801516a22d3c2428b52802f005c5a58015169e2d545a8870f002a0f4200bc02d01862cd418a8245012e2d4c0098b5700922d4400a8b4f16aa005c54e888301b201ec07f87d10dae0454208407b802a2d3c1228b5316aa2a7444180d900262d5c180807501e6076c5ac808908d501d60098b51002a2d3c5a9883100f5016e5a88015169e1f440098b5316aa2a643c281d7129a252417687ae802f004c5aa802d002e00545a780750bf601345a8877910620fac0618b350dc212cc02d82170ede0eec58680a11019016e016801316ae01240618b35048a005c00a8b4f16aa01d42f98bdf00b6004c00a8b5516a21de45a7883116ae2c342af82b5148a0d7202dc05b034d01d65a88015169e20c45aa8a9d0e1e095202dc02d01862cd418a8097180d005e0618b35062a025c1f58b5316ae012455280f30ac6005c3a481db126a10445ac86a7064e214403a808901ce03944e384b1093e21bc23582bf085900b65a8801302de2d5a00fcb51002a2d3c418805a8027007c0a1801316a22fac00a8b4f0e1e007c1568b4b106e00b461a81f0805b00540098b5117d62d3c5aa870f055a2d2c1b9866d097e20dc2fd84d6803f34645a88015169e1c3c5a9801307c60f5c00f8a1901960e6c5a5401f96a22d4c00a8b55191a153c1e7807880272d440098b5516a62ed45ac8093005a018c00a8b4f0e1e228454c80951a3206fc197871d01ba1fbc53889c3063e2d2c06183eb003e20c43bc86e10f4a1f7c04d8ba704e6013414c8147111e182c19d81b90226077c46189290de62c1c4fe820b061a04c43da409596a22d5400a8b4f0e1e050c1e88b4a802716240c180950286027c1e780130809027e5a8801516962f945aa831b169e17ec5a9833910fe040a04acb55002a2a645a7409396a200545a78b4d0df2205c5e78b4d16aa024c1eb8095013e2a945a5409f96a2032c0498b55169a025400a8b4f0df22d4c337866d17ce17ec0f88856812b00545a78b530b1204da049cb4d110a2d2c5a98b55169a00545a7825d01963232039cb5500e600b45a68b510e062d4c53f88a100b902466b88b4d05b214240c640839b822dbc13a838a80e72d540398b5916ae020c29c8d19005a2d341eb8b510e062d4c53f8d210302021c211843706d61d341ba83c881072fac5a840779522137a039cb5116aa2ed45a940598aaa01ca025c2d503ee1faa022c46514ee219a020c945028100b60168b5300632d445da8b54805b01046ff8b5716a22d4c76d8b591eae01dc68c8083002a2d3c6c28f170e1e00b46ea87790a92262404988310122026c61c8d7319da1c242978299121630b429a80450252007c4478bf9006201045ab8b5100ee34640418015169e1c3c04d8299008a2d4c10d81bf081a119402e40319ece2b9454989c3138a1b845ce810919fe0bec49487e91d0e13ec0d483e70f120c640184045810601dc68c8015169e26245a887790e1e2d4c5a584bf0cda0a52018cedb16ae0de40c282bd053a0bc4025402d80b202540208b5916a601dc5ab8b51010600545a781bf1a322d54450871d013e2d2c5a98077010600545a78b55026e35cc6c28ced07462a640208b5716a21c3c5ac8d1901ba228438e85131d3a00b40df8f171eae37fc76d81290186103400f888f1ece2fe44e2831f19fe030400d862b185a3a1c555815d0eda00c4022409f802a2d3c5aa870f106e0e6c336850303160814396833280b32d440418015016e02d405c827316a900b60208b5300ee2d5c5a88083002a2d3c0df809f00822d5c5a880771a32020c00a8b4f0e1e0a6404a8b5916a606fc29c83d70f1e1b3c3208b110b4e0b2c138846304362d54128871d13a200b402c409f86662d6204dc01508162d3a04ac72916ad020e0208b5716b20b540fb84370e5207e203bcb5500ee2d6203ccb4f11422d2c0ab8837063609ea03bc07716962d5c1eb8aa480ef2d441c8804116ae005440e84370e52301a020c04117d62d42020c98300ee2d645ab808705222d4c04a8b4f008200544ef404180ee2d645ab809b059e021c46d8b51088e15340b48291169e005411e805f0d5e010403c8b5308ca086c041407980f22d44419827f0d6a071a03ccb4b018601e204acb5108862d52020cb57010e01dc5ac88db052205a42a68b4f002a08f402f8b5101360b3c1eb844716a6032c04a80cb16ae2d642a68087002a08f4244883300820a1c10387c7042e190c34081cd16a9025603c821b08ca020e53589fa80f32d3c03b8b5916ae026c167808711b60a440b4854d002a08f402f86af16a20f5c5a98b4b043603dc404808f038e118438a8bf115222d5203bcb5300ee22845aa407796a60ec44fd406b96ae058c18b82db0e6221ca032c4b513c1016e5a786e10d89012e17382c28067027c1f5808280632d5c043853f07ae035a008cb590a762a645f8833100ca0042012cb4f0e1e318a008c46d14c9003e114804a801b00341a28011001a00940078b56804b00342c480c31669003e39d858901860eb45a68cfb004a068c1bf80bf009211e411586a6801b00445a681a3109235cc5a9805b1e2e00545a88589169633f40068313062a1cec09a8b59001e16241eb80130062084414f874d0706) (ReplayFast.packedGroup 6 0x2dec41d872680a7123419b82a3025501466c280250fbe180404a8c6d009a252c0288c090442048c13c8061023607ec07d849280a32fe45e984010fd20152016ce871bfe00f46b9890b009e14ec0088d1904be37540bb835701c63d9c5a88a930e1e2d4c5db8f571142144c5a6829110623c5c3708b4b19fa267c2fd823f002a08e437d852f1b8207dc61687871d3a2ccc1188aab12f6009c017876d12360ffc17881ef15ea004c0a08f771ef212540e982e1098e2b74676861680572d346908421006a0112013cb4d02d214ec1ca899303421dca008cb53114200f45a6804f02d214ec1488b5110621c3c3708a9300ba34cc3f780dd1386009c5a8870f16a622845498bb7007a2d3402780dd002234cc4e1853b08e21fbc0b4802b02d600b400a8ba5006e03a4072806d052e081c3c78c4d0da900b606183eb0056232476c807302d61c8c0948e871bfe00f46b9890b009e2d443878a9316a622845f8847d1baa05dc1ab8bb7169a03740088d331386324c3f78f5710623c5c6c283d1004a2ef43ef82730dba33fc02686d119da0e844a58149028a051c016801b0412179437988231ece30b41558c95030e087c3c3878906f2101c20040279696267c62588ed006e1e3c02b8026805702fc1f580c316a21c3c5a988a115262edc01e8b4d009e03740088d33138601cc5f88c9308fa05a429d8bf30fde0a44370807100562d3462b81c709b605fc42281d503b2047a015cbbd04e61b7401586d107ae1c8c1db8149028a051c23784e9048500ae061803d169a0a445a888310e1e1b845498bbd04e61b74368804701e2169c0a3820700d21bcc134802b0f42301c120404f96a22d645da8b52807b00f44508b52807b2d44387803d13860a9c5a9403d96a2122c68c870f00ee2d6441886e1152600f453389c7009e17e429d82fd06ee124c12f8b0d1a521d5443c81dd1261013e5498b510e1e00f4533896f08822a4c5a8870f14ce125c1a68eef15262d443878a67138e122c58f8d1900ee3d5c5ac81eb106237fc370807305920ddc24b81e51ece2c3474e800b05ea1f0427b8d291b822d2c67f814702522a940a184ed0b261c8c76c80c5102a33b45a98e8703da0b0452681190a2604f417b812d0ed60664181824704621434124403d94fe2d4a016c2950dc215d40a389ff0f8100a6043853b052205a411e8dff010500865ac8b5100c614ec20a8453002f2d64031839f169a0a6c11b84150a762d445a9802916b20054031839f169a05cc29d801716a22d4c1488169161607440168019004201fc3958057047a13f43c7828704fa014402d8b5511421fbc067816d023a089a016c017169a2d645a98063082a14ec5a8802d007a22845aa403d96b205cc00a839f00ea2c2c14d84150a760a440b4805d08b6014c0378937123219341518b4b0f821f1407587fd025e0a2411e40298abe1094246878f009e00b45aa88a116b2105411b855f0a760a6c1cf848d084a1e3c0278b55152205cc148816900ba1c64037848708c60b440668b4b01860fac0ce803d006a301401483dd00e20f2a027c015052205a400c802100fe013c11e84fd10662d54143805f00a20e3c37988a1152234141c68171079e0f7c0ca888908ee11ec02680bd0d6a07ca03ac1d112de1e2c454805280c72d440b7801680b7030c61c8b4b023a05b200bcb4d16b20054148816916ae01cc043854d002e106411e805f11b500b65ac8465107e00dc243401f95220d4a00bc1cb16b1004e7778b5507c2096477b826c8017002c00b858916aa004c5ab800b1a3231145a8812116a60ebc00a801f045e2d6a00fc15504e5005e0058b53002a2d3c5aa8d1916a21c3c54c8573092e2d4c5a88015169e1c3c0058d1916aa2a642b989c311421fbc41887790136262413981471959002e005802d16a62d544508b51002a2d3c00b856300c5005e5aa8017005a2d4c00a8b4f00162d445da8b59003e12d40c080e3138e266a00fc015169e2d445aa8017001600b43878a9916a60eac3c7801316ae007c5a58049114208a402d40638fa201d200fc00b002a2d3c21a8b52801700b400a801716aa37fc6c2800b185a0e8c5a88015169e1c3c54c8b530852158c11483aa80173bbc00580131db237fc5aa8b530a263a74044801f04ae18ac1a1400b802a3614005401f805a007c4e3813f00f62d4c0098b5700922d4400a8b4f0e1e2d544508a99138a270c04b80630af21d643de8273044a24a2031c02d1e2e2d4400b8b5516a62ed47ab897b16b2007c09f807b1d0e004c5ab804901123bbc0318015169e1c3c4508a991db2144c74e809f14822c7c04a87b305e207bc47f8ef717b61db401783ab06422c3441086e106b9027e6b9802d1e2e2d4400b8b5516a62ed47ab897b003e271c5ac8337138a01ec743812901123bbc00a8b4f00263b645ab8dff0a26361474e831f19da33fc04f8d73169a2a941ec80c3075a04a45a88015169e1c3c54c8dff1b0a2d4c01782d30756157410e409f87fe1db41788bdb03de3bdc4e988ff07c2211c1d48209192a08946ea409796a200544188b4e803f00b474380891dde3c5c5a88b5300262d5c00b8063002a2d3c3878b5511422a6476c85131d3a1c74533840309ba2c7c5388b591eae25ec04b87b305e207bc47f8ef717b61db401783ab06422c342af801f10621de42264097969e))) (q (q (ReplayFast.packedGroup 6 0x124c5868c37016a25bc58c8b1f1b0e14240208b4b023a04f42cf40039dde0ffc1788af5000605040098f771ef2123c5158a31092a0e9417088ff15ba3bdc5f78bdb18da3b640a18cfc80372d640078beb1a3200b200bca7f000e003c5f58dff1e2e2ff458c8b1f1a3202d40088b4f002a37040a98d8700e630dc00b8dd512de006c29d80e31ece2d5474e8a91176a144c1538d211eae124c2468337161a007c5aa811d05ea04f4500401f969633fc06183eb154e2a940248369044e3b6441283550f223a1c0f683db185a0b0455587e9003e01cc1eb8e871db21db46348334803f1db44bd8bdb033e0bc457a8141091e2fe401f812a80372d645da8b54802f125c1538b54801f003c5ac82e916a9003e00d82910036003c01c88a116a9003e00b800700e6003c0b78dff00222d3c00a853b1baa083c6e0815302d2007c38182671d0e209421f8c2d0f0e008c5a780151b82099c3c88d7306161c7a011c0271dde15040118ed9010e20741eb80310e5208f46038421009607d40478370804f0cfc2048ed90f120d0a00fc011169e005c003800f1bfe02d44b78dd5017600546e08d87189a33fc1b48791003e1c7c67680d2803f01cc6ff801102a62d3c00a8dc11b0e33fc1b48825185a10fc0d48b551d3a144c63f88cb0079006e00b800700e6003c6ff80b512de375405d8011169e00546e081531b0e2d346b88703003e313474f8ced169633fc65081e703fe0244094801b1d0e0d5407683e705621db4196833480471e2406f4017800e01cc007816f1bfe00445a780150a7602d44b78dd51b82054c6c380170186032c61c8c5d169633f412787030fe619241b48b4d1ae63a1c3798f17104a1e44424816900de31b43458c2d07122fe41f38011169e2d344248e8700e605bc00a8b551d3a2ed4289876d1eae246c0118050802f001c039800f02de00445a780150a7602d44b780bb004e2d34148816900521924626883300de1bcc00b8ed9010e0f5c11e828705060b3c5654017969a00445a78015052201bc039816f0a7605a432488330de61a2c5fc8dd51bfe00440a98b4f002a37041338825185a3a1c3c88d73169a3c5c039816f16aa3a740a78bb50a263d5c4bd801705e2067c5ed876d06161c7a014c011169e00540138e8700e6003c0b78dff02a637041338825185a2d344248dd50f2235cc6c38cff18da0e241f382911e2e2d5474e8a91176a144c3b6891b005201bc06e803680532d542898d730022361c5a78015169a21246ff8029064619841f0402980222d3c7ab897b00e6067c1788017044e2fe2011cbdb06463b641f0808707ae00a401182cf03d100e60088b4f00de00e402e405192f6067c178801780222d3c7ab80170125013e5a6846514ee20fc0838b9a804f007c5aa400f800e003c0138b4d003e2d5201ec91b0669009e013801f16a9009e1078011169e11f424b8421006a2d545d28a9112b9003e0b78072800f01cc0b7801102da001c01e805d14fe099c0a98b4f002a37044128a7716b200e429d8b4d02d2011401a846503ee2e6c210883f011a0a440138d4d00963b64743802f07ce0d6c0e286250352003c5b78849002e3d9c6b98f571bfe37543c78011169e00540b68dc11b0e01cc78b804f0fde2d52027cc4d19fe31b45f78add030a0fec19a819f12f60bc457a81410daa2fe201ec8a116a9001e68c80068073119453f8036800f00e467f8b4b02da2fac6ff801102a62d3c00a8dc11b0e0da44128c2d1e2e01cc5aa8e9d06062ed42898b591eae013c5f58011169e00545aa8bb516b214ec7ab85131142054c6e08dff06063a744128c2d01863c5c58c8b1f00e629fc1538d210882177474381ed0ad22aac47888f3075a0c146ea82cd0f221fa43b6891b066a25ec552814301c612341ec8ed91ece001c5ed803c809f2d346b9884903ee31b4743802b122209e4555876d12360cd44bd804180222d3c00a8b591d0e2d3414d81f70522030c1d683ed03ca01640208b590a760c146ea80c3075a0a6c7ab8b550a2637fc78b807302862cd424683371db201c45ed8b37033e131417882b90922000a020c07d180d00f62078140807300e45da8b5480733d5c01e8beb00222d3c00a853b01c63d9c0168833084630dc6ff816d1b823a1c5aa8a91068230b40278b4d03ee00e43c7896f041a0e5201cc02b0592124c0178b0d00723c5c74e8beb1bfe00440e2835716aa144c315807315561db448d833512f620cc0b689c5088229041a88d230bd60ffc6088040807302142328045166e00e401a8aed03f21b7c03888870fb20eca027c2a70e02110201ecb59176a2d52016c22906410046039801102de2d42013c067195100465aa803d1ae6242c5a68b5110621c3c6ff8f170dc22a4c0398291009e14ec5a98e87176e144c7ab80111a322c7c58c825f01c637547b3817706ae00b406183eb017e2a940a18b351db23a74005862b1b8203140288d731216002c6e080c516a6144c7438dff0a76097c6ea817706ae3a743158a9316a21c3c5db8f57169a0a44039899f0bf62ccc3a982391dde08640138cd9005e25ec3b68bdb1dee23fc0f782f10f66053c61682d90a5d014667f823f0a5e1e44616814f00a202fc1f580c30a76346412f8b4d053605a41488b5110621c3c11380531936078407c40538056123424982fd066e0a8c0298125161a) (ReplayFast.packedGroup 6 0x1c0058b5100e602740008b5707ae0f1435382450306017424c8c8d169634bc043800d083e1bdc5a68b4f0532239437c8015106e0092001cb59000e2d445aa8073013a00045ab83d7078a1a9c5a9818300ba12640018b4f02fa012c2598c791699000e5a88b55009a2d4a000cb51002e1c0c5aa8b5100162d5c5a6800d16b22d4c0268007001601cc0008b4d19de109c5ab8b710e9a2d4c37582d105d600345ac856707ae2d3c3888a770022289c54f800f00c900065a880170e06002c5a88f1700262d5c0008dff018633f427680c5002e00244128c2d1db6053c188830308123bbc66c82f105e600647b38b4d001a00fc38783d5000606ea000cb5516a200645a980c31696000421a8b4f00362d64008802f006e159200cc05116a1005e5a8801d01862d2c00b8837169e006c00c8b58803b01445a8401b800e0324063801b00e5005e5a88051002d006e21b88c4802f2d5400b8b590c762d4a00ccb550c762d4a00bc00b004e2d5c043843700a900560288b5080273704005400f821a2d6401585c105a200a2006c3a7000d00261b4823f1b0e1be46b9400580320074002400796a200246c38b55000e01345a9400796aa361402c8b4d16a2001c0d18d8716b200842608169006a171c00f820303aa0764050800d16960fac5c6400d953a1b8441885fb00360aca004cb5100a2017c02c8b4d00162d440318b5707ae00340318b5700be00245a580c3191900365ac84c102d215340068059169a05a41488b51002a1f2c02b8b4e801b224c5a68291002a011c02181af187100260078b510026017c5a88015008200f4005806316ae021c02c8b4d00760f5c148800d097a0024065810b029211a42a7802300b606f41f4804f01a2049a004cced00b235cc284800b00c2018c76d8dd51bfe2d4400a8041007a017c5ab83d7143233f45a688491b822fbc03381af001a3a1c1bc890b05b21bec2978c2d06b6021c14881791eaa1024419817704c606a478b801700121c645a8400980723bbc66c897b06220bc40048b5507aa045c2f881a511ae00c4082834680271c3c5a7400f96a618ec5aa400d802a01045ab83d7001e0c3c0248081008a0012004c3d714322d4c0078a5f14aa12942518049079a004c00683cf16aa236400485d103660cf2033cadd08563252031c03316a101866e080591ae60b645a68dff049621241be405f800e2d4202ec3130f59016e2a68d0d00462d6202ccb5116aa012c5a94057887a010404384f7039e337202ac74d186a1e3c37b400180020c1a029c00100d501460008bea809f0004219404d80020b92025c00106c50126000844a808b000404540418002122201fc001047500f600082fe807300040c4403780020a9201ac00101a900ce000816e8063000411a402f80021152016c00108a100ae0008412805300041b3402780020d22012c00104c1002600080088047000434e401f8002085200dc0010361005e00081aa802b000419540138002117a008c00102cd003e0008160801b00040af4005969a1abc1a740039b0e0da45a68d73000900065a8800100062d4a002cb4f1b0e21241f7400196aa00042c48b53000a120c064831516a20f0c45883cf00f100160068b54800300045a7800d16a900062c48b5116a62d54006801116aa162400583f9001a0014000858916aa2a740068b510df200545f683f70e760eca000cd73169a3c5c54e8f6716a220c41898315022210e42338b751eaa3bbc3878b5500022d5c74e8b530a2637fc7438dc11b0a0ee41ab862b1db23754485843b185a2aac0a7800f12f6194c1e8873717da2d2c67f804d018608fc636894b04120d82008c3b3079e0fac03c4005802216245a88b55001a00142418563062a03240198b5316960ed403c400596aa00345a78b51000a17cc012400596aa00345a78b510e1e004c5ac8c2b0022002c1fc8f671dde0ea45aa80011db237040068d8507720adc6ea800512a2351c6ff8c2d038233647aa80151e2e25ec3298b5702ea35cc5a786e116a220c454e86710b120f445f68b4b19fe0ecc05f80490afa31b418a873b029e0d8423c8445167e1aec0a8814b09a100565ac8b5507f200345a786e116a220c454e800116ae162437c824d04ca0d941508b4b0eb62d4c4378a87114201244d085d90e4223c44698689147a2c1c571401396aa00345a786e116a220c454e80050b12106c17e83f70846079439d822d161a0b1414086f90e6500461fc8011169e2d545a8801500262d642c4802c802b0d34137401396aa00445a783f916e900460068b5480032d44000800316a500061a28b4b0b12060c14f8b0d001a02645a78a9d16a20c6c37082f504e6000443f83f1073a0a3a007c0df14a60642003cb53000701cc0b78003114e270c0008011169e00545aa8a91176a2ffc5ac8a7f008a14ec5a6803516f205a40fb8c0700ae315c210804e8007000c5da8b5480073a7400d8dd5000e003c5f58dff0022054c5a780151b82005c1338825185a10fc5ac8e870f0e00847b38b4d053614ec7ab88491ae63c5c5fe8b19163e34641078d8700e62aac5aa851300561234164802f0eda00f448d897b00063d5c0078f1700e6001c5f58dff0022054c5a780151b82005c1338825185a2d647438aab1a322ff46b9801b16aa144c21f8787041e00ac164802f0eda00f44bd891b0a76)) (q (ReplayFast.packedGroup 1 0x2c0048b4d16b2004403980030b062d5c0008c8d07ae34bc652854f07d2021c5a9807914ee128c25b800500a6171c1bd89e0801300b45a940038006) (ReplayFast.packedGroup 0 0x16a200cc0058b57000200345a6802d16a500065a88b55000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88004000000008000001000000000000000088450000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88004000000008000001000000000000000088450000420000020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88004000000008000001000000000000000088450000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 76, 78, 82, 87, 91, 156, 183, 218, 231, 235] 0x88004000000008000001000000000000000088450000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
