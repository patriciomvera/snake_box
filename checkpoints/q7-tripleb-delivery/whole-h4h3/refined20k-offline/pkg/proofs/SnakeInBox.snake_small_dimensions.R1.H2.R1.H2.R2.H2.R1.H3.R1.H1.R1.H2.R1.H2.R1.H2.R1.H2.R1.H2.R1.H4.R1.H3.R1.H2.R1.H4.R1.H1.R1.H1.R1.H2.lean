import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61d439853) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b736c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c62ac51883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a224447889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd259d338)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb2d5e2ba)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe9dcc252)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21e434867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xcad8e240)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e2744d893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c124e)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3b47586b)) (.fork (leaf 0x16a2744a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x126645274))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf1ddc256)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc758723e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3746d89b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x114621440))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b889) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12789e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba35462855)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13625449883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd5da4346)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb6d66234)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x110a1f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x148860))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xeddd4254)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 10 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee39c71867)) (.fork (leaf 0x19e27c4888f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xced96242)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1be36c6b8d3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe6dc638a)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdcdb224a)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846c8d1)) (.fork (leaf 0x18622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5a034)) (.fork (leaf 0x1be2844f88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf5de4258)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d639c71863)) (.fork (leaf 0x13623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f80e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc31853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622b4558a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe05b9370)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3646a895)) (.fork (leaf 0xda1ac3284d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c54869)) (.fork (leaf 0x16228448889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd45a1246)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e43a839) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4d62234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2744d895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12a824)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x10f18d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x121892)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1be36c678cb)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe5dc4250)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc33863)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2744c895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdbdb024a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043f861) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4e01c)) (.fork (leaf 0x14227c4d897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf3de0258)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1c234467851)) (.fork (leaf 0xe21a433829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba1340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x120810)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1a2334648c5)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3345686d)) (.fork (leaf 0x1722844c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf24e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2b452825) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239454869)) (.fork (leaf 0x1a626c49883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd7da8248)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb8d6a236)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2744681d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61ac3184b) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c728c9)) (.fork (leaf 0x11018f) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xee1cc33857) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe7dc838e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021c434851) (leaf 0x110619430))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x115195) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12681c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d639c728e3)) (.fork (leaf 0x13224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11e80c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x72064)) (.fork (leaf 0x1be27c4d897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf7de825a)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc4581300)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23646a899)) (.fork (leaf 0xea1cc29833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdfdb836e)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43584d) (leaf 0x132834))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x123816)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11a804)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xeadce252)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c718a7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xcbd9031e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ea1d439865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x114a27)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x10218428821) (leaf 0x128820)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd219c32863)) (.fork (leaf 0x1622a453889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12589a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be36c4f85f)) (.fork (leaf 0x2022043f87d) (leaf 0x13b846))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbcd722e2)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c828)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a433865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10213d) (leaf 0x15222414809)) (.fork (leaf 0x1822844f89d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc7d8830e)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1722dc5a8b3)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3945686d)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe24e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23a472869)) (.fork (leaf 0x1a625449883) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x124818)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2544681d) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xeedd63aa)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x131832))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x122814)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1da3ac728e3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe75c738c)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c436869) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22e454889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdd5b324a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x202384688a1)) (.fork (leaf 0x18624c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x6604c)) (.fork (leaf 0x1be2844f81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12d8aa)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c66891)) (.fork (leaf 0xe21a433865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14620c11803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea394718c5)) (.fork (leaf 0x15626c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xc658523e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe0dba372)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1b43284d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a22c448889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd55a3246)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb5d64234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2844e895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xecdd2254)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ae35469853)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e2444788b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xcdd94242)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe65c5388)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023e440879)) (.fork (leaf 0x1722a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdc5b124a)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x116a2b)) (.fork (leaf 0x12622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x5602c)) (.fork (leaf 0x14227c4b81f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf4de2258)) (leaf 0x1de37c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a433849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844f899) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc9d8c240)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d439855) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc024e)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1161e9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd8daa248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f43a83d) (leaf 0x125643484))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023fc60881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf0dda256)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x10d1d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c629c51883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c72869)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd1d9c244)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1298a2)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c64859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e2644b893) (leaf 0x145683286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdedb624c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ce394718a3)) (.fork (leaf 0x19224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4781f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d639471863)) (.fork (leaf 0x1922a444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc3d802fe)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0xea1cc31833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdfdb824c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c62cc51883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14224446889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd2d9e33a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3546689d)) (.fork (leaf 0xee19c2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xea5cd252)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844f891) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2b44680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xcb58f240)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1de39c678c7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe45c1380)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x20238440861)) (.fork (leaf 0x15229c52889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12581a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbc5712e0)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x85)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf25dd256)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xd219c32829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239462865)) (.fork (leaf 0x15a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc758730c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac568ab)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644b889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe25bd24e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3746a855)) (.fork (leaf 0x10716d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16625449883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd65a5348)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11b806)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ec3786b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xcf597242)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21dc33857) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1d239c728e3)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe75c7250)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108a0f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb2362)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x2023846c8a1)) (.fork (leaf 0x14624c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x5b036)) (.fork (leaf 0x17e2844f81f) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12d82a)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d2394718c5)) (.fork (leaf 0x15623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11f88e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a899)) (.fork (leaf 0xe618c29833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2c4568ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe0dba24c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235462895)) (.fork (leaf 0x1da1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a228448889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd4da2246)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e42c839) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5563234)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744a88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11318d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xcd593242)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac678cb)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe65c5250)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee35c63857)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c440871)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdbdb035e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2022043f841) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x4f01e)) (.fork (leaf 0x14227c4d88f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf45e1258)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e234467851)) (.fork (leaf 0x1d21c434867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844f899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x120890)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba354668c5)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b22844c889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x133836))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d452825) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1a62cc49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd85a9248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x125643274))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1d61ec3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde19c17827)) (.fork (leaf 0x1c629451883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd159b244)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1cc33837) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb155b2b4)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x129822)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b899)) (.fork (leaf 0x1021c434831) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b4558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x117195) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12689c)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718c3)) (.fork (leaf 0x15224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x79072)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d639c718a3)) (.fork (leaf 0x13623445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4d82302)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc29833) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b924c)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b435865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2a4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c64869)) (.fork (leaf 0x1a224446889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x123896)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e43b839) (leaf 0x139842))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4561234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xeb5cf252)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21c434865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844f821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c71867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x121812)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ea1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1ba36c668cb)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1288a0)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc32863)) (.fork (leaf 0x1722a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a25449815) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdb5af24a)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043f879) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbd5732e4)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x87)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12c8a8)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c234467891)) (.fork (leaf 0xe21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x10813d) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f89d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc8589310)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1be36c6989b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2ec5b8b3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722644a889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe2dbe37a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239464869)) (.fork (leaf 0x16626c49883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x124898)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb8569236)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12b826)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x122894)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac738e3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe7dc8250)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c436851) (leaf 0x110619268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3345688d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x114195) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdd5b3364)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf75e725a)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x18620c21803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc6d8623e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12781e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba35462895)) (.fork (leaf 0x1da1b43284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a472869)) (.fork (leaf 0x340580a012223846010) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd5da4246)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x10e1dd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6565234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x10ea1b)) (.fork (leaf 0x1422744a81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422744c821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c638a7)) (.fork (leaf 0x19e2444788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xce595242)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc39857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe6dc6250)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdc5b1360)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023846e8a1)) (.fork (leaf 0x14622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x5702e)) (.fork (leaf 0x17e2844f88f) (leaf 0x14a864))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf55e3258)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4c821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xca58d240)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14585a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe3dc037e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2644a893) (leaf 0x142854))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd95ab248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba56d236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e470881)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149862))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xf15db256)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235469895)) (.fork (leaf 0x1d61ac2582b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde1ac1782b)) (.fork (leaf 0x1662ac51883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd1d9c336)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe95cb252)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b899)) (.fork (leaf 0xf61d439863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdf5b724c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc357f23c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf95eb25a)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ec04481b88b27044c08a844a8b2326f424a458f897e12322c6c829105611122c0c48d0af70bcc178843e87e727dc42d83f310bd0ba64f4837d00fa039a173c2e905ce10fa27ec82709f915e616482cb089515de73f8e8e89ef13dc669457589ee33422b8c4f7199d156e27b8ccc8ab313dc665447f88fe2fc22abc47f17dd155623f8bec8aa711fc5f5455188fe2fa2253c4a717c515362538be08a97129c5ef4549894e2f722a3c4a717b513262648bc68a8b13245e2454389922f0a2a0c4c9178114fe2648bbe8a7b002c5db453b89d22d7a29bc4e916b914ae2748b5a8a4f13a45ac4525898e2cf226ec4dd1659143626e8b2a89c3138458f44ed89c22c72250cb0f09da1284580450b89da2bf2284c9e70a6d141e4f185268a0b278c292409593ca0252281c89d15522282280c9eb011e13fe1cd810489fb236444d42ef85de10fa27dc4590aca20c42ae44f9821227aa27bccc70002332227acbc90cb22f2a279c6f50dee1be437d84511046209450344f1830e27ba275c9eb020a00c4085404d93ea0ae402682c089cb2cd459b84cb8ae227c2049c58d012627ca264cbbb08be2ef2253cbd717b205560aa89ee893b2fcc5fa848382e227ba23fcbe508e22f9a080cba7174a2de451b8b7a81eb2e3c07a8b908017002c5d08b8f172211ec00584e709d22e840808b4f16be2dc400584e9098e2e840808ba3170e2e245bc8b7b16da2d742788b4c88f72d8c51a8b6482032e445c78b4514522d1a005c4f3020213a45b084e716a613945a184dd1666120c23f849d094e132423d800b1d1a3a2c561400b80162b4223dc47b15bd13262648ae8894f129c57b449d893a2c1a23fc47f162d120e2658b24820313a427384c709ba13845ba8b7716c62d945af8b4f16a22d145a38b3f165a2c7c08084a109062bfc5808afb15de085c5764101961e2c24585810109d513ce27484e7098e2e2c5c68b7916f613bc5b88b5f16a213c659e8b3514462cda277cb7b16f22d8c5188b6489db13b4575845315d913b62418aee89d717dc4f544e996aa119c5ab44e7898e13945a044c789ce13a426384a109062c445898b0b15fe2c0457d8aef03ee2bb2274c4e11641139e26e8b2e89cb139427084cb1645139626e8b3089c32c640018b1a89bb2c9c22c8b28899711fc2638b1488ff127423f8b04893b129c24e8af4894f13242538ae6899313242658e8b1d122b02265c00b159d132623d8adc898f11fc2508b0288ff127423f8af2893b129c24e8ae4894f129c2638e891d0e2afa263c00b1599129e23d8ada894311fc2418af088ff127423f8ae2893b12742508e871d0a2af2250c00b1595127623d8ad8890711fc5708483093a3a0c7408ab8893b002c563448388f62b5223fc47f09063a147418aba8907002c564447f95ae11ee4f28ad2801727845624009801229c40054479801229bc0054477801229b40054475801229ac00544738012298c00540078012292c0054005800a285c0034471800a28540034467800a284c0034003800a284400340018002283c001445f8002283400144598002282c001445380022824001445193ce278c501444b93ca2784500444593c6279c4ff443f93c227944fe44378016277c004443580162774004443393b2002a218c9ab001510be4d4800a87fb23d400543fb91e6002a1fcc8f100150fde3cc800687eb1e5c00343f38f26001a1f8c791000d0efe3c68006874b1e2c00343a38f12001a1d0c74f00050e5e3a6800287131d2c00143758e8e000a1b0c74500050d66339800686af19c400343478cda001a1a1c66b000d0cfe3338006863b199400343198cc6001a17ec64300050b86320800285a318fc00142cd8c7a000a162c63b00050b0e2ce8006856b166c003427d8b32001a13dc597000d09e62ca800684ef164400342758ab2000a139c557000509c62a9800284df154400142558a9a001a126c54b000d092e2a48006848b151c00342438a8a001a11ec543000d08ee2a08006847314fc00342378a7a001a11ac53b000d08ce28680028463142c001422f8a12000a10bc507000507de282800283d7001c281800483c3001c280800483bb001c27f800483ab001c27d80048387001c27c8004833f000c27b8000832b000c27a800082ff000c279800082f7000c278800082cf000c277800082cb000c276800082c71384004416189ba00220afc4cb001105761d1800882b709f4002415984f600120abc279000904fe13b8004827b09cc002413b84e2001209cc26f000904de11e800081c708cc00440c182ce001205cc165000902a60b18004814f058400240a582be0012051c15d000902860ad8004813f0564002409d82ae001204dc13d0001026609d800080ef04e40004071826e0002037c0a9000901b6052800480d3028c002406781420012032c09f0009018e04e800480c3026c002405f8132001202ec06f0001016e033800480b30194002404d80c60012022c061000900d602f800480670174002403180b60012017c035000100b60188000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x33cc0028cf48eab34043de8d028e9f1d3c4f58dc5073e370a3a7cdc311d637123a6ce2d089e38ba252c9fb1c9e1294726474b9cde11e4738453b9cee002473c45378a4a2dcc29d874509ce2d3a292c5370e961394292474b8e8a2d32272cb3513e22cdc272807d13d11d26673826d19c906e60dc89f28e8f195c36b4745968a02445a3418b974a2e9c31a862f08a1061e28985dc813f27bc0c3809f03151d0e228846708951d063ae87d88e7f129424b47358df21bdc2e9472f80020a243974733933a25fc4ba472f848e08fa395c977155625c2391c6dd13e11c7e32b86dc884f384c2138e148b4726144ba441b8b46144c28742d785ae203c4fa433f9c26106c70a431993e20cfc18c86d88dab1b544f8471585b20b4c225470d9b12362c189888d13ed0bbe17582ee8927124c4fd4709867204ec19e470384d60ffa379c8ff12021112350c6a113d909de4f5860904ee1b4e3098450809b27d4160804d07de0f9c0ac80a70895178e2f189e88da31ec43db844480af015c4f746cf8822104c22543cb816e02ec21f43c987960f2421f427793d6182413b86048d7708041058a490e211ad642d89f68d63128c1d984988d572224447845087630ec44b7444f889e262c4fa46a3890a12040ff40c793d6022c063810a8d17098c208866b881228ec201465b85be1aea25ec8d311be281a01dc10f08a200e60028592805718dc31c8a0680531ad43588a06804f1acc35c8a06803300e401d802b003227d44fd89e909b222e43d48664803300d4013802913de0064333431d8f4a1112138c93f1286281a086c907120a1112022cc29187500f608689ea805700a401580390076006401a8045007a000c0138453097a1a2c4f489f513da262432d866b063a27cc4f788b90cce1aac338873d0d9e1a8c222858504e21bca35ec86313ed1a8e4fd84b90c5227dc16f80978756025a345c9e913da196c4fa88b913121a2c2d385df0f5218443e987d115321142345c66713dd10a62148a048ce327bc0c88a3b0bad19ae35e89ec8ccf27ac111810e8c8738f423a8e3e8c77290410044bd808a00ac01389ef02a608740c84375843a19321a5c3b3092d0c4e6c4834b1b150b167098e15128e2524228427993d608b4087422788a21d7443140938b4e27aa048c091012627aa109cd5d1ae106de6e884731ba506d672c82128033006401d89f5007227a401a8027005227bc4fd81b509b2042445c87a90cc904264f58223021106d6014803913d200ec4fa8019117227b44f78035008a00f401580270006114c1628667036e196c31d8223044e27ac04988e10b4e177c13c89f313da27d44c486730f4227ec321831d036a1b3c18986f30dd609c422283750c52228c4fb84bd05ca0eac246466793ea27b44c489e911721e843e988070e3a1b4422882790b66177a321c9f50ba61e7c3e9463b804e00ac02289ef032228ec2eb4623877a12321d0ca5f09290cbe37989f286430ecc247431393ea1f4c403827d0c750b164fa89ed0d56188c11189ea836f27bc10e8191036e07fa10ac6711cc5084e3388e6082c31a2c4fb40198d46006401d89f5007227a433589fa8207169c2ef40978946125a04ac3a10589006601c89e9007627d445c89ed007a26243848003005200ac01e803b007227a433386a30c8627d419089fb13da2624189832f13de040c049801b001a1b4c38184510da2196c3868219043a089c18e8095012e006410a81b50402124c0b082128e1b27bc022802b004e064451d85d68e131ea43e841b593e606d437289f08da327b438e86d08e0715a44f846e58dee1bca369c7610eba27dc25183008da319fc1a1c9ed0d420d0c34f46cf93da19ec323869e8d7b0d5c1a3869c863b0c744f646ab8d5627a2321c6a313da00ec01c803d13ea27a445c865b0c851aee25184908cd7136433546ab9172196c32146a3944e27aa345c30314a20c12343c9ef08ca175a33ace13082a3852339c9f50fa22a943e746719cba11dc72f46238c4627a218ec319063a1a72335c8b90b4e2394335466f91721992336c9890f4219fc4b946678cce27ac01c89e9099627b401d89f5007a22e432d86428cd71ea444f46438c8627a2334c5ad0bb9199e022802b004e27bc11189ef0bae28ec0c8464d835207fa311c8b90c9a1c743114191832227ba332c5a70cc7238444f465b8e4a27c213ec27d068e1142314c62913e919364f4820309f21cbc321c5dd150a176a320c2b508a10b1616284448c7f1fec55287f88c7b27a438e86228c7727b44fa869d0fa60d5c2e9459b8b3627da319c40514ae101a318c7a112e518b63d48972899b11dc266462193da1c7433f86208c5712444fd46298f3a189e3ab87d08c4727a445c85b30bb918864f6851f13121a7a30ec287050210fa30dc4510ba61de4400407d80fa15cc4fb460f87ce0fbc05384110895182e4f7815308c213c22cac2910b2917be0a983fe8bcb1aac35885988bc3117c325867b0c8908261048a45040517661a483450895175e0c589ee8bab1ff455188008ba72034403845082eb135c0d8817503fd17464fa851d101a1f522e7c3ab093117362f089e88b970ef42e4c4bb0919168646888db140d166643885988b3b22c44548a0685ef0bdc17c843e8b370fcc42f859990ea11422cbc5e513d11656145843e80f301e436b408993e6) (ReplayFast.packedGroup 6 0x20942ac8769193e1e1465747698ed232f2412cc89104731d4410cc5f103f312440bcc390ed7309c2a8cc150a8f1274602453f975613b224ec74d093a15442a38bcd175214fa24ec49d17ed1d365c9874b96ce2df2272cafb09c915de57c84e48a7715dc29d874b1ce914ee29d8e7c8aef15dc3a6874b1ce51d3629d8e7a8c87190c71d874d1c65190e3218e428e8b1d1471c874d1c611d163218e408aeb15d43a78dce8aeb06dc6ee45718ae21d3c6e64571836e376a2adc55b0e9e37222adc1b71bad15562aa855b0e9233c22adc76119fd15563aa8d0c8aa7154c2aa874919dd15563b08cfc8aa71d54685454b8a96154c3a48cec8aa71d8467d454b8eaa34222a4c5490a961d24675454b8ec233e22a4c7551a0d13de27b85490f0a32da2a4c769198915062ba85410f0a32d22a0c7691985149e2b885270f0a32ca293c769198114362ad850d0f0a32c2286c769197d142e2858555016a2f442a5450b893a2fea276c4ed0aa615242a08bce89db12745fc44e58a4e1d14272850d09da142c3b545218a42010c4f447719b6a36cc3b88db306fe36d23b8c8b513ed0e7e475839f13d500ee2c589eb0122160c01d458193f612e42c0475193f612fc2c0414188be05ac0a781408e1b36246c5870d0ee1196e00087af0efe1d42318c9890c6114d625c8534869727ec251834a892f27ec16f84a30cb6291424b480b8cb627ea20dc453083508fe0008247075a08fa404c45f02d205440a047f792fe266c4ba42f593f60bd42c745cb8b9627ea3fac5c30d9213ea087c9eb00b200cc08745df8682289c19d459793d2177c53e85968fdb227454488a48dbf080451e82048dbb27c436f8a7f0db912464fd8497148a1242055c4670155125624a89fa891b12344fd47eb892e27ea378c6f113e51bb637689f28db71b6c4f846d98db227c23f4c6df13e11bbe37789f28dd71bac4f946a78d4e27b217fc2ff13ed1f7600087508fb311d44d6447788ee27323cdc0050f35137e23c84de81d703ac4f445dd8bba27a22edc5db13d11f5e2ef89e88b3f119c2cf47d590c227da3e9c85d13ed1f46000823e8f9f217c4fb454f8006153a3cbc7d913e91a963eb89f488e7117c0a04301860227da181c30313ed0c1e18389f6874f11cc1d34305860a27da33bc4710ced01ce22c807281cb03944f440ef81de27a2073c0e713d103a607489e881db03b44f442b9857227d201bc453006d06360c689ee856f0adc4fa427f800a09fa23ec47508f906260c489ee80d7000c035464588be19120dec1bd13e506fe0df89f2837706ec4f941c1838227ca15fc2bf13e90aee15d89f48d3b1a744f6469f8d4a27b2306c69f13d918263e889f48c0f11e44ea46058faa27d2004c00913b5157636b89f0820f041c4f54105820a27aa247c48f13f5150e22c855c8a5718144f545238c1a27aa271c60713d5138630489ea883b00242714417882e10745024043808627d429189ec816b150c05a8baf17622e9c5d281010a5602d45d78101174a2e9c5d8861913d62e445ca8b7f09c22d8c0678b648a5727a408d89eb171e2e545bf84e108f72d8c2e08b64816b1e5c2958b91171e11ec2958b8f0f9e1e5c05a84e117022d9c293874509ca1434276876b0a162be450d8afa8f9f14ac5c7879713d22dec5bf80b509c111ee5bc8b7f08f6138205acb63016a2d923e6c8b30b66140a3e4c295053610fa3e3c4c302a613223e2c9e90e3215bc2e647c391362a9c45047c193d608b402781048f7f23843cf8800876f0edc21f44d38012134c271410b821627aa3b5c76b161914ae2958b98894b12947294799894a39423cbc52b173513962728b388e8b1d145a4479593e6023c11681b88f2727c42b6878e8f231f4c4fa478f93e21be436d478d98e21bf4639478b93e21bdc32886de8f13362443b8d8a8f0f00142254785995a0884655477598fe32046388c7318ca291c62e47739a72203c69d4771910e281a374c6e913e50af615e89f48edf27a40738a2d01c914d613584088583054c203407793ea0b0450c82bc80e301dc03884f080af015c29a89ea8edb2614395474193ea15b4462873d8ba61d042284703819a1364105418f831e27ba2b3c5650ace15844fb89e906da039a2f4c87310de281a2e4c5c913f515ce2b785730b8f27a40778a1901d514f612984a307cd14de26181b88a4b145c3e8422b8cf61a042224221844208ac4f9873d13d5143e0d981b1087d13be2c5860489d31a0c342844489cf0ecc22483e6899311ac38144c788a6143a253c9f10dbe2a3c36d447f93e6197c37b86ec81eb20c4417844481e327ac27c8a27021d035e44f8aaf1135002e3b6876f08fe129c26e8bd5099214dc292800b098e139c2748bb7174a2ee45b184ef01e22d945b18ba7174a2cd459b80d70b8e27a2078cb3d16a203d45b28b63174e2e945a28b4701e217a44f540f596be2d345ae8b73170e03d45ce45258a4a2db429e8101170514de29e81010a6e2e1c5cf800b17711dbe24e8bfe8edb30046084545893a2ff226ec5450eda14ac5cf84dd0a6e2e223b6cbb50a562e645c78b9117662e9c51c8ba48a5713745c28b8309de13862508b6889bb12842928b6e894314ac3b6876f09ba13843b584a08edf139459d476d8e8a2d2a3b5c76b13d62c2429a8b0a8ed72c2402b8b0a8ed332e40038cba8ec3))) (q (ReplayFast.packedGroup 6 0x12864f886d915161b6a080c4a1020213b2511c3dd080d287e30f80e89437010c28f80e693b7276c4f84a199a3234b21a4cc230d5e30920b0c0eb006a039a03dc9f700f60d240b043559b120d546c54a178806295420342558a3a09544b44a1593da1944357869e942727ac04781049423311c6274a0f901a25a2506c2230405191e11586468e03295c20246ab98e21c0463942c39b121aac6c5427b858609ec3e74a0b931225c2504c26907fd280e3ab87dc896711b44f742938966103c20141a785320a4c21f41a5834a069c21f4a01810602aa4ffc7fd15421ffa4ccc9f50a3a26644b349fd8c961112098c9f10dee04c24fcc0490311279e7018675119a382c70d899293cb335412c8cd6870736cc1c18db493c7335412b8cd6931f103c4c749e18eca24824efc20f041a2812323c6470c89273637a89cc93bb114439e875d0d4b29dc352493793e61bdc49b49db8cae27b238fc9ed04221c7c4f849d980fa15bc073413193e20844391865113d904ae5d38ba5025604c422549d784d219aa4e7c9cf13d5275611289d388d210724e8c4510b321de443649cf844604124e6c6fb140d272e6c08d9680eb01d403949bf9b2e36aa4dec223137705bc0ff49ad843e19324d5c5d308a21de440146058ebe18124d4c60d04861a7a4d3c22b12e126966fd899b9c16386a4cbc7831342200a4cace3508da38da4c9c85b10b208543cc850b036a15324c7c40d14091d663be875911fe1f724c5c6f908a125f61128a0492db313c632469d8d6e1a724b4c9f50a3a26244b3c791153618124aec6510ab9256e206845b080d255637c85830ddd095612a86a092a727d44c189518eca253e30482450f2d089e4fb859b0b3215b4113494d93ee1d944dc86b4929727d428f89910c11115622a8440929327a4461851f128f27a42b787250bb9250e1068219041124fe4f984c302a61e52255c9bd095627da48dc9f70ada246a40dc55d04f61c8a40cc81b1032281a2b4c9e90c2215a42e642bf8baa0afa48ac91513e524f624684bf13e524ee38b867d0e2124e60d781ad11d524de32f86f0926b268c004486b84da21ac19c413593ee09441a28306826704d40998a04925f0e4c05983668cfb19f433c8444925b145c2634929875e0eb421f43c7878e27ea48fc15108e50afe0a984c30f8e20043fe826d08da0ffa15dc2bb149e0afa48ec9f70aca26e448dc9f70eca215a372c9f30cbe1b9247ec8fb11fa111248cc7170cfe1c4239ec73d13e9245e4fb856d0db60b0c3e749158afe1be4488c32f15221bba487c7570cb50ede47d83b6921b24e449d84508997132c4f4490b8cfe26144bd43b78eb6196a1dac3b5076d026e13487d0812f025c4fd40998136026424649098e2206a439b89f2920727ec25f848d11ef06bc0d6843e91eb053c23943c5878a0f0c21f48f3819a0e4c1b348f18cfe262439548ef894612623b6c67f0ed923b601f8173006d23162da854287070e0c46289f691d70a7414f843e91cb1df43ee48bb8f76226a3b3c767116a0dfc4fb4767917627d212bc2570ece27d246bcd971b320c4c6be8d5f1ad1215e4fb88af0d69214e20784b3081121466fa8e088ab737946dc855a908b363c6d147498e9235fa41ecd651afd20ee6b28d78907334fc6aa450d8a1a34a2416cd151a511da668a8d2e8eab1da43aa482598ee322a411cc77192120866258c60903f312c63345518aa230ea24ec49d1839205e6038c1c8f0b127460b476b980e305a3b0c74f10ae38123a7c74f0ec2214c6f3474f8e9e37da3b0c7610ab621446dd47618ec221146d247618e9a20f46c8474d8e9220ec6bd47498e9220e46b347498ab220b46ab45598a921e146a045498a1a1d84695450d8e9214342a4855919b91d263a48d168a1b1d2c286882519451d2e3a1882319191d0e321882118f1190e2ab881f18c5155e2ab88171899155e2a8876b187915462a385511855151e24e85471831127629f849d18110b6616c8815103a0b4c3a144798e4e11e44608997136e275229cc9d10a711286250855689db12845ca84ed0e9a2eb229fc4a10a7e1d2c5cb44a58c86129242ec64310b9216e42d885c91ab384471048cf9c22387a466ce0f1c3d231e6f68e00917f37b46ff48ad9b5e15d244ccd871b39224e6c28d9c911b361c6cd488b9b0a366a443cd5d1ae5220669a8d4a90ff34dc6a5487d9a6a353243dcd371a9921e62aa8d2089ef325c27b4877993213da438cc6f190521966368c8290c731bc64248619886315a005c00b1865155e5ca853e8943155c2508b6a8aaf2d9c5c0453b9cce14ea2a6ce650a7515167338e6a8a17399473540b5816a307a005c0b50016308226ec50b181502d643085450aae153405a84dd17a521862858c0e90bf142c606453b9cd214ea10ace5b0429129672584a490bb392425247999c8e1e62321ce2b0c85216e71486428e8b389c3a248599c4a1d1242bcdf30e9f214c6f145759b8215d22b8cdbf0ae106de6de81b70e9e372a0dbc1b71bb1214e42888531b6e1d3c6e34853836e3752428cda1108b363441ecd771077358c41ccd53105b34f43c2cd270ec31d24689455599c615522a9cce10aa5152e66f854a8eab336c2a447498ab21d543b08cd90e9233a23b0c76119ed1d563aa8d0489ef32a427b4541994e1502293cca50a4d1da6650850c8ab3) (q (ReplayFast.packedGroup 6 0x2c1e1cf810a86b30d642284b05804600845d38ba50256047c4f48a9f13d52c0e3d988e111351eae5788503115e1eaa4d9c9b30c0d2c066c089bf937e15c257fc7b3150d0b5e69c82d71a752bf63798afb8eb61f7257ccd3b1a720b5452dc77313e9211669c8a5b1a75156e422855a95ef0c8c6ba4af586922a8a578c83315e12bce06b8af185be27da577c7b909d11eae16f89f6863b1eac18e4aed93f6123c5308494949b27bc0b78a4c95d717142e1810c95d31a0c483896e95cf238445988a68c5f046c31789e8895712ac4f84ae593d6087c0854ae38b5a15843618ad4952b2a5436a412f85be27dc41987cc8253263c094812f0d9d2b864f98c5b0f1a319463d4a9193da147c5484a5788c2101452b8ac4925b27a45bd892c934b21642d589a495bf23844f54add915e27d2543c8a5150e226a1fac3f513ed28062c98a0095b70ffc09e840695b327c4392878a95af27c437b84a0906b20d441b844495ab20dc2c4854282ef05dc006829115a700fc5684417822e046420b8592947b111c51e477599021dd462d8c648d630b7c25f86b0840f081c51781fe95a310fc1e580368dff144c26346ab8dfe1aac2284421884228123ebc9e91172147c3eb4acf91662272214c0c300e5109e7098e15084e10a2382cc710e0a31ca32cc65913d901ce0458072959b02b4057843e95970de45024ac99b2e386c6d58e0b0ae22b1e2d58dfa949b1194278498d8e3626343034303949a0c0a562c461080d28b62e285c3088909464fb82511441041e0828a2d020d247e0b5891e95871c5c2ae4a2193ee0c1c510830095831d9c44e4abf811e0cf255ec65108a12aee04789ea89971c642b785dc80fb01f4265463d8c7a27ba55cc00306a2112a540c15107fd28963c087dc837b27cc0e08a25037906364f7818d143a063a369c2210de118f6024822d09e113ae4f4851f0c79017e27c805f0209039e07384eb0e12112a362cd251a8635143b98d11105906ae36281ab13e5039e4f58113010a042a032c0e700ca03a222ac44308a918464fd81a90b1d148e30886d289c327ac2708a810a452ace3cf8aad9172227a4f3c117023228120a3c14708e526560ad844a932727b432b89850c190c864fd84a3064124b6080853f14c62e3a3b0c533125915de238845089eb15dc4f344e58aee264a1c1c383132a13943b884f50ec122b61c188ac8ab726541c1855a8e9f13d44ca838309ca1dc43a78e08836f0e0c0db485f89ea217a3aac7710ea9152e3b8854a8aa71dc42a948798ee221e226ec4f509b9127627284f5093902d627a80b48a9313d43b884e50a91143627284f50ee21432321c4f509ca190a3a6c4e50ee213d43a6455989ca13d43b885591aa91e1627284f50f091d2e27a84e50e951d0e27284f50e86322a2a8c4f509ca15422a3c4f509ca151a29fc4f509ca14fa080c4f509ca04022abc4f509ca155c6334861801621823a4c4f50ee213943a4485b8aee216a252c577094921762bb885c8e8b15dc3a248598aee2162463c995118d22fe4ca88be8ae30e0c2b84575870636c42ba4aab932a37a22d5c9951bd509662d585af0889095e12b825913ed0bbe21f82ef154f09a419c4aa582d205b421f4a9b82a60702383c775188a313a382c7070e0a114251fc9f10d7e1be42534a038efe280a3e9c7d315361f3a0c8c9eb0166042a0c4c189147e0642551cd3905b234ea1fac8b307e90aee4fa803f057501f603e89f095430a24147843e953f2e9c30c8ba489db27dc6b0831309d92a760b7821d040d2a664f6851315231c943064a8f89ca13d46098550951b22cc2d8889c951323644534a858f5622bc44e452d8a5a144426346b398461acc4f648d58aee383451c88d510ba216453ec2150f3206d453c46e98dd62a5437447a38f3a1e8c22246c58d8a27c253ac989134d27963d0897493c71c5c4f8400b89ea300453a800a932b377c1e38de089eb27b427a89f08aef26544f744e593da139429085768ee3278c4fb89e4870736d46d98a7b0ee20e0c4fa4a7b849a27a253cce6d0a7529d626e80b48b0b16dc2c2854294e308444ed855c92af27ec25c809688db25644ab8450870311b4230897286ef0ddc1c08a0494df05bc0b88970826b0e1c1b3407b80f604d4225433b8122162c19d4a6d88da11844bc4a6b84c60d142ef4a63974e046c5d24a5f809e23844f54a5d93e2157c3c74a5986da0d9a137c26f042e111252ac26b071e0d02529c5b70b761112330c445021a19842f0495592aa27ca528c9ed088a08ac32589a89497192c30646b58c2a185c50343f58ade1ad213bc3f507e21f4a023c9eb08a214c413b40198032011c01b495d88c21102465c1850306101a32ac9f10dee195439147918f220fc430448c993de014c4f7846b02a605b427843478aba0d1c36d437f93e21c944ae424d849a232c1bf89f4849b23244fb4245849a09142ed4081810201d2524c4af0933126c24c4a41844627aa302c9f50ba6181422849dd87fe101c13180b9089526664fa85d313b91d7e4fa85d308a21d7c3cb46a58d4a1e5a406c9f5101a266251ec443140926ee10e89ba947319d470d4a378ea61f7251ace071c2d28ce61181a1184928c60a584130c651bfe63886ff18e528ae609876a945327c437c856d09411bd64f887210dea1b72513c5e1088913b66b48d7d1b25) (ReplayFast.packedGroup 6 0x1fe2253c4a7168d2ef64fd849b095e1faa5ddc2450b3211441f887d4948727ec3f58a43091d09f61f9827c93171bdc4c54b478db61b742558b46977322cc2d98a888ab316cc388454997322b04067854910722e842ac4a7d973e217453e4007800e28125dbc9850cfe25c25dac8e117671ecc44f4bb1816e02ec49480b113d602fc0f981fd0b7e27ec57684a3176227da411c8230a4d2ec647087b301ad2ebe0ad8bad8182112a5d5c737076b1afc48c40598b2a0ed2018c03100b219c21ccc39908392ea61eb840a974714742284ba1908a34925cfce55098a395a3bacc6b0ee92e7637e81d113e527f628989fc84fb157413e86da973727dc41388b30f9d2e6661a81ab186d1c1e4f98c5d18d21c1a5cbc9fb09460b942474b9593f60bb425f8b7793f62ddc24641c7838e07242254b93958e382a3dac7af0f6a11125c6c9fb097e202a273c25309cd2e2e4168b89904a1d525c3c253170d148629089ec970f128c1f743098bb20b7c1844b6598e207346394b63819e27ac5c88a630a8d24b622288350fb914fe25f879488f7033c29f892c819f2d8c5b2847b019e27aa5a6cc5118ca2d325c2c8af170703d43f6421f811e087a5c0c5711a612dfe25183b30642290c3f54b7d964e26923d6c7a70f5a11125bbca6709252dd636386c9088914fe29f8101153e2e425b9c9f7115e1af25b8c58b10d92a061e2826b15012dbe1e2880896db1a0c322405b82d605cc17b4035806a016c15e457786a222242bb47159a721c5469d4b6b8a4e31ec6474b699a72108469d454f8a9e1142054c0a908951e3e5298b02868f1e3c1a3405180ae01443ff406985fe01a4183452795fa149a3aacafd0ea9150657e854090ef2bf443b44f795fa13da2a4cafd0a91143657e850c8ab32bf42ac4b6780ae1ffa573c5a715cd2d8628789fa8aef15dc2254b5f93d602c408d810a84b7096c3e843b5876a2d7622484408197032c027803696b709ac29a80a107fd26ee26b89ba88e711cc2bd862a95cb27ac0478ae485c70b8c41989f696b30d04031833886d70dac16d836696af27a4461851f0bb92d564f58055139d2d4e2d287190e21193e480864e94f335a46c18899115a233442d821514f206d43cc88591c36382c5638b271b2e235c3c48d74942331fc3ba878d14212d46480876c8da727c439a86dc8c7727ac02a80f08407080c31d86d2953b0d5416180030d9d10964fa85d30e7a14744b344238846109422549bb953a28bc4dd46b798461adc6124b4f9a72207469d4b4d98fa3114410435993520d6434f4b4b915e1e7c4524b498d4e29dc34f4b4787ce196632c89f0968b001422840a7814e0fba10fc21f03712d0e25989a10b712d060aa864495970e145654b3f8b8613a259ec7b309f9182e4f7821d02de182a59dc9ed137229c259cc9eb072a014401b80db09f12cde37d86ec95fb32743948c9a816b02d46098c1a958335446a782e3106627da312c7250ab9187e2d684fa86e3092c22842d18c3e1894228427384e60b44222430586da2b0209dc36706e20da45024139827204ec1824acf82b604fc182425d84ba1f42555c9ed0e2e264a532c9f50892091c15c45b9897617ba2dac5b50b721112525ca070df626c436d4a4792f22a4c4b74a0389b605bc1054401899211ac1358a650801280628783bb08e518ee31d820293b727dc45a87ce938703d456749a785be2bc456789f6927b270c0044347868e114248fc75701ea1f72463cd931b2a1e246ba883a883705ec115841a90e326144d3486390e2218c6388c7318d231745238c5a917f135c1e4848c8ee30eec25184908b5727b42298037088a010c52545758aea16aa2a5c575117d149e293854a816b02d461845ab8b56231a2aac5ab1bf906de0db8d8f1b51154e2a987710aaa348a48bc5531a3d15c62a98d1c836f06dc55540d39b5a15c2068c0d101a516a606785a913d5170606785c113d51ca64f6872913e116fe06785bf13d51b2e365867f0e2e2422487c19515f9008e0118a009197245c4f8412f85da04ba108c21113b61a7a3cec79d14051c0610889db0c1906160c181850e02232a3acc7a70eb121ae262886a91db27ec36586bf12792316364856511891f4e417890e8cc30a4447642c189760b022bec19f0cc1108640a8715103a15da19fce131c2a0cfc21043c18782247a2afc7d313ed06260c489ee8a871b0c2af857d0a85259e4b389f485d70eb417582690e5d19e6363864b0cf219121dbc82f076d1ace3598c24902f217c40b4b3584421cdc1044b339166169c4504b1b8d862c6a374c6e913e52cc63dd87b908892cbe4fd84d7091d2cb61e487d09657192c2ae4b298eca27d2593cdab0ae12c960b6805380a600da591c9e9007e03b2069c0d3087d03ae4f480bf01d5193e3278644964326dc3034b1f89b22a1a58ec661088903960768a2f01c90eee1dc83bb087d2a564f88a950ab929c64f887290cae2a5453846678cce27aa58dc56515a9199e027866696330e541b3466182fe059c3608660943b030c064843e92971d944a5403d93d6042c50e803c915b22b445f4b17808603ba58acd111a312c4e3d489f496232be416b8a04961f22cc4504b0d91f226844854b0b9b262c265558da7036d009e61180271849186608f861913d504264f58055021129ce1958d748bc727a42e68a730bc5)))) (q (q (ReplayFast.packedGroup 6 0x23925dfc1010ed52dce6988b6f9a8e2eea5b6c2ed16dd1b3617b85c889c727ac168898b0a62138a099cba702662e92324c9010d9a192432e8b6c96a71afc5a94b6f89721232416cc19178a2d3c41687051711247e687891e967330f42ef4a8191b22d2a53fcd831b2d2806136866a926b023c01e4009938a002248fc7690ee63062044c1af011122164e28934910722bc5b987d594fe1f52044c9f3045a022214cc013001e2a0205ec0bd05322ce22a7c017002628021fdc1b100262dba1fcc88307f222141fd854e8f4b1e940cf891e90ef059460841778022003c0bb455390ee154a27bc4f70aa521e643b88788a8b13dc43c4215842a1512285c2150a15221e5df888697832efc6b74bbb977e35b205ac0b51785150664a8540975f30bc5e0411d87e604725cfcbbb13ed11ce23989fa8a37146c4fa43bf89b20efa3b8c77113f522fe45f89fa921306ac48445978b2e27a2472c82911c9145628a89e88a7f14fc4f9441b82ca106a487c17b121d008e01080228b0b20c42c244ed973e13b2139c06f175d08ce11982729513043462b4755915e2a2210dc9eb13ce086c502419193d6279c0c844f98b2613e23a1c7430ea910ae2158e1298c71ecc4b74c618d7e1c420e0c1b900c20702411cc7b104526fe6c189be986b30d45a644cb899627a24cbc8d9132d317e2d685b1088931662518aec95ff236457f4c578f5a2f9c2224c4d808a207a625c5ad1661312645787a91149310e08d80f0985730ac55a4007979a001c3864bc59a8a2f12338c0570ce130ae4c186830d0a1eb46154c418b2600f21b3c4d906cd13d656384f4987f0eac4fd4c35986a31ea61ec263089530ee5d381211749305e5d38ba5182e04aa19cc39b067130460bf8c10939322a446988a4824b164c08541238246049231cc9c9187118de4f8856f0c6e18e4525ca4b13e130e64fd82ed16ed30de10187290db5140628089ea986b1e3462e4c3391f225da618c207041202ec2874bf1820e27aa5e9cbf113d507360e68bd2979727ec0d484d916ed041e047822d020d299e5938ac711a925063d98ab48a1315547054367871e0a0c1b343eb80ae14221f2c3eb14ce0f92422cd391a762d3c5e544e18a62138235ac9410d6908f611e85dc8d8b2f1442286c4985b34b460c4bdf97be27aa615c6f312f130a645787a911390d3e6c48d8b069e0d4c502412d825a04a2613c4710895308664985408847384c2118e14954f12e421f857b154d307e6168bc0956b25cc55a896e86730bcc19c4c1d810e07122c2c5650b0930666a18bc48a0308b42804c1788e20b4260ac8af145a140a608c5ad13851616361858489f71b0c27d433981160ce228dc8c30a35303e0a78794885710ac70a46778dee19da606c04518a1302e022882097172c246c985779b12362c1aa857690732e2c41c4825904a1d544168b69107115de44785769813350c5e28d6897f72b1c7228bfa980f35a4602cdf917ff35f45854527991e149a5fec34116b226525fdce0b1c36216453e4125824a28125fcc08f0f81099613287d093370344105474b8e961d52216c8cd158e266c272442b885610b4225451b8ba6146a5fbca2d167921463a288511c2d2e7e6b58d7d118e2e7c6c94bf5810a00f2330c04f015e198229cc9050f39086e10d84f88a5314e42944bf38ca21b721b3c2ed06de02fc1b34bf1811e041a4b5c96b15d622725f7c8d90f6622925f6c1ab123227c25f5c8af0f52229a462c9b71362281a2c3c58711892fa6416883897cf1d5c5124b03817e02c42e08b0313d50efe176836f11e50e8e1df83a30d7909be306826f15292f96117810c973b1b04361844496ff1d8c49048cb820e27aa3a3c9fb05ca2dfa1bfc9f113721d1a1a6cc71173a31ca125c24b0bb504764f8872506fe232c22840ab810a04741a680aa843f087c4f948199a72206469d45978a32184c2cb47778eee28da5f1c2ed06de24ba5f0c0cd1379163e176858e97bb2f744f849a785da269a5efc9e701e12f764dc8bdb8cae2a524d6c0cd13592f663d98bd791c2228a11ec23d0b992f56287848c91cb1d6c4724bd3973a112a4bdc35508960d466c483511b1523a64c187a112f5002647480089773209c5dc4bd1897a229a55ccd891b160d5455c82c2979f2374453451b92ce146c39e4ae788ce1142258c7b315cd09ee1f9827b08a1126625884988a1b143441c4bcd9b120d3c6c54237846e176a28ac5b10a2a17723e9c9050fa5297e6b58d7c8127297c027809311452f2e40a84509793209c46c88a2978f27ec24d84ad0fd52e7e1898d5e8f331be437b89cd102611420dac79903692e664fd849b0962125257ec49b093e2812560c5a711ba228a547c82711ba2cca53ccb9f14f123565cf88d4819f2e640678a8e89eb2e7c27a44e5973e13921c1cb99019e2b0457e83828e9f2b045cc80cf15fa1d3a41ccac11071221e560888684272b04109449d819e1272286c0cf17321432321c0cf1732190a3a6cac11732033c57e874c8f0b033c3c2474b819e2e643a54743819e2e643a14551819e2e642a84547819e151a080c0cf020101165cc80448aaf2e64067855690c32e64430400b9732002c6218c588e932b045cc80cf15fa1d2210acb9f042906d65cf81b4978b2b046ac4bc3973231025e0cb99187d2efe5608d5a97731ecc5dc4b478a66) (q (ReplayFast.packedGroup 6 0x1bb422884f312d10b3e4f984d7120509862de82cf0b7a27ac02a85bf145a273c22f8260859f0e6c4f542c98b7a2b72163c9f513222ca2130c08b0f91097e25d862a813b02744fd41938d9e0984204416b93d2230c28f85da82b31e7c3aa413f93e6054c29b409d813a04fc4f489f10d8e056404e89f10d7e27cc0d584d51729056645985b3128e144c5ba87b9138504fe04e813f13e21afc5e989f2827f05bc04e83b308ca04fc41982ed13e21b1c364815913ea112426b844082b322bc18e87ec827f02741d989f109ae23b207bc58d151102864138bce813b05641bf89eb016219fc05083b308ca05ac050809d13e21c5c22a837f13d601544c480f706fe0e6c4f540f7939e042407b813f032505ae4fa844909ae11020acc9e90e3a16cc0b7867f13d222cc1d9846509ae1104227844916260d0a09fc0910fea22bc02a84650f560c9416382c912a21d5c51685ab08be15ea050c09d02e605ac2bd409d813a27d42248465076605bc26b8440813b0dfc4f580b108aa0dfc4f5805506b204fc23283e702de273c084809d022e046407b80a10326097c1638157059e0d0425b8afc813b27ac02a83b308ca273c0848117023203dc04e85930172097c163815702b20d041f784af096e28f20c9c9eb00aa119427c40a1904e2a0204ec0a107d2028c04e819287cf0dfc1cd89ea814f029c1f340b9904e2a02050c0b90142064a22ac37f13d601541ca80b3021205bc4e780f705da0ecc26a846508aa27ac08b80b3072a0e645de813a87ef28542eb43e18ca230421bfc4d706fe16f41d984650cfe27c438b8add165624244f9844913ea0bd4614437f8b7a0ecc23284d50cfe0bb44f8871702de2b7405f89090e2211544f986bb044212641068399071e04ea1acc67f09ae27c432b83b308ca26145aa89f10cae11941d989850e2e18344dc83e102de110422489f50eca22bc28b87a90f2e0dfc4d483f706b215b46088bd313e50dfe49086f30aca0dfa5aac9e9152227d4224816f08810f864f883b308ca16f459586cb07c22bb2057c221194100de057803695bb1cdc6304ac58b7a2eaa4bec5230bc5023604681b88ac7158c2f1495180aa0e6c64948738aca0dfa34fc7170cae1a7a3ebc21912f91e4633e89a88d431ef41428add114915ae136879a86e325444fa434393d227d45ab851f0fae15ac1a186a10f220dc2014c8730051252e4fa88c3129627d254cc58b13e529264f886510d3e0d5c36e496b8ca2315a3eec56f06fd1cd654c8444827f04fc4fd454f82a62b1226dc16f09b611021efc1990895075e0b784db12b900a643785990a3a00a209fc67f03ae0a144f889f509d604fc5e9829707660a144fa88af0f7a1fb44198c810c2104fe4f8871703ae0a5c14289f509d627cc35f829b08ca1ef41ef89eb073605bc1d98257115e1a9405882230c762d54048808b0f9205142c9813f0a6a1cd43f189110e16035a0a2c143028a153a1efc6bf0b7a1cdc38841d789ae075a1e8c26d0fb90da647087b501ad086e225857900960b1a0ebc3b303ae27c410d846503ae27c42de867f0e2e2cac52783df13ea30a44848833165d086e1e8816f04ae1194220844f149e27d445784eb0fbe2f4c4f9857d12d5075e1d9838f05da27c4232867f043611944f8871705da23b42de8b2b071e293c22189f509d6242405f816f0d7608340eb8a49073204ea10dc9eb00aa05bc22a8441088e293c1ef89f509d62c640598369177a1fac25b821a87a3119429a83d119292cae0b784409637170c58d454d8dba1a7c4d4854c946b380c33a8a3489d727a42b784ea8fab1b1c5954227844e16643ea496b8a4a30a44b58c98969f05cc5a74ca3814202e40c646a58d4a27d2650c15509e1327e35685e8993b27cc11681b8832f065c23e4c9b980228aa5adc4b916b532662e285c3145a03d459887dc97a727ac02a822d17a5324e64989f4992f052c5624189829606640c44c9582de1102014c0290d412a5e37586ed152e27ca649c2c70f3e203c3cb452d8a5a1112617c7b3161914964fa8aaf106203d418e8524873312dc1cc41b993e612ec0a981b8953727cc25d8a9a9457205c5158bae89df1cdc27744f993d6027c27c429989720a6250bc14b0826285a5e9c9eb07362f4a5a7c16b087d21f66228c4f185e27c2355cd25110221f469c8d3b169e34c440a85710d56324663d8540991f0f1c4b74b738ae22dca13ac52907d5085e13a82170de5244648889f296c727a45bd8b62991b351c4434c8b9abe20ea644cb890f1a27c2642c9fb075612e43154c838ee63442023c5a7008d320626b89fa96532ca43044c798eca1f6a3efc9f50f3e1f7c3cb48119a4a1dcc5f4479990221e621a9c28d17c5001e6c58353000d2b866278ae095bf02c456f457f9a5a302229dc57f065d085610a853a98ef1ea44b94c758e3215624dfcd69137d280e14e83650a1e280a564c8cd1ad213946c18ac898e712ac5214c718a82154a637c1b111d5034e6c980d289db13b40694b1981662c62636c9171a61319e6ca80d280e715ec0394a8395060cba55fc4bf157d2b7e2e08ade97af169c5eb4adf95be228a607c9f3097e06b46074c578d7e30f64c586dc985f207c61a4c118d7e262c370454d86ae1662285c50b0a992f16570852685a32e9c1688ba494d315b42c1859e891f29a42474bc391fe) (ReplayFast.packedGroup 6 0xeac4fd47d99342318a382cb650f0e1c12313c8c30c4d1c0e4f6867d1322195c548466398b227ea2e7c98915dd078e25185ce828f078c4fb8663094627ea0a1c143028d198e33189fa8d1311244ae466383c627dc0fe81f305be173a2dfc44908ca110217ac69913d907e634487d883db1e7c33141e393e207cc0fc89fb03da078c47689eb0e0607f417a89f316ae27a445985bf0e3215bc26586bf0a062bb44178831095615744fe89ec8f9b1f5407a42f596ae27a40f981f913f607b40f188ed13d61c0c0fe82f50f992d6604d83d513ad23b65ab81fd13f607cc4f489ed13e229ec33f82ed0b1e23b44f9873718e91f563ea89f08bcb179464f4b57817e02c44f58a7b8f6629ea5aac7bb098d2d4e4f8871710e5105e20b8419083e279a169c80f05a627d2500c16502ce1ed446c87f880f727dc251807a8bab20042ea8a00811b02344f94b2d841e082a595cba118312ca6696873f98321cfc69d4a69869a29a2589c0b30b7e226a4a4c3bb087e15ec132c24704c9173e25c85ce8bdf27bc13485ee8c4712e43114127865e049c37540d5817e03544a44afb82a218ca163c517058d29a63c6870513e6000c5b2844a8cef194433b4599931616645348450847f241411f4aef8f522b82573c58310ea21b2029c0bb007e014a570c67f0f292b7e4bc822b15be1eec3ca4979920a1ee44bc4adf845604344bb4acf86922b9c1ef4acd83522ade4f88c4515c12ab610784de953311143be892c8b9306ac2e44a898de6242a054c0a90296112a541c8d914d7209c6244a4989720b7c535432193f6143c19048e98de623a2501c99d1346273248ec3a908c228c44f5868b123a164c4b4c04901e1136e14684da92b312ac3f5493593f6143c2474903920627ea269c39d09a5247e22b84631409240e1de84d7053a0a7c28784e8913327d44578b288baf0b9426a85d684bf27ec25183ab04bd08464c282108a5f113c3ca84488a23144429784c69107008455144e59ad2360c44c88ad119a25a427247c593d6088410e8a990a551e964d0896e8e7f306441688151a711cb61898d9289271ec45e1448f93f6123c249441d93da19f4306416393ee27a42d988b30e3215bc0b187c487230e4420e46f183c2077453182d113d5194e3298959124119b61c9836a8c8f02d460084dc8a0b27a402185048a0f27a40218506805300a44f6402f95de00ba113c22713ed155e14f8a0281f305fc32340f381e603e2029c01100a515462a885568c0f29244f6458798ae27c207dc19f01f505664138158828b003c0a244ef89de27aa274cb6d13f50fee05f8ade87431cdc5a9423f90522f9a05bc9fb07421232056c281047d01d6056807481030bcc0d980b701010dfe4f98a830de10d96110837e80131cec00443639056161a1afc00f07f506960bd87a4804b007c00d83de8043009401083de826f0eac160402d86c600b45ca402f8d0a13a434180f515f500b6303836306ca04dc017802d051e27d44f7872d02a6087433684f0826f0d8c1af81a5026e1842336c4b30cda27b2396c9ef06ea27ea32ecbf913d513d66f884f48bdf12cc4d084c30bdd186649a89ea8c0f0a7c14e836306be27ec1de890289c7130c34544c584c6164a202c88313ed09f630c844a82c708f413e412d898a1cfa094c91f13e9049e0d584c5091902a60c780330151043e396860681f727b4115898901f5018e0378063037503fe37b84e281fb04a409681270d9d038e0b180e3025103ee3258a9081f3044c07d80ff01fa03e40874139959e04e420246478cba191a540c9a111f2291a019c18f006613c253ec5930396279a53dc5bd11c2035a519c9a115d6318a3cac79512e528562878a1d1379099e596843e847f099c11f4a0b93f60bb45e549e393e6273435f8910936719fc50549699c36382c5638b270626365a439c87313e125463d98a468baf12ac52144a9873e0e4c44f410f813e175c087844a86f727dc1bd84a904a60c1a12ec9eb02320e2c08541938326112a120c24104b9183e225824f0c1d155e2ab8526923b112c3678c969023365458447e3924209b420a866a8f7b01f44f1855c8f5b27ac566843f009e03c2320c23d0c811eae0a9822d038901fe02b87f880eb01fc03a404d80d201323d1c9eb13e6023c116835901cd097e12f89fa8f2b2adc4b8475593ea1e7c212474393f612e41e284908ddb2cc45c14053954a014a181c9f706060c0235dcc4f0e0e31ac50846a18f522ab2347c9f10e4a2f6a2e6c9e90ade22cc2e645df91b21ecc3c187f885bb0b7413485de8d1b0e3c1358b588aaf11ec42f8c1b183e31442ab8c3513e1180642c8a7c8b5726144b84007800e36222c6c7a311c914de4f5811317e913ce62e87428933343c408445595e212e43f5443393ee20c448e437386e629ea1f3c9f10aca2f721efcc23184a27bc51983de86ff0244300810486b327cc0a487948687023c38443418bb2288214ac8b1136509863d6890f0889027604e83bd13f502764fd809d050a0a5c4fa87bd115e0a5444e86a104c21d5c3f186a4859f1a3c3468608852b027414a829b10660b3c04e8297106220bc33e8833050a27d44f8847909d61c5c14a829b0f7a119435f826102de035c56e8711073e135c2878b2f13d62f4c1108433091a12ac02a80b11196082c2628a2909f202bc0488131000a))) (q (q (ReplayFast.packedGroup 6 0x262a43dc2d5074d217e46c883711351a3e4f8856f13721a3a1f4c3ed149e0fa2410cb87014e265240fcc65192116362c68444820304045d78c13177d205e60085be8fbb21845fe47c58016191c431870518351276623849c8f4f35245dd476b9a922f02383cd49110d1b366a38bc08d43245c43d4689922e34ca2b8c57110f5149e63e8526816b02d46294647816a3152005c0b50015033e067881e8c4f033c41045bf819e314223dc47b102d0d4e23d885e8203040440b42b193220d4a09ec13d13e502a605489ee855f0abc158419f833e30b2142c2850b7d18861d4868882c7058c4f845f98f6a2a622d2c61d1291167e3ee89f08b0724142fc454195de27ca009c1b30025134e4d08c3285b70b6c5ca42818c4e27d2132c28104c9078e16f81e284e70bb459942298452134a11fc9b5131907b611187c480a70a1c02940f9833e03e2072c0e513d105262c1859e821f261c45e810e828b1e9c11f40fb82fe03ea073c169028901160738b7b08f6217c05a8c0114562d2402289eb1722298c0678bf510fa31c2022c0e716f611ec42f80b5180228ac62a8b4913da304c3b58045158a27b2022c9f318ba1c1c6388b4d008a0d3463d8c65188a313a073c7b71a2205242d988b903da300426e80b5029227ec07387b71a222e440808a2b169231544f580b10b66135c4f7816f04462f8c2a98c710a822adc10580df15660e7c30c414993da09cc0a489eb0b4a039c4fd84d70e3219fc48484e886a7195c486876513722482139c9fb077a039a0a4c9fb020e039e3db8d1113de0d4c0738c690f5205244fd84d9035227b431089b30cb20f1c1af86cc829327b44f98647144a316c4fd84d90cfe26cc61a83c7193628442a9854109d1039e3db835313de088c05885b313f6344435088b90f520e7c461889d15e2039c3db85b31a22238435040e79722040463f81a9097e18640478abf022a039c0a481c504e627b433f89b30b9e18c41e38c6a98ff191c64d8c5516921c1455b8c7098d712cc16043538f6e16cc68889eb18d627ac3db8d110f5231fc4fd82ed09b218441a989ec98ff27cc56289ec98d723843504353878e26ca083c4d506a5018e1c981068047018c0114bfd90c62ff227bc647190e2d2462a84f71842311435d4c1b984213da5fecbfd09ed1ede4f686470016311462988630a8a21e460d86ba88371edc20d4c69807e05b4065c28f0195306e64389f11826326c33f8705186a31746348c7f069a307c60d8c0109b9311e080885e986b040423d8b9107422dea5facc5518a21dd220dc53308352f2e0a984008e0b27cc62d878d17950d361a680250d6e1c1245fc57b117d2d260058c5510c5284662a8c691421289662d89f300162194431878d188e314a14bc283052e173c4fa49e389722472279c64309e51ec64f489f10e4a15bc4a389fd0ab9126624c89f48f0f349469686c489eb37c444688ad160213d23a7cb4913d917e63d88a24846f08d411b42b18af20ac405344f3991213ca1abc9f113da1c5c32886dd06ae1a9a2fbc73113c50d162fc85f70ff1062e5828c3b0f0e062a128c9f7068a09421c1c74f07063862463c83d118d2f561a486b713312e561b68bf49687012413c450193d6015428049f9968627ba0d0c9ef034227e2577c9ef043a06a40b78c6a93f327bc11689f8868327dc16f834091f7010c30648e5986a27ea3cecbd513f51cb66b089f7107a1cb2389c6bf0e262e521cbc8fb11ca0e5c3ce487595de1fe22cfc56d0df221d42cf4c9593e215b45ee46c58d8a3062358c4d70d61324e4fd82ed09aa1faa578caf113f5266e2e085b303fd005647f89f10de62dd45a94013802a004c26c899a8b4723e42d14b71938e2dc2302c9f513221812640c28d09aa1102265c9e90b66132a20ec9ed02f605944c88517083931ae4f789f308c204f2317cba7174a2c143178b6898c327ac1c9810a98b327ac1c980bf0a6d29364f780551499315e2598461156930d61de8a9097fb1aec6104be3988a1aea016c02d17c528064e68be7110911be1cf88e111950e662378398802f005c00889fb07861602204cbfd081124b63c0892c827b27bc16085b9027a02a243fc1f7140121ee43d887f174234c2616c8e10efe1ed43fc4a5788f61daa262c41714ae19ac0a584c49823164c20b82630cd5044608980850221025e1728096959b321c566852697f3306c60f4541959a15022b1c9e9116616b42b147d185161f420a1c3af02852fd6016892e97cf1ce44e649dd806627740c74bdb90660bb43f64bcf93d6105c01e410393d2148c08146bd93ee209c35e429988d60a62416c9fb09720eac24b47698ed220b25e4c8b317912f2e6348c7e978727ec25c82df09212eae37985aa9657230c45088371661255e6928773185920b6595882c867b27ec16f895680df27ec0d48a9080c30184037833c972b1cc43884acf8d6e2b3a5c1c8b316db15bc2f342e393f613a45ab84b913ee123445982e311412d9606b88b30f7603d44504b3385c60b7c59989f68c47188c4fd4b5793f612e405b415b82b6086a54dc0b7091a27dc4198b4a8b1f163c4fd40a993e6054c0198a9b0372018405445598e3a1562577c23b1005156633f8558956327bc0a8846b09e12a464fd84bb016d1b3636689fa91db015c25984f09187227c558889c8d53195c3544147828e) (ReplayFast.packedGroup 6 0x6ac2e18ad503e7076c2b3417f93da2b1411a817f150627dc19e417f93da2b1414a867f0f66315c4f5802f13d2015c0f989ed158a0a5411a827508b205fc0ca8831182911664f6867f155607dc47483c102de18820f9c9f7149207a40f9816f01e203cc27c442d93d628c42c98b32852b1ecc4f6867f18ae08d44f589e91556010c0fb8985005e015c5db8c7715de217c1e387f308b2170c2198af3113e07a40ed81b103e21d9c04f82950edd08fe45b823e87d7084c4c6888d115a2b22169cb7b13d2306439f8d391a76302c1698815182e1e1217dc6f90a750b765938e4508590a564f58a490972164c3f587ad05f60b7213ac9f50f52260c44c81f70eca22bc3cb87e50fc209d448088ff145a17c213ac9f50f52260c44c81f70eca22bc48583ea84731c6c4c08294846b27b438b8657130a19fc4d48622805f00bc11c82350a0e27b203cc07900e500be28289b9005e015c4f687170cae19fc4c981f704ea2b144f986a90de6182c3b646a98e2e1b242b286d68c4709d43064507930a1aa2282c505046a141a282c02f0c4627b438b867f132609d60fb82750a09188e4fb80570f6627b456289f3097620ac3058bb68a0f25244f6423191fa0ac2017c5070c461fbc4c187a9097208c40f1843318562bbc37987f1005d08c63d48231045e2a144b883c7118d1fbe3118507115e1ecc4c1899516961fbc3f087f318f207dc614890f0b862cfc474462393ee12e43cf8b4313ee0b7c3114b4390562edc4f6485f8f3e19fc57788558b86217a354c7170cfe1aa23cdc5d30f351cf65148bdd0caa215439e482b878e02da2afc5651056157a294ca2d02b1141e27483c70f420bb43118bb713d90fae1b8860907d614a428343e183aa07ac1f049e18756016c48cc46108923202477c5b303ea23bc1da89ec91df16cc4f981a909760eac47789f71166231c3d9889c91df0eac0d484bb05be23ba082c5b3020a12e448c81ab187124660fa891913d91da64f68c0106922782376cb890ed104165a181f5020a27ac37681ab0d7e24fa376c1f50f661bb204cc09906bd2d0e0fa85b313ee078c5f689ec966727ac111814701e1018e03189ea8be303d45f54105820a17c2293cc4d0a4d24de4f989c7126d2cb60d58b96956f30042df4a13873e238450946ed98ea08c42d98105138517fe3d989a107622e322f8c5b316ca22cc2f885ff156e1fd40fb86ec820b1b1c3418c74818b27ac1ca81a7018a017408243018a420c02577c9830de625c20c9ca1703252ba64f689850cae1db45a888ff0cf901a612984a300d10d365b5834d0a4d2a1e255865907d11cde62e873713e520a66888828931b34643d3488393422632414c73516520d2460547359a2227d46968b291832220c60545839052160a33ec9ed0cfa1cd24cec4c3179525b625c83ab0fd51e9e34487a68e6f31144b6873683eb1ecc0fa47378a4e0d345b544e593ee35842724603933a25fc4b9445d873e0e4c54341f583ea20b44fb412380fa117409185e289970c4418d810483eb16cc0fa87370c0627cc06b86b083eb27ec4f589ed0442015c0a38ae9044227b42d989a7116627ac25487190ade015c0a380f1020a132c0fb83ab15de13640fa89c3165a3212577c4cb03ee022c2d98aef16660bac5524b33899614840fb85b3134e2bbc0658af0965b12ac3ea4af189720bac3ce4aef934e15bc38c89c30faa12e44ac4ae981e227d428f84ca89eb391427a833d1abe1e9a55dc9a115d1132e45985b30e322aec2654a6993f612e41de87ea904b27dc12984a3060d0bfe4fb825309460bfa38ec3bb18e5100e39c87311189053620983ab029a12ec20140b393e21afc37e86dc803f007c00e89eb0b2602cc5a145e78c4e2e2468889f517d2220c2a445af8b5e1c7428985e6830f059c0bd818682af36246c5835502ae223c4448824907329a441c4a679ad2299a3a3c4d50e8d2aee08d8b8294cf37c4396883d161236646fc8a668bbb1dfc43a4301860e288418089e900fa093438c85dc8bbf26842ef4709873e238446c8abb0e110d0e53d8bf701ae27ac1cf8342958714442284abf87561a2a3e6cb0507bd058e3e68162956f1c645b64a438946290a142c3b305092ace4f582230c752a662678b2c94b7050c345844a949f295c6058b891a4a2fa43178548828305bc4ae400f801e23dc0a04a4d852205cc3104a2b8b2a1882463c83309191cb6463872c944b11ac484499f933e24f2506c0b114192846255848e8983130411447158e2a296a383cc8d136a1c1a4f0cbbf18151e9e5b787a7136b2e8469649b380a610fa18ec7290e2e0802140c9f5063a0a0422246b193f612fc505443b83521ac221cc4d7076611021e0c9a113de10e41458291087612cc5b089fb0972160424a8151078218cc1eb499595e2188a273c6590cae128c273496993d604544b4498d8da2291a23dc47b175e304c52b4527988a27c45b585270f1a3174605482594d220924a4c67f1555245e303881b121b11444868b7e921327bc02a8223013d230e6008100917b30043134887889606643a7487d932227823dac9f311ee3272163c2c713e919ce4f7822314990ace25c826b067105960b287b5168d09663f589f10956195c561418784b21c740c3425784ae0acc4fa85170ce51a7e34f89ec80df27ec26b806e89ff015427f47998f32)) (q (ReplayFast.packedGroup 6 0x208418082bc837f0d2435b81f282bf13640af40a99aea02a20afc38f05060daa054c8d700923602030cd751126222c6c083131abe2632024c6cd136a1daa009c01300c227b406089ed00c2004c05489eb0162004c04789ed0cfe1c5c03089a113f606a410e84bf14161ecc5708c63146617fc1a08abb0c0624144fb80d7073e237c469846f0f82015c02486bf139a0ed437387f5021a131c34c86dc815327a433f89fb035212fc05484d90f6628cc2ff8abb01aa27da060c67f13f606a425f8a0b14f617fc4fb406193f6018426c80c114f627dc41640c193f6018426c87b30026054c0d484bf13d6087c4f6867f0c060eac5c689f702be27ec00984bf035201840a989eb011e1eac4f683ab12b62afc0fe84cf09a208744b4825d018207f438b89fb035212fc4f5808f0f56054c10f81fb099e0b7c244848113ee130c33380b30cb211ca060c0c1038e28120afc62313d103060af81cb039e2ce2030c01313f606a425f806113d202a64fd812f16ed0186009806113f606a425f87b311c216f45058af316ed018600989fb035227b433f8bb102a612fc4f5808f0f661eac05489fb035212fc4f5808f0f56054c10f8bb1043a25a44f6867f0e2e005c016806105de1db441589f680c301841d58b7701662bb41798659093e202426187ac815327d44c488f107020f1c2dc8adb0582184418f80c10b262b9203dc67f0eda315c1e38adb015101a647c876c80c327dc1be82df0946094c03483ab00f61b3c1f74049897e29ec06b89eb073e023c607835917e206fc2bd804900c20d0c22541579a2227d46928d891b160d440ab88891a7220e20f4c539182904161cf846f009e2a9a009c1e913da004c08283b113e60ff40a389fb09b2128c176866d05120a3c287848e87fb2b144f543b18b9e27d2082c9ed0cfe004c4d083b113ee07a44fd84d9002627cc4f684bd020a16cc2b7857d0cfe1c5c4d086bf0f6631d445987130c060d0439c8a4b086e234c5e887fd01ea0ff42d744bd93da27cc25e81e913d231a418444bd958a27aa1d8c63113e90d0633f89870f2904864f5804902422cca184c9fb09b20bb41d58af0849b2e9c5d28c3b0c6a15da0f4c013134227cc35f89fb0f662aec4f687170cfe2c342e78ac515c228cc1d886030e261c444fa844f130e088439c8147099a0b7c24b84a304a614f4053865903d20df44b483410612035c03e88d3149507a64f480d503d22094181824d00fa2ecc25e86fb0fd1133600987b3134227b4523890515c2261c38b867f146627cc35f87110c062aec4fb80d711a6100c5f3851b099a15bc43b89c30dc227f45aa451b802627b433f8a3313e61c4c3d9860315c2261c4fb80d70e2e1afc388873911a62f9c201870d1abe316c3c68ac51722311c00588650b9e344460988c30c8e1c1443c8b0d13d637c46cf8d251c8a388c6ba89e916f6298c55b8c6519221aac5c08213111622b4600871713e61afc3c68c5b1a4a31142748a290e46189c422869310462dbc6128d810e9614145f48a6683d327ac2ec8049099503564f4856f1166061c4e14013905a27ec30084d905da27b44f986bf13ee25b42558a2901aa27d43d0898909d2146c4fd860109b227dc06a89f513da27cc35f82ed12da12ac51489890f4212e461c81f103b607a40a38abf013227a456289f513d625a44578013184e1092274c71703aa07ac4b540d593e618044fd89ed13ee0bb426c896d09560eac38b86bf15e2114c06a89e90ade058a06acc69158a27aa03cc9fb09b20bb438b84b90d7e26144dc80d513721c5c35f859f00f103564fa87a10eca03541d5894b0ba213a412c89e903b6325432a807d0c0a1d0450d40798cae27ec17684b909b2026438b86bf13d202fc30583bf18d20a24550850f00f1182e56289ea8c0320b44f689f3158a27ac111867f0f66180c38b89fb097227dc55f83ab028e188c4f486a913da27cc5628b91188e27a45bd88c30c8e1c1402289f705de19d44fd84b9157e37c46af8d9f1c061e3462d8e451c4631146278c651922304c5c888c3189e31944f58a631a4a35d445e88230d4208d41098d8114f2224c28288ad119a180470d8e0b158e2c9c6cb835507be182a354c96913ea262445783811462112c233842503aa07ac32885868c4727ec1d587b30cfe12e435f812f0b6631d42b7849101ae1ce425588d3021e2734250460b98021d2a177c67f0f66180c38b86bf0cae250411c876d16a2268c47f8a2d01ae234c4e686dc802712e41c9822300260214088804f05dd143669285e70ee6143211acd2518da08d22f8c05313ee0df416f85a501ce01ea1e6c3cd144511660b68aa5125228221f7ca3108b20fba2f7c7b31391130e261815312b6138c2c98a7d08d228c21d7c3af15f5159e1d585348063012401880f08a772e242824507957e112a282cd1b1a5a1b1227ccc830a190eb61d685ee899b07d463a4459889e0e02052c0a5099910b60e181d5108900760f081eb1089006e00d801d0e2909d61d58abf085908d65b78c83131908c601789fa83ef26e438b865716a6206c11841f3968a0f7a02ec93706ca11fa017c02f035201744f9417f947e2d1202ec9e913da05fc05f867f155607dc562823513d61ecc021802f00ae12e41c982ed139e01740f9810704ea27dc6378a5883e719fc0d58bb715de0f1c0f98258852b) (ReplayFast.packedGroup 6 0x1540b9829b006d02264f6851d0d3901ee4f98153011100be0178685000a1a0c41a88d90f661c3c44d402f8f6600bc0bf800500f605fc017819880f727ac46e85bd01ae27b44fd89f3130a1e545db84bb13ee06a441589f30976054c0fd821d00f506f64f9821d03f604f20ccc9f3045a27ec25d8153156a12cc4f68985176e1a7c3ca83c703420b0456d81a9037a07045d6417f805e27b456289eb0d7e1c5c002867f028e261432b89a90d3e27d447d89fb11b21ecc4a0872b16a2215425986f311fe19f42e28bf716562bcc4fb8767035e06340cc81e501d20ba40bf859283331afc1e384b9033105fe3c5817e833302dc12c81db05d106360a58199031906be32b81df03f607c43b78a110f7900be4fd84d7005d02ce6928d1104a227d2017c005016627cc4f689f50cfe2aac021802f0f66215435f86570e2e209c59e82390bde17145448a030db900be4fb802f06fa0a2c532402f93ea0ef4017866113ee143c5ab41ad882e03c2059c25b08c20ef425d815315b60b0401789f502de135c25d815313da195c38b84610c7a328c2258083016606bc0d685950c4102ce3d58c9d016623944fb402f93f6096c01783bd0a8100be00289eb11ba093c26b88ef005d096e61789ec84af34444fa8c1915ea082a129c15513d6198422f89f3097214fc2bd8969011e23dc36e81bb0516091c12d81cc84a3293c1a485e6849f27ac2de84ee849317dc4f9421f93e6316c3c6881e841734945c889eb18321cfc317864283fb27fc400826d13f107de6f88e451ad6360c6cb8b27158e23546fc8b090e5a0cf46af41e18ee634945c08c8d1c0619d46f88e451a32255c02484e50f120fac19e8d5e806b27ec1728a42800b001401a83bd13f506463fd8aa90ffd030614684db026a247a01ac0c113e600140f08461032200d40b789fb097207dc01a882d13ee064435f89b913da1c5c32b8a2909d21b4c002816f0f42260c4fb8765086622bc3aa86210fb619fc1e0851711d107de4fa8a4d0c420a2c3ce850f028615ea0f4c9a9122d030641689f70d6229ec06041e1806a1ecc58689ec8323001426b89fa82870ebc1ee8808824b0e2c4c74111873601540884123811613fa085c44909b500d600289fb006a10ec35889f714f603064fd81a9000a135c0a3843b0c221ac44fb84bf0f66042c4f6816f043a082c1068aed093e0bcc1788b9913d6023c12e891f098228f421c80c10e52001426b81a9097e164410e86bf026228a408f81230b29030660787510b2a1f0406089f4823f27d44c4815e821727a42d989a6813f27d43d08a69007b10942558a28806b27cc4f68ac5006a00144fd84d7028e05bc4f58223021627dc24b866309460b7c25784b703b606c40d98251007a045c08c8593147a029c124850f009e027c22b891f06ee137a01ec9f70f5a09245108311063600f2085c9eb044600d400289fb09ae051c0b781e1023e198423084b912ba0a2c287879d15da16040a1815106be0f5c2058263064a0c7c09240d993d610a404580d90215047e4f9803513da047c00284e913d6088c4fd814713ea12e44c4819102be119c48e419193ea13a435f89890afa07a40af8191145107864f9803513da047c00284e9028e27ac111871713f61ecc35f8449089e20344fa815f08ce078451485870c9606440f489e283232104292411f800a27ec26b816f023e257400289fb13d6041c4fa88af05da13a411187b30d7e155c0ed8b2f095628a44c48424823f00144fd89eb020e27d445784d705da2ef41c984e904461c5c3d986bf028e113c2238443101a1d540f08a290b0e12ac3258aed1926076c0d881b3096e155c0c889e717be24bc04883330f5a013c3fa82670002095c222403593da047c4f489f30d7e00144fd84d709d627d401a812f095629a208fc82d13ed02164f58085023e042a0f9c12b083e04ca0e7c4151241072e439879103ed071e68789f51a4a1dcc5b94187897227ea0b1c44b04c610220afc9f5115e1d520a7cc191a222862091c14f001e071432c80b2824334644ab40d591822c82060c39f153502364fd82df069501c6622852680d33114279403593d21c64459856f030e15742738162802713fc4f54005806a27ec009800500d212e423589ed158a27ac02a8274806b27b40098005006901a614c89f30f8e08740d483c31192023421f403593f612e44ce8401157e20b44f9814b13ee27a40a387170b662b142e68ab3024209f2002c9fb006a004c4f6800513e603045e9404d80a61692002c5cf13ea0d9c0a3867f0d7e15f456289eb156601541cd8223022a232c048808b00a617c41dd85a50fea039c598859306822b84002824f089e25fc4d0896f120a2bac49d80d70e72234c4f886bf0cfe27c44e68717094e1b742b2856d0ca22b0c58e40358026051c4f6803513e60304280403580d227a42d989fb0f66269c4f4867f074227ac0a385b3076a08844fd85cf13ea15f401a89e90cfe0e844f581470b660ed41cd805506ca1ce4559857d0d7e173c4fa871713f60bb426c815f052e23cc4fb87670b9a15bc3fa8187166204341a087f70c6d00d61cd805500be1ecc06a89f704a6128c3ca844f156600d44fb825313f6128c4f584ff0116015455982870c3a1dc41dd84af096e132c29e837b060e0c0c0388767024500d601a804d078e1f62026c04d055e))))) (q (q (q (ReplayFast.packedGroup 6 0x9d623589eb0ace0e6c29b86ce84c727ac5398af706521a2c5188c4083e737c40da883b115a20440fd41c1838228e442c819503e6085212dc9eb07360cdc4654259832a142a12bcc5b18ca27cc3c689eb14c62e444118c451179093e0da8d7d115a06f4127425580820b2c15b425198020402127c8cd164e2fea124c4b904e9090641689f683f737e40fd423f9116272c45682dc805327b401486510bca1d3a118c19d164e08c4285423983962fea118c9a50329088628589cb16fa0652105c4251332258443a41fb9be2070451c8859032a142c0f9c4a50cea072a0f8cd251102320c2b841e9812a15720efc9ed0c0e29dc1ab41b79b2606da0edc5551c19072e56388ce83832b1c70641bd9b0636620dacd81112506be6c08d988017002c43241a390c221920cfc00b10c50676722885a8333391442e41959c8a06d2044c08913e9064e21a8248813324b42224073813227ea006c00d00e506360c689ee80771ebc01d4097812e27ea0c7c71707c106262af89f682ff1ce449e416785f627ca0b2c73713e1057e4b689fa827328944f7413782ce0592096c195033d048627489f082171d1c4fd40cf81e6033a029c00d00a503ce23d85be81ab35a412b8021041502e61d48461021502be4d089e48113262412a406f93121c5c06a405b85f212ec1d5854f00b60f3c037401d8d7e007203cc9a1148e2f943fc401d803a15b4422401d885a00745518587068e104c543406f87ae257447a88ea80bb11ac0c9403d93e6271c02e4039915e00f44b6402f893a307a00acb1b1661003e00789ed002a0f1c3b6401593da003c4c2867f09a627ec017803900de0054037803913da003c4c2867f000a124c5a886bf137227b432b871716a61b7413786e31275005600a84d90356163a00ac9ed001e2d443b689b90cfe2aac02189850cae1c5c4fd802f16a600543688079070208740d4808903be04f2044c14713b21b5a03cc37306de0b1a037c9fb007200bc4fb84d903522a4201cc9ed0e2e003c33f89f316a21db447f806f007227b403c802e80df16d456e4039805e27ec26c8005001e27cc01c8ae315d100e64f98005001e27b438b802f017e27dc3b6867f1556010c32b808913e627ec4f589ed0e2e00bc35f80bf13ee1ecc33f898507020b941b68aab00861a7c32b89a918d206bc0c6803906da12ac508893503b60a24120806f01d100e63de872301da00e44c5408993ea10743798295172d01be0798a58806b27d46878120801f00bc00784d513f5003e00783bd13f5003e044800f13d601bc00289ed0e2e195c20e803513720d8c04e88e7015e23f41cb878310fa16343818679046224ac31f40af93f611840028363137227b438b8657083a04dc20a86f310f900d64fb802f00de00d2044c9fb011201bc01781ab0b1d022604480af13da261432b8717137223e433f81e8815f27b432b802f13ea0a344c2806f08c20b041b787170cfe23ec4fa844907b60ae2044c9fb13ee00bc4fa806f0bae27b432b89f705ca0dbc59687bd05fd003e4fd83b3015e0224002800f072e04b2007c9ed015e0224037802f08c204dc007867f0172016c4ae83d2825b27b432b8717083a2dd44c881ca817327b44c887170cae26a423085b904da26e409b8765000a172440d86070a9a02dc236879a801f118425d815312720a7c14e85cb05ee003c1e640af815e27ea05bc9a91036181c22840af93ea041c017408980de00bc16d89f680df00bc03784d513f501be4fd80af011202dc05c812d13da26444dc8005104e246c037815e825b041c01740b9805e041c4fa40b7805e02e43cf80b6817302244f989ed0e2e00bc05b89910eca26e435f81070ba21cf205bc10713e9022604480af93d627cc4f687170cfe0b22044c08913f600bc4fb82e506da24ba044c02f053a0a7c4fb89fb05ca0c82037c9ed137227cc38b86bf0ca900ee46c877d100900ce0f98419025500be4f687170cae00bc33f874f132600144fd87a9083a2644019803b0b9e31dc5778bb7027212cc21983c7097606a40de80b6807700bc019800513f602e44fb83bd00dd00ce4f687170cae00bc33f874f1326107400289f3027200cc23589ed13e62b144f58055000a1c5c33f86bf028e195c017874f0f5210744c8823f011200cc23589ed13e62b144f58055000a1c5c33f86bf028e00bc4c8865713521d3c3d4841d047e08843988739031205bc34383f7015e1ae401d864f02e620d4096408982de19cc11189090112055446888ab0c9e20d445241398e2e19fc35f81470f52264411f8c7715de10bc41b85c308662b543e18711060a1c4c03e88d10b42286c5f389af0e3d04b650385a111562292019c9ed13e62b144f580050e2e19fc35f802f1322195c4d489fb0f52107442f88d9017221544fb8a8908c20ef40bf845f0c92193c0aa812d13da19fc4f986bf000a00bc38b8657083a1ea442a817f0c9e0554324845f13f6217c61783bd08c22a2405c89f711b22b144f5899113521d3c110803313da001401787170cae107405c885f13ee10f419e403389e2063c01988ed009e068c0ce861b05ce119c4438adb096a12b41bb813900fa28fa096c16f09ae088c27888ed009e186c1738955025a206a0bfc8350eb21112044c9f313da1a1c27880890d721abc0aa803b06fe1ba44e289cc82e727cc4e08b36806f) (q (ReplayFast.packedGroup 6 0x47c2a588cd033a142c0ca88591c362e4c59382891b3d03b66ba80a9036a35f42a588cd033a142c0ca88591c362e4c0698ab9069e116c51840cb93d6088c0588aa504d2275c07681ac80931b34065804882b3323438380cb8ee62c5203dc00f13d602c4111807b0412081c10781b1036612e404e80cb05e215ec245814c81972e4400789eb180202c41118c4514c601ec3268c5b0052081c0d589ed04121ca42cf8b7b0c4e321c0808c4f178a27cc3c68b891a361e1c1f389b9188e191c35d8c210cae349463684f703e232540988845191a20b46af8d69041e250c4b484b9013a022402489851c461ecc06589b90e3e27b439483e7130a195c249822b0e0202dc2a687630ef21af445488b1140625dc43f86f2819735d405481b51afa047c06586810cf608ac07a890f04da051a065ce03135223ec16180d30aea23340ce850b032a216470d85091616367c0658308829b1eb402784170cd60c9418f89ce828f0eac09ec49107b219aa03dc00f13d600a4058822302d204f40d9807b040a2cec03e800c827b05b40b48aa5078a15ec3a184b913ae0f6208cc4630451042e4f580b1071a046408441079616005202cc66100b101164c287b3008902264f5833f0112108a076c17d03020ffa04ec39d13a5025e213842b01130e2c29b406f9be2093a031cc07003d016e4eb87ac808b29b409e402d8202313c4f98c5b178a1e34313853a80530eac4fb84a31785008e480826e802b37c40fd400f93f6005400782410b7a29ec1d981470009007e6f881c0803b2dec4f58a63172235ac62280b2801f27b400a89eb0482008c0028a8313ea1984413800f167a2bac46c87b31626007411689fb07661c5c00f80290d8e192c1298678805300144f5822d13f62fdc00088f7011e06e2011c015003a0014120800f13da02742ef805700c5007600e8241002a003c4f989ed003f00144e38827013a00b42be89970bbe2fdc46c878317de08ec2c18905146e2b9c426884f031e114200ec9ed13d6003c00289f3002a27ec120857d003e041c4fa400f93da00542308241000a209c61f89eb11b21ecc58989fb001e054c16084bb0b722b6c209859300dd003e00a8241013a001401180291a4a23640078827187e2d2c6888bb916f61ecc4fd89eb14c62e4460080f304ae346469689f5008a311c12886470e0a087c0f88c6d0e0e27cc6cf8b130e2e118433a8e030f1237c4090801d1832012444688ad119a12e402d826313962c9c5c98e1b033208540ca8745146a37e45858d7d1ad20b7c6af406f865a186202dc4d716ed00a600a8241000a23644138023169627d44fd89f30d7e05345f788b1116a17bc33f8717005200041458a6517ee010c32586a711f610c44e686dc805300544f589f50cc2143a011cc3f002a016c4f58005002a090446c88270f662c4c5dc867f0e2e118461f8223005227cc4fd815309760b040a38adb112a01bc209859300f6005426a89f30976054c38b8241123219844f0836f169e1c740008a2d0c961f5436e807d01da010436781cd004501be4fa808900de19fc38b87570216077c113406f945a192c3a781a10d9e119c0ef811e80b706ac35f89fb13e6135425d85c900b61252014c2410f6619fc38b8029002a041c4fd402993ea0224002824100de262433f8717002a23640a6802913f6135441384b9012e10143ae87570a52192c2c3414d8e7222120a3c16f02b224644fa4015848200540a38a7a8133043404c414793da051c00a8c3f0b7a27ec36584d90b1d051e00a89f3158a27b20a2cb0100fd020e4568b2700ff37c47018675047100564f6867f0f66180c38b89eb000a090441388d91626005408989fb00fe051c041822d02a612ec13c804f028a06e40dd87b50356074400086dd0c962fda0a3c241000a27ac00a81130f66209c46c89ed13f601fc5f788b10bde19fc301871713e61afc50082230dba1964325835f17ee000404087ac828b27ec25d8153045a020c002882717de22c454189f50bde30fc38b8bb911b21afc50081a9038a1b7403386590b8e0d7c0f2858080ff316400ac01513f5007e0a28528802b007c5e98014805b1eec3dc8b1b1639005601689eb003e01544f68241000a27cc35f8b1b138e15f40a3801506822b844bf807f029a0e7c46888db139e27340488a970dde064c20185a10bd211dc4958925148d05360a389c713d6015441380d7114a17145758a2d01321e04423886d073602444e7407f93da00b400f85cf06ce27d2016c01f08d627ac02a8248803f27b433f8005048223643d98603003e0d042ef8783134228cc02b887509fa01fc03189f2803f27ac00282410f66209c46c8b13187e00b41208005003e209c5f788b1167a1ecc2f78c3f13d6236458989ed0cfe180c4f986bf1402061c385822306fe25a40aa86cf0c6619ac259826d066a0cb43fc8057139d01fe1208005104e23643d988a7115219fc4f5822313422c4c4e38a0102fe1c4c078859d118a17a408d8477024209c42cc402d93d608b4271896908960534518826d065a12cc03f8bf0803f09f400f89f513d61364016427d93d609f44fa828998d20c2213ec82d000a09044f98b1b104e23644f6867f0e2e26240378beb0c6217144d18029080a1d743ab852914a2192c2c3401f8976054c61f87b313da19fc4f589890702101c367808f003d) (ReplayFast.packedGroup 6 0x99c5de8bdf13ce277c1368057071609741bc8191062e007203bc01113d6003c111803d040e06c43308a15036601cc4d080b10412083c4a187b313d619841e48595089201641238bbd08ae118c1338077123e2f7c13682d516cd007640783a68023003c4f58223007a081c0d881b30156367c4f6802901620824394864d13e606ac04e8b911802040427b8c87188e191c62286bb184207c46928c4f178a31b40ac878d18b601cc5318e230afa05fc6f8801d0d0203d404c8c131aea0214008804f007e1eb456880df16f600b43138049171206d468d88ad01522c9c00a80b3115e14e415282ab163a15941d58106810b2e4400789eb180227b400e8c13177e00a40398223016200f432689f304121ca410381ab013a15f434080991aea03d40bf8df10f66388c0d881b30156367c08084f7190e311c3238c450d7630840f88d25189e2f1463681590f1a316c531850f00022c740ba800f13d6088c01e8207036206cc0558d9f005201cc058864d13e627b41048729035602742be801d0d0202646438a631802349462287b301ea2e446098bbf0a1e000458e88af010a040462386470d7630846278bc518da1e3462d811316f6189c5c48d1b01522c9c2b2817f048e0eec71184f703e2056404d82ab020d05d66888d1900c21cd445680a9164e00540598b7b1166037c2d6861f1146024458340b38c4e02cc52f81568227147c2d6861f11462e0c048839f16bd041e2538101188e191c62286bb1842349463680491aea02743c68a6302be12ac2518d5f04f635a435b8d7d0a1a07ca042c9f30f1a2e440808c4f178a316c016850516f62e2428f85ad1816228c2a18b83073e02140df401d801e27ac4f680290162088c039803d04121ca410381ab02fe37c432689f30afa388c0d881b30156367c04e8b911802040427b8c87188e191c62286bb184207c46928c4f178a31b40ac878d18b6298c00e845300221eb406f8b7b005a189c5c48d1b020e27b44d08630820f344404c8d75015201842a58b27002a05d40ab401d801e27ac4f680290162088c039803d04121ca410381ab02fe37c471181b1036602ac6cf864d13e602745c88c01020213dc6438c470c8e311435d8c2103e234946278bc518da056462d89690a1e000400e8d75020e01cc4d0863113d9041e6888d1900c234b44568113020e057a04cc0f50f6626843c189c711b2265c092887513a211442c483f1013105fe3d989a10b4621cc1db822a807b00f40b4816d0af612e45bb417d98da34640308d2d115a306446680a90461025e04b89ea829b177c19b833100ae232a01ec07302de27b40b889a1007a18c44fa41258f062364573403d801e05b42878001035227cc5c889eb1802040427b8c87188e191c0588223188a1aec61081f11a4a2b346368159036606ac039816f13da05c44d081690f66168c6f88e2312d200a45318247007a35d40558d9f024a075404e85770e4a222c5bd88ad005a01244e58b27002a05d45854125801e27ac0b481b30156367c643822313da30040148c4500e605b40b78e2302e226842bd87b30b4606ac5c88101159a06a427b8c470c8e1aec61081f11a4a31b40ac850f0002091c01e8d7513e61e341dd8c5b1be2298c092872516f600b43138049171206d468d88ad01522c9c00a809b029a05bc03989ed02e22684318414d9a22055c6be8d6b029a2fa41518d3882eb35f46b4882d1abd055e58588110626055c645414d9a4a053204dc1b30776143c123809a829b35a46b58d5f17d2128c0538aa2824b01cc0b789ed02e22684318800f13d605a40d980ab1b3e321c11189ed180200a40588c4500e605b40b78e2302e226842bd87b30b4606ac5c88101159a06a427b8c470c8e1aec61081f11a4a31b40ac850f0002091c01e8d7518b627cc6f889691a2234640308d2d115a044c083815e822734946968d75180227b46c48d8b06aa0c4c2bb888f037e357c2168b6f183202a46b48b271afa07cc0ab8c0b18262efa083c4ab09461e4c6af884516de30644e580ed9ad203865938d7d020d02ae55083be807b27ac62d89f301621ecc3c189c7104e23642ef899715ce015c078811308420074238803d0b260cb418a841104fd00763c189eb11b2271c4138ae70162177c02b80f1022606fc5b489a10af61ecc43a87890f1a2e440808c470c8e1aec6108d2518da37c453189d1135602442c48d1111962c7468c8393066208bc6968d9f0ee2304c5e48c190ed6357c5bd801d111a1d3453f8749115a319c0db8014813b1bdc5f9407b92d227ac608844b0f5a14dc09289d680e7003c4f58223016201cc0ba816f137a0ef410481b3041e01ec243809d05e213143d6407b801e27ac11180b100e605bc32689f304121ca44de81b3035611840ba802913da29a425587930262016408f4073801e27ac11180b1075612e404e807305e20bcc5528209040e083c0d8814d0a1d01ce5c8800f13d6300408084f7190e311c32380b10446311435d8c2103e201ec19e8d5f042612e404e8675075637c47118e03189e349401489ed14c618440af8b7700e627cc62d8bc50956127c0d581b30f1a31b411a8a290196250c104813101da27ac11180b112d215bc06f80e109421eb437e89d70d9e02ac4c740ed96f6189c5c48d1b0f0e35a4076833d1abe08d410986751be2380c3c4888d14fe))) (q (ReplayFast.packedGroup 6 0x4426b84d9182601f405884d1099e250c1118969011212e47018c450f66388c52280291802298c64383ab105a357c03d82f3007a00741cf853714b61b3c0248104803b35d45c88101188e191c35d8c21046a1f740f88d2518da05643d98d9f1892229468888491a32362c696888d003a2c9c2ba88cd033a08540ca88591c36142458580d51af901ee25c8abf075627ac11180b1085218ac09e83e304da0d7c487807b0456315c518404f930a12e44f58223016225a4557882f106608ac43882110e02315c1e38217031a12a429b8162804727b41f389850f6613f4249822b004621c2024c3250cd500f6195832706462f3c335400d801e05c43c689eb044602c44b4801109ae13643d98d9f1c46133c2688a451a4a00a45c88c471802040432389ed14c6321c62286bb189e1f7461081f1007a35d40248df1009e26842be87950c62323c6888b81001a1c9434d869716f62d8c612807102b2018468c88ad003a2c9c00f8df9012e20c407a8077112e2d5402b8a131826316c01680b2812f004426c8d9f180200a45228c45007a01244f684d709a2133c3d9804f02e2268464786311a2200343928b7b02d205b42bd879515161c844c386030f1a388c04d88df0e1a025a04dc7b301ae2684523882d190a24cc255880310ea01e42b286c30db209dc4c5407382da133c26884b9078a032a006c9eb1802311400884d702e227b452284d1099e13643d98049009e26843188d11191e15f401e816902da15ec3c68223016225a46cf8e230052003441880f500ee225c2888577010a2dec04b400d9a4a003c6438b9113d630040808c470c8e311435d8c210022135c0b889ed148a134426784d90f66012402789a10c6234445c08a47120a1e544c38c8f0a5e37c401e8d750fba07c40b4816d0af6180c3c68223016225a46cf8e230052298c4e4805916f6033c5b5815900c234644568d2d01360074593801f1bf2027c1cf88df112214dc4e684b9105a00340398d5f173a35a42888d7d1715027e3d9807501ad026e00884d702e227b452284d1099e13643d98049009e26840148a47120a01645bd89c90f2a261c3018503114a237c4e6800f13d602c41cf85370022136446f8d2509ae05c44f68a4509a2133c3d98049009e26843188d110f1a321c5c88a63180231140678b6b1a3234b46f88d9f007a040462386470d7630843ee81f11702056403088ad148e24143ca89870a5e35d40b4816d0af6180c11189691c4600a425c882d12661b3c6af800d173a08bc0c880731ad202a46be8b27003e37e4585897b0aee001c40e845b032d025e25c8062810b27ac2898b551706015c62140639be235d45c88c470202191c0078c870fba1aec61081f1105a357c109888b115a34945c089eb044602c44b48a63019e2dac68c8d2d003a01cc593806280ef1ecc4d08a4701ae24cc03c401d9a4a34b46ba8101188e191c35d8c21015200b460c8b8d085a357c2bb801c80eb2684523882d190a24cc255880310ea01e42b286c304ee0d1a039c39f001e27ac0588a631722321c0168c19011e1eac3848ae505ae29f2006c6dd0cb205a40b6857b190a1b3c25583e50db6091c03e800d1549016643b8a8d1639013e0b4816d0af605c44f58223016225a425c83ab01962afc03a808b08961b3c518866b08b606041c08bdf1196113c24d830f014a0fb2024c9eb02d205b42bd89ed0022135c3d98171044602c44b484cf09a229145408ab50b5612cc1e384b9019601d45188506807b05a40b6857b02e2004426b84d90f66291401489eb13da088c46c84fd007a26843c185df00f215f40a68c8f0c5608bc2b286c3013212ac56b403d82d205b42bd89eb044602c44b484cf09a2291425c83ab01962afc03a808b08961b3c518866b03020cb4465401d846a272a008cd2500522e44623800f13d63004080864713da088c0588a63190e13dc62286bb189e30840f8807312d200f44a182090c9a081c394820f13e6316c5e281ab036206cc3c68c6d02b2027400889f51a1e00d44578d19003a1ea40278df100b235d403080a90a96012453082ed05e20b7c08c8d9f0f5a357c04b8b2701be35a40e58b7b1afa189c5c48499107620446fc811f03b628e40e181990aee08542ad8851032901663c189c7104e2364092820a809f27d464a899106e21d7a024c00f13d627b4014801113ea0074111803d040e02c432688af04121ca44f981ab013a262404f401d801e321c5c889eb180204040588223188a313c01e864d178a311c32386bb184234946368011006a012401489f5115e27b403982090e5227cc10381ab013a13dc0f88159036225a4711857d0f52262421281c3192a15dc6f8888d003a0bb416f857b1b3e357c22988ad1ad2026453f8d7501c100764fa89f3115e1ea44c48425145212ac0af4011801e27ac4f680290162088c01e82090e5219344f98207035602745c88c01020213dc6438c470c8e311435d8c2103e234946278bc518da05643c681b30362316c4b4807314c602ac6cf80110d460bc416f857b09161eb46af84530cc2013c01f80df046a388c0bf8ad116f615f46f8802d0c4e02646b48b891aea346c0da8d7d015222b459380151616055c4bd82a50556029a008c0770022003c4f58223007a081c0d98661079201cc0d88595134228540588209041e0164123845708c6) (q (ReplayFast.packedGroup 6 0x298c0588223188e27b460081010c8e00a40068055004625a45e9863b002627cc62d87050f8a1e342be8c21009e27d46878989115e1ea42b8801109ae136452287951c46367c340848301ea0824624872901be31145bd8c4f0c4e2f145c48d1902521a2438380631be200543d489890f2a1a044f9857d01ee01641e389a1148d00566ba8061015222b4593801f1bf220b409c8d5f00b5004600789eb001a02c41118013011618ec08b810b0732012401c820901b6004423287c90766110401b8a3d0af62ef2008c00f13d627b40148023001a2f4c4f9804f016227d445787a9044600e41048729040e06ac04e801113ea262432b89b911f2254c64a890c8023343c6438b91180204046228c4f178a34643c68c5b14c618ec06f8b7b0c4e2e240948c470c8e1c1461086890022367c3e285710e0e04444b4811b1c4600540a4811e802b35d403080a9164e15d400a846b07561b3c13584b9105a102c6af814b00b5018e4fa88f912a63254158405b9ad225ec5ff4039801e27ac0068bd3009e02c41118049004600a44fa87a90026022c048816f02e205b41dd89ed13ea2624057857b13ea27cc4988581035611fc01c404f93d6003411180b10026022c029804f00aa2ac42d2405984b60cac433880b092212ac0c4404f82d21692024c1690362081a01ec8b10e4e2c82011c00d13d6088c058896904e900765f481f6802306c44f58055044602c41ca80bd05ee031408480dd163100360148b91188e003c4f58c010202191c0cf89ed044602c45318c871a4a004426b84d9148a388c6cf87b3001a27d4687877308f22a0c4c48545182622046ba8969007a2684540879515be25e46f884831062159443b8209139231246148b7b0e52237c00e823301e6311403a809d0eea1544279811f184231b40ac8d1900c200d424c81c3115a02a46b58577004500f60078011005200345c88c47180204043238c87188a1aec610803d09ae13643d989eb13da27d44c4882f106208ac1c08a75078e1dcc5c88c4718020404323819f190e343c2a28d2511022e046468a830972088c05889691aea367c7118abf092e28c46af897b0896071c4458081139601cc59382090aea013c03f403d801a27d43b98b91188e003c4f58c010202191c0cf8c871a1e15146928881188a1aec6108b81191a313c0088a450052135c26c8a83127e1e3411180b112d227b46098bbf1aea367c7118c49073e14dc25c8e0313ea22bc1d584970cea2afc6af83df0896071c626847116d6047c01a856d1ad225340374023964e301400f400d802227ac522800d127d00764f984bf13d6303c1cf88d90cba15ec3d1400d801e27ac11180b10022135c26c87b3005227b400682090e5200744d0857d148e2414011883101ea08ac03b8897010a2dec02d40239722311c00789eb180204043238c87044602c40068209188a1f7435d8c2103e234943c68a6313da00a400884d909ae1ecc00e89a1148e241402c8b7b019e2dac636815913921ca40118d75078e2a046f8894312d2367c71184cf09a220b46af8235036a22b401e839f11be14dc367805b0aca1b0c024848107d2196454a86dd136e26c44e6802708ea0d3c4e58c13164e13cc031801e8093003c4f589ed0052088c058800d04121ca400884d909ae1ecc00e89a1148e241402c8b7b12d21e346438b9114c6300462280cf16d6040462386470d763084540882d1abe08d46f88d9f004635d43ee81f11a4a31b40ac81b5115a00f402d86c3013a159446f89271392291464280490956344452e84a1152a11e44c485d30c5a07e44e640759846309435986b91495018e2828c0680b727ac058839f0a6e004426b801d13da1ecc4d08a47120a0f1c540822312d22c7456f84531312113c6888049090215ec073860e8093003c00884d709b21ecc4f589ed003a2a0411180b112d20e7c29b86cf097200a400682090e52008c4d08a47078e31144a1878d1b3e388c26784d1148a300406c80631b1225ec1a780e70296116c0828317081500f626b84d90f662a044168d5f1342291c49980231aea0f1c6f88d9f1c46133c2688a451a4a27ac0588c4901ae01e43fc88751a2201d436180570aee3464240809d01e2272c6968417164e0fa400f86591bf21b7458586f91afa211460440238afa1ecc46c84fd0f06177c03c822f0d86027404c401d803a0eac25c800f13d6088c058800d0412311439489430f1a004426c8d9f09ae388c26784d1148a00a460089ed14c62e44643882d1abe00f4413882f106220cc6ba822b190a008c2558b7b0ade037c54a80f10c9627f402b84450b622d5201ec00f003a20b46af83ab097227ac11180b1001a082462289430f1a25a400884d709b21ecc6cf8e23099e134452280291802298c5c88c8700922e4462381010c8e1f7435d8c2103e2084c1d58df10972367c69289eb14c61e245418aff007a34445bd8c85019e126c5b58b11046a34644468d2d115a30644df807e809335d40118b7b1166037c22e8503018e14dc52d86cf00b5008e62381010c8e1f7435d8c2103e2084c33a8df11c0634940678b6b046a06d412788ad1ad201fc0168b2702a6272c4ad834e803b003c4f58223016200341048c450e521e3400884d709b21ecc0148c0113da298c5c88c870cae26e43478a7107ce2dec0678b6b0046013c00789eb13da) (ReplayFast.packedGroup 6 0x300406540a79b3e27cc0b380dd0b162a3c3be837f01d228dc07f404d801e06a44f98a45067a0eac0098483036200340458585045600041e5867b16621a0407a8a93097206ac45780a70956127c514804d026202bc1128c30815f06943ab826d10ae19ac07e8572814f2f6c0af404d8ba6029a009c1a913e600340458585075606ac25c8013099205542f08b31007227d44c489f5115e018422281a50eae1f7a01cc1b303620132009c7b3002612cc2308a468027003c05789f50026291404583ab036206ac25c80db016612ac24d849f0072192c32281550c66256c50483cb0a1e30c401f82250fae03f41bc85730c4a03a201cc1ab001e06a44f9808b016612ac5148003093e1ecc1d58a45036602bc4fa81b1190e311404f80b50e0a30843c68c5b0346154c0f8833d1abe084c0098d1101b600447118a0d097200344708585007206a44f9858508a616ec1848368807303d422280010796143c6188943166a00fc112804702aa060c0bc8ad11846304c5508bf91b3e2b3406e858b151e17e41bf86e90ea621a401c80ff0ae6276a00ac98711c21ecc22280150a662d543fe869b05ea1e6439140f3890a06cc0d88a45017e0dbc5508943026a2bf2070ca45141a2e3c2308e23147611a422d8d2517021ecc33a83ab1be206c425c8e0302be115417682f10af6037c6cf83cb007e19ac149894311862b345658aad01fa2c44074817d11662b02023ca2911c218cc1ff898f01fa09b41bc8573146e03a456b80468167003c0d489f300060eac25c800d013e321c62280b50e0a30843c68c5b0346154c0f88a45067a357c10980af1a2234945c0801313ea036c5068b8f036606c40088e2302be037c1ff815505e20f2c59a81ab05da367c0b38c31182605e46118bf9159a03741bf8009011611543d987330166261c4e489cc816706c452280af13ea06cc05940df85da367c52280d91a32230c56640dd9a3234945c086751be2380c6ba817d09ea0d545b440d986160c9c6c480d881b706a44f9800d011616140d981ab097205b45528459061200040aa85e114a60da206ccd7509e902be4c480af001e004c25c81ab03660eac0d489f3001a022c2c289890f66018406d88af01b208940f380dd01be06cc4c48a45036202ca06fc0df0956127c51480fd023e027407c8ad70e4a111403e8b170c51037e3d988af148a2f6c0af40dd8cd6101c1368155034a289a06cca45035612e41048c3107f6282406c80f481b705bc55289e5000209a4259844507fe03663258b408027003c64381a9188a027c05a8705184227cc3c68c5b0346154c0f88003148a0cf46af8213001a23843d98d25011619d41d58df1036606c40d584b91c061ca4107820d145e07640e9809d180203644c480af0f6622bc522833d002612ac5ed815e80271ecc0308989035606a44f9809d0b0a0eac0d981b1148a12e451485d3023e00444bb80db105e03d4528864b0c8a11442ae801302aa1d7441f84150ad60ffa06dc5d30f6601844578989014e1114528864b0c8a11440aa83a311da1efa06cc9f51a2200445c08e23018a12cc22d8469069e031c1768485014603565518b6f0197223405e40a391c21ecc209866b07d209b405186710ff1031e1a78a45067a357c33a83ab036606c425c8e030fd62f1c57e8b1106f22dbc44680bd154204d2062c3ab148a06cc0d889f50022388c688833d1abe349433a84b91c0628c455c8aa316de223405e82ed06120dbc1758aa1026a0e4401f82bb15a2263c16c80570ba902f65228d9f115a23340ce850b032a216470d8b93164e272c53f8d751ad22a3c60c8b7b1a5a11ec5668d18815f12cc23089e4814f22bc0d2875707462e8c3ed4003835227cc00680030d02029c37985850135029e001867b0d02261432b81a913e612e4006808b0b0a26e407a822b16621d6c48783ab0fc5000e0d489f3036229140d584b9001a000c04d8585137228a405383c711fe2404379801508a611b42bd80b6814f261405383bd0e55029e0d581a913e6026c4dc8a29001a16144c284b90f6602bc32b8003013606a44f9800d0b0a1ecc4c284b9082a244c00980a70cd502be4fa811f0eca018432980f90cd603d405740b793ae1e72057c26d04c1029e41783d08007029c4dc800f035227cc00685850cae06c452284b900060f1c37984530af61e74134813c800706ac0d489f314521a3c4c281b30362291425c887d124227d455f87630eb602bc009841307b21034207815f05e215ec1e58aa51862114c01f844501f21144001844b00ca0de41c287d681671ecc3958a6f1455004e1d58a45035612e44eb850f08a62934222897700261912057c729016d029e4fb8a45067902966008a56813f300426e409b93ee291419e4097980211ea045c9f7148a0cf2044cd8b058620fc56b40858f661e9203dcb8f0a8d0056598801480f315f4598822b002901de26c88dd14d501d612a89f48047035c2db802280e716ec45d406f915a07da02cc74500b1018e60587cd117901862dd876080b727d43d08a0e80b3066412c404f915a038201ccb3501d2276407f84a08053316c282802d00522e22004c9a3001100a658286f1005100de47385bb0a6607b2014c1bf1815008e1158baa803f2e7422282cd065d0056529852c802705542598406802311842ca8b5c801b003c64389eb1722)))) (q (q (ReplayFast.packedGroup 6 0x380c0144065888628f41c3813a809b37c444680d30a9601fa023cb8918260222016c00913ea026c45787b317b60032014c1e102f900260078c870352311404f80b50e0a308469280291a222e044f9878d18b6068c2a981f10006291419e8d5f0426003404d88e10f6637c40d5804d005234440078c870352311404f80b50e0a30844f9878d18b6068c2a981f10006291419e8d5f0426003404d8585002606cc0d881ab02de05b45528e23180215ec3a18309000212ac6cf8a290012209c06e8acd08f62dec2b78725083607a2004c1ab035227cc5148d9f1a22291419e8d5f0b0a349433a8df11c060024470807280131114166864b0dea011c45988b116f611ec566823501ba162c3c480090059013603284ab090a126c24f8a2900de013404585c101ad022e5228a0d171e0eac0d981b10022388c4a18209044a2c446928b81148a0cf46af8b6f1b3e19d46f88e0311862b3406e8789111a300405e40898f0a302a01bc22511c20eac0d489f3036606c452284b908a616ec29980370f3a14ac13489d701220cec4c7815d154d01be51780b280cb000c1d5800f148a06cc0d880111c46321c0d48c45013e02d43828c211a4a00a46888b8113e61e3462d81a30aa607c419e8d5f0426003404d86751be212e4701815f05da0bc42bd8d9f079600fc4a1806f001e2914001815f05da0eac0d981b10022388c64381a9188a027c05a8705184234940148d11170227cc3c68c5b0346154c0f8833d1abe084c04d86751be206ac701800d0e52019404e8c010cb20fa42098a9d01a901be5068c31171e089406f88c30cd62b34209840f081a2b2c0378d9f1a4a0774551817d151e287c0a4406f81ba2a3c07480fd089a2ab2032c00f03620bc41e5894305da321c0d48c45013e02d43828c211a4a34445c089f30f1a316c0d1855303e2000c522833d1abe084c00688e10f6619d46f881ab1c061ca410781d3013a1b7460086f9018a211422d846916de0d3c06540478f661fb2016c173111a206405e4029835227cc006809b0b0a23843d98013036606c401484830d0219ec115896301ea00041c487f91892143c02b806e8053003c522800d0f6601840168e03190e06a4622809f016a1c1461080031be20eac33a801301360cf44f9878d18b6068c2a981f11abe084c0d981b10022388c0148a0d171e22bc47084b90356022c2558a29008e209c6ba804d1b3e01940ea8089111622b412888cd159a067411a822080cb23843d98675075629142e988c3159a08d40da88ad119a0674285819510b2386c5c98b2713960b0c54e8064808f003c1fd8209008e3122045c09b001a1ecc1d58a45115e23840af845505da2292037caa115a5019629885d4809b02fc1048047844a0eac0d981b106120bac55080f3007e2b442068184805323840d489f3036606c452281ab09721ca404e8029000220bc1c4850f007e011c45787b317b5011e3f584ab1452174c3df8057009a3122014cc01035606a44f98729013a1ecc03089891abe1614692878d188a06cc0d88a45190e1114528864b01f60b0c3068b7b0f9611ec6098acd14ae08d444680471aea272c2a588cd033a142c0ca88591c362e4c59380d31b3e35f40558d69171e00a2026caa115a1011e4578827044d00b60078c870352311404f80b50e0a30844f9878d18b6068c2a981f10006291419e8d5f0426003404d85851a4a12e455f83ab1be206cc0d881ab02de05b40ec81ef154a388c600857b0e860c2400089d716b212ac6cf844508260aa415680fb025627645bd806501d22b5c23d83df0d9e045455c8acd171e08d40168c13111a14340374013835227cc0d5800d011616140098a930cf608ac5988047007227d445781a50eae0b3c4a786a50c120e943488c3c808f06a44f9800d01161614009867b166208ac54981ab008e27d44578757059e18a435286910da5011e00183ab001e29140d98013090606c40088e23035227cc006808b0b0a08ac00088e1190e311404f80b50e0a30843c68c5b0346154c0f88d250796250c33d8b311be20cf46af8213009a34445c080af0956121424f80b318620894023845b1802031a023c00f013e004c5228483001a000c6f8808b035227cc2c2867b166206c41158001079623846438c45016a1c14610878d18b6068c2a981f1067a357c109804d1a4a34445c080af0956121424f80b3141a2e3c4618acd1862089459a849b075606cc0088e230a1e00fc4a1868101ea06ac25c804702aa060c0bc8ad11542029c1bc82a1054e2b2c4c7847c816734441d58a45036606c40088e231a4a250c0d489f30356074c0988c01018a116c23480c6815f003c64381a9188a027c05a8705184234940268d11170227cc3c68c5b0346154c0f88003148a0cf46af8213075606cc009848303620044711800d0116161411580010a1e00fc47083cb128619ec598868101ea19d46f881ab0972380c0af82ed015e003c522800302be0bb464381a9188a027c05a8705184234940268d11170227cc3c68c5b0346154c0f8833d1abe084c1d581b30026120c0d880111c460034470808b0b0a08ac00083cb128619ec59886751be206ac25c8e030e52083c0e9809d18020314259845b08d2028c1a780d4815f28346188b35171e089446180df159a19ac11a840f081a2b2c053815507fe0384226834f1622) (q (ReplayFast.packedGroup 6 0xc25c809f190e349447084b1160631240398b7b128627d468887b7003a0f1c379801109ae13442678e230032103c588804b1102191c109870518422e045b780291ad230646968d19178a311462740199be219ac18583271b1235d404b86470e0a30840f88213111622b403f8b27139608d45e28c45189d00463db800f05e20bcc55289431a4a12e404f8c87040e080424a8223044a30041078c4509362e3c23d80b50d76313c5888c21178a220411a821300320044711401d802600bc41982ed001a23846248d110f6e12c45bd80730f66367c4f9882d1abe12e4007809f190e00741d58abf0046135c7118a470966304c04b86470e0a30840f88213006e008c26784d109ae27cc017801d05da103c622802c806f101c0218df10cd609b41858327146e36246ba8acf111622b4600807f14ae2c9c60680371395010e0aa878f173a178201bcbc50469008e4f9802f003a0eac009883305da00344708c4913ea003c58182f105e62a9400184b9040e080424a8225041e311424d802d00231184008835f07ae0eba00ec00d05da004c41988e100e61ecc17882f3154a161425c86571372261401b84d709120074011866b0eb6073a01bc7b3130a29b400989b90cae00344708c4913ea22945818585000612e418e8bdd109e0eac0a189210022105400e866a805f004c00689f30b0a003c01b800309720f1c24684d9008218ac24d84d1008e11ac29a83cf099e03f41ea802f0f5222bc3f6882f045611e403b8989157e2d6c095826b0532027c62280b50e0a316c3c6800b190e30842a9882d1abe2384030866f16f6304c04b8c4f178a1a841098043131a1e9c6878d1b00a61694040833907be2e3c6008068808f003c04f8003001a004c4f98585006e12e41e3848d09b2010462280b50e0a316c3c6800b190e30842a9862b09362afc6cf84d71c4612ac26784d1105a357c69281f111c21ecc10980d70b76169c2e08b7b009a26244af89f51a222e04023826d071219ac5ce8413081a03f402d8af91546277c2b98ad680b72dbc0148d69183234b468c8bc50096313a023c5a716f602d43828c2118b627cc3c6800b0aa607c410987b311c234943fc8c130bfa17ac04b8b8f174e313c3c28bc500c608d468c8b29008d01366098013007a00343d9800f000612e401b83c7091a136447080d70b4e2dec2dd882d1abe321c04f89f30b0a010462280b50e0a308462d878d0016154c0f882131a4a367c26b8e23012e313c5e28235005235a40218d111a3220a46008a568097300423d40479ad200a2021cdf109b2367c26b8e2300ee31245c28d75012a0b8436081b512e6180c37a88ad13461c340a24041920223fc5298368806f004c00689f30b0a000c25c801f16ee321424d849f09ae13642688c45005a11ac2b380fd079e0f5401787a9115e29d441787ec805f11ac2b3840d09720eac50b829913ea02b44d9808100ba15e40258075008201ac0cd8aca805b003c04f80b50e0a316c4f9878d0016321c61085531b3e388c4168d5f0026003469281f111c21ecc10980d70b76169c2e08b7b1826025c6278bc5046a00a46b4802d1312344468c80a5105100b63958a6f0cf6250c5c28b11029d00a633a8df11c06093c6ba8789111a29fc041401f802600342c2800309722ddc26b8147003b09b43d98871105e243a00cc00f190e027c62280b50e0a30845c084b9157e19d41d58df105da367c4f9878d18b6380c0068101189e2f1468c817d1a5a03645478789183219ac5bd888d0066189c4568b890039004e1d589f7000612e440540098a662d52001c00d000600e452289f50f52026c457800909562f6c0af4009801e000c01c83ab013609ac23588530ace103400689f50f52002400981a913e622bc4c48415097213240aa81ab1452047c04e8ad70cee1a5430488430fd9004e0d981b1148a12e405f82ed071e069c4a189d5027500260d489f308d6159c20a83ab097213240aa81b3036206ac0b7817102da15ec3a184ab145227d44c4811f013a19dc34a89670fce18c2001c00913ea026c457805b1312343c00688e10f66003c64381a9188a027c05a8705184227cc3c68c5b0346154c0f880130972000c55f83ab148a06ac01687eb095628a408f8bd503d61bdc04e813115ae305c392807d16f6006400781a913e6000c1d58a45097200b43f584ab0356002404d8a29023e2b5c03e809d0e4a04c424f8c87188a027c05a870518420cf46af81c713ea22bc00685851a4a343c5c0878d18b6068c2a981f10ee632344c487b3002619d46f881b31c0605bc0b88aa51c460184600800113ae2d642228415059a19dc34a86091096362c44680bd06b603ac1ae89d501f900665068b8f005e2b3400f800f148a0cf46af8b7b001a12e455f81eb182e0eac3f584ab035227cc0d58131141a2e3c0178acd006a35a424f8bc7190e311404f80b50e0a30840e38d251a1e2e043c68c5b0346154c0f889f50ee6323405f89430412089400c89f30f1a316c41e8047093100660de8029179a15dc4c780b702c20d6c00c4029809a388c481806503ad007e6cf80291c46259462480d7105e210c30480430b82003447080d7001e291450683ab09721fac24f81a913e616140d58943166a082401b8b85059a007c1018091068a09b443580ef01c619aa014cd2517021dcc64686751be2) (ReplayFast.packedGroup 6 0x34c5858ba7115a072c6fc81db14720e0c02c402d93160ecc26b8aed095611442b686d50cb20d7c2c04023801e00241d9800d000600444f9801f13ea112426b816f0afa26842c28013002a081c10c8aed093e126c00e8a5306d1007626b80bf05da0dbc0604015836206cc2ca8022802723841d989a100020bc4123802d0fa1002600189a113e615f4008800d0f66238400e8003001a23843d9802f1826004441789050cb61dfc00080151b3e00244f9801f1a221edc2c280131be2388c4168d5f1a4a316c007809f190e311405a8705184207c4109803306922fe425c8c4f16ee2f1417982351a322a94696820704462e3c01a83fb1166211c1698d8b16e235a44468a7f1aea013a01ac00f001200bc000800313e62414622803309722ddc1798aa5040e088c5c78219044a0034008801f1a22321c04f87b318260d245fc8c4f178a346405a8705184220b46af82350ca21edc0f88213105e1ddc32d80151b3e16140098e231a4a1e3462d86df063a083c3b48b890dda35a46f883ab15da164424d8a951622212c5f48d8b03ee223453f854a806720b46af800d000600444f9801f13ea34443db800f190e027c05a8705184207c41098d25170226843d9802f120a23842ee882f0eee304c000817b002a367c0048585002637c4711857d0f1a316c161809905a235d444588ad006602c41e583fb171e039c45988c315462dec6278b6f0f0a2f1445e8d19171220a45f481f6806737c468887b7001e321c04f80b50e0a30840f88213111622b46928c5b180212e45bb82f3154a07fc1118b8f11862efc6278bc5046a34644e5882901d900be00a801113e600342c280030afa294c1b44015801212e461c4009801a23843d9801113e6161400189a10afa06ac0d881b3005e002441982f10af60f2c5528453021a11143bf85dd025a196c3bb80331316114404e8729166a24441a28bd9109e2134250400993e606cc0d881ab001a000c008858511c21ecc00389a10afa00d405d85c107960eec000807904562c7400481370ef612e424884ab1452005422889750cbe027449186950ced00d64f9802f036606ac0068003002223843d989a1006a000441789050efe177432d8777154a262c25c83ab134227cc24884ab14521284228884f0cbe04c45ec8b35068a049a01ac9f3036606ac00680030022161447087b3134201e41158b1d0012114c09b83bb0ef612e424884ab1452114432f809d0d361a544ba89230ced00ce4f98a29122a21342fd8bd8805f06cc0d8800d0006004400f89f511c216144d0857d05da2a84011800107721cbc016cb1d04da04da011c1b30362143c5528453007e111456880570259007e2c287d30f6608ac0308b1c803b136406b8a470033241452940098afa2c74529800880271ecc4d083b70456168a008c82d13ed001e39d88e3133d000e008899d001e000c00889bb1c46054c10e882d1abe004c25c809f001a321c69288e10f66001c41982f305da0bc41398af317b62c0c62480731b3e2a945bd85b7116a0dd454c89f51a22250c268848918021edc622847b016a1aec61081f11702084c00c86f31be22afc4ad834f003e00cc20780fd131e2c445b78029111a35a44568c1900fe34b45938d19139635d45398af7061a04fc1d3878d05aa2dac0fe801d019d007e25c800d000e0bb44708013106601cc3d98af30b6e000c008800f043a26ec17982f1154a2f6c45a8b031532250c1ba84d1091200643798abf105a357c62489f51a221edc6438c45013e02d41398b7b180211ec35d8c2103e2084c3518d9f1c460b0401184b3014604aa00ec5fd171d00661768833189227d43d981530972291c25989f911da0b044ee832506160c7c15f81c500da21ec4c740078f6600344708d25001e000c00889bb1c46054c10e882d1abe004c25c809f190e00641e3848d0c56136426884cf0956367c06b85b70b76169c0208b7b18022afc4ad849b08f6311409986470fba1aec61081f10426008c20983d701fa0d7c00e8c4508f6313c6f880d71b3e0f1c711898908f22a0c5c28d7518260b8417e8a5712e6180c4d18007111622b403f8b27139608d40b2834d00e228a40678349171e174c2fe82be803b27d46888b81005a2dbc0148d69183234b468c801f188a169c5bd85c10b761ecc47084b9190e1e345b580cf171e023c2fe81c50dfa007425987f90712294c5ce864b09421b743948572803b2dec23d8c4f078e349425c8c871412304c52b801d01020724033843f15962c8a00fc93f00f6059200cc7b3001a2384692800f000600444dd8e2302a608744168d5f002612e404f8c87148e12cc60980190f66000c008821d130a007c5378045075500661d58abf16ee1ac46428a31075a256c4fc82c109a2133c6cf80d7188a126c13683d701fa16dc2d385c1016a0d7c5bd809718021f7435d8c4f14ae30840f88213003227d46888b81003a02040438aa5087e07144a1803f00ce2b2c072402d96221c540e48c1c8047169c5bd87b311c2349433582c104da12cc40187f9182617f452b8b8f019e0d3411a80291ad200d428284f300420d245678aa3100e053a00ec3df0e2a149c5b78d190afe00a200cc1a514e90046009800d005e0bcc1788011053226cc4fa87a9115e2f6a008c02f05da367c00782f105e62a940098833001a27cc2c2882d1abe))) (q (q (ReplayFast.packedGroup 6 0x15a42b785e30c2a185c006800b0026000400389f713d627a445985a70d622ed2003c9f30afa161400380f5004a0434598877708a20074328865f0cee1ab44628a94804b00042be89e91166317c0068b1c80430214000401f93d227dc459856f10621f3c1f989e90e4a15bc361801f0ca21bdc370401f93d222cc2d686410ac5006e26c8b1f18962c3a00bc1b103661692008c1ab0c71002e4f487250b2d000600589f3000227ac4fd89e90b4e06a447087b307562e34171801113ed002e41689f7000227ac4f485a71166002c3d980a0801727bc00f89fb0016006c01180170755007e00089eb13d2169c4fb88b31769006e4fd800113d627a44708272802f11ac1c7826b097214d45ad846b05062954346815a8017006c00b89fb001612e4046401b93f6135c005401793ee00044f589e9002e002c4f780230171005e2d388b31769005604e89f08027261c01e400b93de27ec4f8800b002600540d581b3036220b44fd83ab13d200044f585a711c2006c3d9802313ee22cc5e48bb9104e15bc25c82ed05d6124455280d10956166c18c8b9b0dee21a461b4015800227a44f5800b002627ec1d588e10b4e0b8a009c9e913f600e441689f68017004c4f8878d13f60eac33a8df113d200044f585a711c2006c3d98b7906a62e3c54f82510c8e304c40b877513de388c692819f1c0635d400284b9105a2afc64389f71abe3084008856f0aa607c41718213188a06ac0d48acd18b631b411a801f036a2e2468d8505015235a42a58d7d119a0674285819510b2386c5c980d309da0d5416183df15b2002a009c82d13d227dc34789ec8023136406b4001800220b2007c5b10dfd003601a89e8800301044fb89fb16f227a44f88c450f1a00044f6868f075627bc25c800f1aea001464384d709b2088c7118d9f11661ecc3328c0108f6313c00884ab136e26c4248883305e20bcc4d388a50bde117455285c111be009c609803114ae31345b5800d00aa017c02e401193d227ec4fb8041000227b44f789f1001e001426b84d9004631145bc87b311661994600847b189e2e446cf8e230446321c6ba868f075612e434587250f1a15bc54a86590ca20d7c6098a57004a003415980550b4a032401f400f93f627a44fb800109b20042006cd5f16f20d4c05a847b0d7630843ee81f1042634946f889f7046a06d401488ad1ad201fc2828b27001a272c010800e800327a44fb89f10ade01044fd803b097227b44598725075627bc002801703560004419882f10622564023400196f20d4c62280b513e227ec020803b13ee27a42b789ed0e4a1a3c4f78005002e06a43828015190e30842a981ab0f1606c425c8223157e0eac33a8df100461ecc4598d751abe380c00084ab0fd60bc4176857b143a367c5eb8a4d0126388c0788c0108f62b343508213007e349411a8013047e3444161863502d500064f489f713e215bc39281ab0f161ecc45983f5021e1f3c1f98a95023a1b6c3258519047a08dc02182450206176c2e08c5f07f218d40008361140603c4028850e807f11ac1cd826b142e0a1c02f821a802f088c1d584b913e2164400b8b77152a0bcc32c8aa506be28740ff403b93ee209c4f7804113ee27ec4f489ed11661ecc01f804b035606c401d84ab0089012e4f489f7177200fc4f7822313f60eac0ff816d02d21602024c4490b2a0502022c15f05da15ec191832b151e011201dc9e913ee27c42b787250f1622cc54a8b9b021e166c36d864b10de08dc122823d140600ea023ca950f62192c62f402596f227a45b580250a4d00ee01d8c5e808b024c4e740438486092a020c9f313f606a449f89ee807f03342d487b3179100e626c80108027380c6f88675002500de62f80358a26251a010c02112f500c64f5803113dd0096010818b019d00365c889eb004a0032019c5a71482266a00dc01b13d500be15a8abc805b088c55281fe804727c4011882d13ed008e4f489ed0e4a27d428f88b9004615bc28a89f513da03ec28f89890501008e4f485610cd1004e0be842d1abe27dc6ba817d131a004a00ec523128a007200fcb79171e22f200ec6b50a45006e30984e0803327ac11180c30245005605a819e8023209c57f400b9806002a007cb9113d62de44f489cb035e35f46b48505049a13ca006cc3b09e5002e69284f90a91000e00189fa8013209c00a400393da1ecc0078009035226ec0088003001a002c26c89a111c2291c06b89070031002e007800903520874103816d097e06a410e80490af62dda004c9f3000600440068009001605bc26b8285003e27d2009c01b0aee08fa005c00313e615f4008800d001613642c2801c801700244f9800b001a000c008801f13ea014c009401d91060da42dd810c802b271c0924013897211ac13583ab0b020d7c0a88ba90929002e0088003001a00e400f89f480130044011882f160620b46af800f0012135c0b7800d000627cc2be89a10022161400f89f5002600541038219044a0ecc576849f09362c446928d11190e311404f8223171e23843d980231826230c6278bc51a3234b460c8d69025a015c0bb882f120a196c1db8df10efe1ddc2ee8449003a367c05a870518422e045b784ab0f1a316c005855303e2084c18e8c01005a07741a486510ed20b1454a8b890ade213c4258be916f62f646c58b71107a17ac4468a7f1aea) (ReplayFast.packedGroup 4 0x5e00389ef09ae0ecc0118017036606c40244017800e135c1d989eb13d2169c47082e28027135c0b789f306ea087425f8c0f0192004445f400f93d222cc417803701e9001e00389f0801b22cc41388a0800f00044f480070026005c35f8ae313de1ecc4f6867f0afa15640fa800f021a003200bc9f3000e004c4fd89e9025e2ee44fb81a904bd004e003800513dd00460d980c303fd001e41689e913da000400889f30afa001c2d685b1021a00364418000801727ec06480c307762bb425583f3152a00bc3e7400793ee27b400889f3000215f44f488b30f66003407a889d13d227dc45989ed128e148400889f313f6002c4f780070446008c26c80cd05da0e4c009801905062c9400b83bb04ca00b2009c00113ee15f44f488b3001a03d42b78725047a178c00989a10f66291c4538905021a237c5ce84fb003e150c00a80911362114463089cf0ef600ac02b8813032100464f6801113d227dc45987b3001a000435888771386043433d8020802300044f485ad0b6226840868950801727b400389e913ee22cc2b780010b4e002c00685e30bea17b42f989fb004e27cc2be858501ea006c012810d166222843bb801d13161b9432f80110dd5009e35888a1106220bc086822b010900764f485a712f9001e4fb89ed13d21c944f585a71166)) (q (ReplayFast.packedGroup 3 0x5bc000800505220a2c2878662800b008c3108006800327ec003802309ae27bc0b78285001a27cc00589ef0446001c0b784d713d227c44fb856f000a00043c189ed0e4a2684459882711b200243d98803173e048400a81ab17c2266c451400d8352002c4f78223000e05bc26b800513ee27a44cd88d9001a27dc00289e9177226b2005c9e9000a27dc011800713d627bc54780b8800b27ec003802313e227bc00284d702de005c1118011001606c4515400b93de27c40028017000e135c4f689bd0026078c4f4800702de135c01989f113d21c944fb88b30ade08f42e680010afa003c0054013800e27c44f780050026) (ReplayFast.packedGroup 0 0x4f88001000627ba000c0070002135c4fd400193f6008c00383b313de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040800080080000000400000000000000000a0008000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040800080080000000400000000000000000a0008000000810100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040800080080000000400000000000000000a0008000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 87, 101, 103, 174, 207, 219, 235, 242, 250] 0x4040800080080000000400000000000000000a0008000000810100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
