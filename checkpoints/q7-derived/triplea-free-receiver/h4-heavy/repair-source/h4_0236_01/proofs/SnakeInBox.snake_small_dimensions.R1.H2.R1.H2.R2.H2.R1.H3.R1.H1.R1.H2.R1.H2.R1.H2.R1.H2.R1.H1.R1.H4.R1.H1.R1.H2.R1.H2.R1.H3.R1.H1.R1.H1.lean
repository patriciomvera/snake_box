import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x13766727e)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xc217c2d81f) (leaf 0x7e07c))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021f43c841) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x2bd)) (leaf 0x1822c450841)) (.fork (leaf 0x1e21c437869) (leaf 0xb7567236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x15eeb6294)) (leaf 0x1ea2d452895)) (.fork (leaf 0xe21a433849) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a2b446885) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104a07) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822844c891) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x149e8c288)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1c218428821) (leaf 0x820e410819))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x18e29c47887) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1d2324638c5)) (.fork (leaf 0xfe1dc33857) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x13a26c4a88d) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x17aeee2a4)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1c43682d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16e2a453887) (leaf 0x12ce524a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 38 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(start h 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 43 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1428d4)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xc217c2e851) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x115183) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1b62744d88b) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x16ced229c)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf61b435863) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a625c4a893) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1e2384688cd)) (.fork (leaf 0x1fa1f43685d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023fc7d87f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x15369f53c)) (leaf 0x1e230458831)) (.fork (leaf 0xd219431825) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1c237450861)) (.fork (leaf 0x11e23445883) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1d633c668cb)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xc958b240))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x14227c4b88f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x188f0a2ac)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xfe1c43784f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x12689c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x114201)) (.fork (leaf 0x1d22a453889) (leaf 0x13165b4b4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 46 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(bitC h 63 1 3 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x13b66f280)) (leaf 0x3543a8570ac1562884502a)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021c430841) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e21c434851) (leaf 0x11c808))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1e23bc74871)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x165ec4298)) (leaf 0x17e2dc59897)) (.fork (leaf 0xf21a432829) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19e23c4580f) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1de33c6388f)) (.fork (leaf 0x1fa1f43d875) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xea15429815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c62cc528a3) (leaf 0x126645488)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1468dc)) (leaf 0x1822c456891)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x116a2b)) (.fork (leaf 0x15226448889) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1b234464849)) (.fork (leaf 0xf21dc3a869) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1141f7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x181efc5f6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfe1c43786b) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12f6574ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 39 6 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(inc h 51 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x145683286)) (leaf 0x1da2b45282d)) (.fork (leaf 0xc21742c851) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1121dd)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae32463847)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x2023c458871)) (.fork (leaf 0x1b626c4581b) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x173ee02a0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe21b43582d) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1181e9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1aa34c49853)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16a29442825) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1576a754c)) (leaf 0x16e2d459893)) (.fork (leaf 0xee1a433863) (leaf 0x1021e420839))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1d639471863)) (.fork (leaf 0x19a23445885) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba344668cb)) (.fork (leaf 0xfe1ec3583b) (leaf 0xccd92242))) (.fork (.fork (leaf 0xe218428849) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1c22844f899) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x158900)) (leaf 0x118a2f)) (.fork (leaf 0x10716f) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1422644b889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1b23244c859)) (.fork (leaf 0x1021fc3c861) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x60040)) (.fork (leaf 0x1622a444829) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 42 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 77 [69, 109, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [90, 66, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 47 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 63 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1408d0)) (leaf 0x1762ac5182b)) (.fork (leaf 0xc217c2b81f) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021f430841) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21b428831) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1e23bc768b1)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1626bd296)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xd219c24829) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11218d) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1be3446788f)) (.fork (leaf 0x10c17b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x10e1a1) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x14c69128a)) (leaf 0x1e2304588af)) (.fork (leaf 0x380400610bc17028020) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1fe37c6785f)) (.fork (leaf 0x19226444885) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b232462849)) (.fork (leaf 0x105177) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfa1b43282d) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x10113f) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13225442815) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea35469895)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x2023fc788e1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12de544a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 44 5 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x142e7e284)) (leaf 0x1622b45282d)) (.fork (leaf 0xc217c2c821) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14a23442805) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1e23a468871)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1706d929e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1ac3182b) (leaf 0x15229444885))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d2394648a9)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234464851)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023fc778df)) (.fork (leaf 0x15229442825) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1546a1540)) (leaf 0x1161b1)) (.fork (leaf 0xea19431825) (leaf 0x1da2b43682d))) (.fork (.fork (leaf 0x105139) (leaf 0x1c234450861)) (.fork (leaf 0x19623c45883) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1b63346584b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11a804))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1422644b895) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3e871) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x4e01c)) (.fork (leaf 0x1622a452829) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 41 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 66 [70, 82, 2] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 46 7 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x13e6754e8)) (leaf 0x1622b4558a5)) (.fork (leaf 0x10915f) (leaf 0x11221404805))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746689d)) (.fork (leaf 0x3043085109211421841802) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x19231442845)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc58871)) (.fork (leaf 0x13a26c4988b) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1696cb29a)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1d21e438869) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16224447889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d43685d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1c62cc51883) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x150e9a28c)) (leaf 0x1e2304588a9)) (.fork (leaf 0x1c61ac33863) (leaf 0x820e418829))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023846f861)) (.fork (leaf 0x15226444809) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xf21dc2c839) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1857032aa)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1c437867) (leaf 0x119882))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1ae2644b887) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1be35c69897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x4004047e0f81e038060080)) (.fork (leaf 0x15229c52829) (leaf 0x1306594b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 40 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 45 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 112 [111, 128, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 44, 28] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(low h 128 [126, 124, 120, 112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1448d8)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1c21842e851) (leaf 0x1322540c815))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c237c6d85f)) (.fork (leaf 0x12e23c43883) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1e43b857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10714b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1776e72a2)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfa1c436865) (leaf 0x1c236450899))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2744a893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1171a5) (leaf 0x12be5049e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x15b6af55c)) (leaf 0x1762dc59893)) (.fork (leaf 0xee19c31847) (leaf 0x19231c24847))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1d638c51863)) (.fork (leaf 0x19a2b44888d) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x19a3144684d)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1422744c821) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2b5)) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21bc36851) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1b22644b819) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba36c698cb)) (.fork (leaf 0x2022043f871) (leaf 0x12781e))) (.fork (.fork (leaf 0x10615d) (leaf 0x6604c)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 48 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(start h 2 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(filled h 37 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x13866927e)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xc217c2b84f) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021f438841) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x63e)) (leaf 0x20230450841)) (.fork (leaf 0xe21b434851) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1b22844c819) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x14b8e6)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xf21a433849) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ea394718c5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10817b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb215429815) (leaf 0x2023f47687d)) (.fork (leaf 0x1822844c821) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1458da)) (leaf 0x1822c4578a9)) (.fork (leaf 0x380400610b816028020) (leaf 0x14226410819))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x15226444887) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b2344648c5)) (.fork (leaf 0x101177) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1538f6)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe21b42682d) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2644a885) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12581a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x16e2a453827) (leaf 0x12d6534a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 38 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(finish h)⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 104, 108] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x141e7c284)) (leaf 0x1622b45288d)) (.fork (leaf 0x1c21842f85d) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746689d)) (.fork (leaf 0x14a23444885) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1181c5)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762744d81b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x14f8ee)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xf61bc35863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a626c4b893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1e234466851)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x153ea053e)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xda19431845) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x2023846c861)) (.fork (leaf 0x15623c4688b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x15787e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1de1fc3886f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e25c43817) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b899)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x118201)) (.fork (leaf 0x1622a452889) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 41 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(prev h 46 6 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(bitC h 63 1 5 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x13be704de)) (leaf 0x10f1ab)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x12621441803) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19a32462885)) (.fork (leaf 0x1e220438831) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc688b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x14d8ea)) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21c434849) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c718a7)) (.fork (leaf 0x1622444788d) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x123896))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1c62cc538a3) (leaf 0x126e4648a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x14fe9828c)) (leaf 0x1822c456831)) (.fork (leaf 0x1c61ac32863) (leaf 0x720dc14827))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1922a448889) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21dc3a839) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1558fa)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe21bc3582f) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c698c7)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x2023c4708c1)) (.fork (leaf 0x15229c52889) (leaf 0x12fe584ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 45 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x146685286)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1c21842e859) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12e23c44887) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce32463847)) (.fork (leaf 0x10a175) (leaf 0xc057923a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x151872)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13225449885) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10f1a5) (leaf 0x12b64f278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x157ea854e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xde19c31847) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2b44688b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3346588d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe218428811) (leaf 0x2023f47d87d)) (.fork (leaf 0x1822844e899) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x18ff1862e)) (leaf 0x2023045f8b1)) (.fork (leaf 0x10a16f) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422644b819) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1141d9)) (.fork (leaf 0x1021fc38861) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xc3)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 42 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 35 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(prev h 47 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 63 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x13a66d280)) (leaf 0x1762ac4582b)) (.fork (leaf 0xfe1842f84f) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1021e438841) (leaf 0xe55c3250)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e21c436831) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x1e23bc748d1)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14c8e8)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe21a432849) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c718c7)) (.fork (leaf 0x11518d) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x125e44486)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x14d69328a)) (leaf 0x1622b454891)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1922a444885) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19231444849)) (.fork (leaf 0x108177) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1816fb2a8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1b42682d) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a885) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023fc708c1)) (.fork (leaf 0x16e29c51827) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 39 4 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [98, 68, 36] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1438d6)) (leaf 0x1da2c45682d)) (.fork (leaf 0xc217c28821) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x3105209411822042804) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21d432855) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1508f0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1c43686b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x1a62cc4d893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1ae35469853)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x124818))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023fc7787f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x156ea6290)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf21dc1c837))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19626c4788b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x121812))) (.fork (.fork (leaf 0xc214426811) (leaf 0x110a1f)) (.fork (leaf 0x1822844f89d) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x18c711620)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x10416f) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22644b895) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1b235464899)) (.fork (leaf 0x1021fc3e841) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x5a034)) (.fork (leaf 0x1d22a452829) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 127 [128, 119, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 62 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x13f6774ec)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x10c15f) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3846e85d)) (.fork (leaf 0x111183) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1aa33462845)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1e23b4748b1)) (.fork (leaf 0x13a26c4981b) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x14e8ec)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21a424829) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22844888f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1a233464891)) (.fork (leaf 0xfa1d42e83d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1478de)) (leaf 0x1e22c454891)) (.fork (leaf 0x1c61ac31823) (leaf 0xf21a41c829))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c237468861)) (.fork (leaf 0x3103205409011221842008) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d42c839) (leaf 0x120810))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x1568fc)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21bc3382f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e2644b817) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x1d22c4548a7) (leaf 0x130e5a4b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 40 7 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(bitC h 0 1 2 (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x148e8a288)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1c21842c851) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6b85f)) (.fork (leaf 0x14e25c47887) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1151c7)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1528f4)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21b43282d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13a2644a885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1ec3783f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x15229c51827) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14a8e4)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xce18c23827) (leaf 0xe21a428849))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d2394718c5)) (.fork (leaf 0x19a27446885) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x102a03) (leaf 0x122814))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1c23045089d) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x2b9)) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc34851) (leaf 0x11b806))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1b22844c895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021f43c871) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf3)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 43 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(start h 4 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x137e6827e)) (leaf 0x1762b45582b)) (.fork (leaf 0x1be1842f85b) (leaf 0x7f07e))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021f438861) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2bf)) (leaf 0x20230458841)) (.fork (leaf 0xe21bc28831) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x14226444819) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14b866)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xe21a433829) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10617b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023f47a87d)) (.fork (leaf 0x1c230450899) (leaf 0x124641274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x14585a)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1c220430821) (leaf 0xc216410819))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13222443885) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b2344648c7)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x10f1f5)) (.fork (leaf 0x1ba2744d895) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x153876)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1da1f43886d) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13a2644a815) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 38 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(start h 7 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 48 [64, 16, 112] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x14167b284)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xc217c2e821) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x117183) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1111c5)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1e23b458871)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x14f86e)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xda1ac3182b) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a626c4a893) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1e234466891)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16a2a452885) (leaf 0x128e4a492)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x153ea028e)) (leaf 0x3603c0600b115c2b048030)) (.fork (leaf 0xea1b432863) (leaf 0x820f41882d))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1c236468861)) (.fork (leaf 0x13623c4688b) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1be2844f88f) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x188f0a612)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xfe1c43782f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x116201)) (.fork (leaf 0x1d22a453829) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 41 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 46 6 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 61 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(bitC h 63 1 4 (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x13be70280)) (leaf 0x3542e8570ac1562884502a)) (.fork (leaf 0x1be1842f81f) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12621c42883) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e21c434831) (leaf 0x11c888))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c4778b1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x14d86a)) (leaf 0x17e2dc59837)) (.fork (leaf 0xd219424829) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c718c7)) (.fork (leaf 0x1422444788d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x123816))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1c62ac538a3) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x14f69728c)) (leaf 0x1e2304588ad)) (.fork (leaf 0x1c619c32863) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1181df)) (.fork (leaf 0x19226448889) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21dc3a859) (leaf 0xc6585308))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x15587a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe21bc3584f) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b235c69897)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x2023f4708c1)) (.fork (leaf 0x1622a4538a5) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 39 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 45 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x145e84286)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1021842e859) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1151dd)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ce32463887)) (.fork (leaf 0x105175) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1e234458871)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x173ee05be)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1b43584d) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13a2644a893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x157ea8290)) (leaf 0x16e2d459833)) (.fork (leaf 0xee1bc33863) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ca38c51863)) (.fork (leaf 0x19a2744688b) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc214424811) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1422744c891) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x18ff182b0)) (leaf 0x1822fc588a1)) (.fork (leaf 0x108a0f) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1b22844c897) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3b03e0700d91ac35064058)) (.fork (leaf 0x1021fc3c841) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x43)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 42 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 63 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x139e6c280)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1be1842f857) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e438861) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1e21c436851) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x2023c4778e9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x14c868)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21c434865) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11318d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x19e32c6388f)) (.fork (leaf 0x1fa2043e87b) (leaf 0xd259d244))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1141a1) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x14ce9228a)) (leaf 0x1822c4568a9)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x13222442809) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1d232462849)) (.fork (leaf 0x106a0b) (leaf 0xc458123c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1548f8)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1942682d) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc788c1)) (.fork (leaf 0x16e29c51887) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 39 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x143856)) (leaf 0x1622b44682d)) (.fork (leaf 0x1c21842f859) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3744e85d)) (.fork (leaf 0x18a29442805) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19e32463847)) (.fork (leaf 0x1ea1f43c875) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1e23a458871)) (.fork (leaf 0x17626c4981b) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1706d95b0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf61ac3182b) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1a626c49883) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x1e238468851)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023fc778bf)) (.fork (leaf 0x16a2b452885) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1488e0)) (leaf 0x1171b1)) (.fork (leaf 0xca18c22825) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0x108139) (leaf 0x20238450861)) (.fork (leaf 0x15626c4788b) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1ec3583b) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e899) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x11a884))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13225c4a889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3e861) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x54028)) (.fork (leaf 0x1d22a452889) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 54 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 47 1 (by decide))⟩,(bitC h 23 1 5 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x13ee764ea)) (leaf 0x1622b45588d)) (.fork (leaf 0x10aa13) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3846e89d)) (.fork (leaf 0x3043085109211421842083) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa33462885)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762744d893) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x14e86c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xe21a424829) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1622844888f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16a2a4528a3) (leaf 0x127e48276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x14785e)) (leaf 0x1822c454831)) (.fork (leaf 0x1c619c31823) (leaf 0xe21a418829))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1c237c50861)) (.fork (leaf 0x19226444809) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21d434839) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x15687c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xe21bc3384f) (leaf 0xb0559232))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x4004047f0f81e038060080)) (.fork (leaf 0x1622a453889) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 40 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(low h 128 [127, 124, 120, 112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x148689288)) (leaf 0x17e2c45788f)) (.fork (leaf 0xc216428821) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x18e23c43883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xfe1e43b837) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1422744d88d) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x152874)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe21b43284d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a25449885) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1ec3785f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14a864)) (leaf 0x16a2cc52895)) (.fork (leaf 0xee19c31827) (leaf 0xc216428849))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x15a27446885) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3344684d)) (.fork (leaf 0x10117b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1822844e891) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2b7)) (leaf 0x1822fc50841)) (.fork (leaf 0xe21bc36831) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1422644a889) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021fc30841) (leaf 0x12789e))) (.fork (.fork (leaf 0x10915d) (leaf 0x73)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 43 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(start h 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x140850)) (leaf 0x1762bc5582b)) (.fork (leaf 0xfe1842f857) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b634c6589b)) (.fork (leaf 0x2022043e871) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1e21c436869) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x114a27)) (.fork (leaf 0x1b226444819) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x161ebc296)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21a433829) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea394718a5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10a17b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2023f46e87d)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x124e42482)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x14be9028a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x380400610bc16028020) (leaf 0xf21641c819))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15226444885) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d2364648c5)) (.fork (leaf 0x104177) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744a81d) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x17def42a6)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1da1c43684d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2644a885) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x12589a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1ce2a453827) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 44 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x14267d284)) (leaf 0x1da2c4568a5)) (.fork (leaf 0xc217c2c851) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3746685d)) (.fork (leaf 0x18a29444885) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1e43a865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023c474871)) (.fork (leaf 0x1b62744d81b) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x16fed829e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xde1ac3184b) (leaf 0x13225444885))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e2384688c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x2023fc7b87f)) (.fork (leaf 0x16a2a452825) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1546a128e)) (leaf 0x1101b1)) (.fork (leaf 0xea19431845) (leaf 0xfa1b41e82d))) (.fork (.fork (leaf 0x2702e02003906c0d014018) (leaf 0x20238468861)) (.fork (leaf 0x13623c45883) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1f43d83b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e27c4d88f) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1578fe)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1de1c43782f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c64899)) (.fork (leaf 0x1021fc3e879) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x42004)) (.fork (leaf 0x1d22c4548a5) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 41 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(inc h 46 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 12, 92] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x13de744e6)) (leaf 0x1161ab)) (.fork (leaf 0x10615f) (leaf 0x9211404805))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x12621c41803) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19a32462845)) (.fork (leaf 0x1e21c428831) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x109145) (leaf 0x1e23bc68871)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x168eca29a)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xf21c434829) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a22444788d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1e2344678cd)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x15069928c)) (leaf 0x1822c454891)) (.fork (leaf 0x1c619431823) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c237c6c861)) (.fork (leaf 0x1922a44c889) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xf21dc34839) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x184f022aa)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1de1c43786b) (leaf 0x119802))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x16e2644b887) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x20238460881)) (.fork (leaf 0x1d22a4538a5) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 40 4 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 65 [67, 73, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 52 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 45 6 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x144858)) (leaf 0x1622bc5588f)) (.fork (leaf 0xc217428821) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3846f8db)) (.fork (leaf 0x14e23c44887) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19231c43847)) (.fork (leaf 0xfe1e43b867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11219b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x176ee62a2)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xda1ac2682d) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16a2644a893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xc216424819) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1161a5) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x15aeae55a)) (leaf 0x1762d459893)) (.fork (leaf 0xde19c31827) (leaf 0xa213424845))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ce38c51863)) (.fork (leaf 0x19a2744888d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3446688d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c22844e899) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2b3)) (leaf 0x1822fc58841)) (.fork (leaf 0xe21bc36869) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1b22644b889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021fc38841) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x10215d) (leaf 0x64048)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(prev h 48 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(filled h 35 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x13ae6e280)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xfe1842f81f) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e430841) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xe21a428831) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc748b1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1656c3298)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf21a432849) (leaf 0x1021e430859))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c718a7)) (.fork (leaf 0x11718d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1c62ac528a3) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x14685c)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x10d1df)) (.fork (leaf 0x15222442809) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d2364688c9)) (.fork (leaf 0x10a177) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x112a23)) (.fork (leaf 0x1ba2744681d) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1da1f43682d) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0x820fc1e839) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023f4788e1)) (.fork (leaf 0x16e29c43827) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 39 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 51 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 28] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x144e82286)) (leaf 0x15a2944682d)) (.fork (leaf 0x1c21842f851) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x3105209411021441004) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1d432855) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x2023c468871)) (.fork (leaf 0x17626c4581b) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe21b43584d) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1161e9)) (.fork (leaf 0x1a62cc49883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1b635469853)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1ca2d452885) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1576a7290)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xde1a433863) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ce39471863)) (.fork (leaf 0x1962ac4788b) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f61f43d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1822844f899) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x158880)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x10616f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1e23bc758af)) (.fork (leaf 0x13225c4a819) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c236464899)) (.fork (leaf 0x1021fc3c871) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x5d03a)) (.fork (leaf 0x1d22c454889) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 42 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x142854)) (leaf 0x1622b45582d)) (.fork (leaf 0xc217c2e859) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x113183) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19a31442845)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbc571238))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1e23b474871)) (.fork (leaf 0x1762744d88b) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x16c6d129c)) (leaf 0x17e2dc53897)) (.fork (leaf 0xde1b435863) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x340580a012223044010) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1a233464851)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16a29451885) (leaf 0x128649490)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x15369f28e)) (leaf 0x1e230458891)) (.fork (leaf 0xda1a432863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846e861)) (.fork (leaf 0x115189) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a42c839) (leaf 0x120890))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4d88f) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x1887092ac)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1de1c437867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae2644b817) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee35c69897)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x110201)) (.fork (leaf 0x1622a453829) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 46 5 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(bitC h 63 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x14968b288)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1c21842c821) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x18e25c47887) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b2324638c5)) (.fork (leaf 0xf21dc33857) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422744d81d) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfa1c43684d) (leaf 0x2023c4608b1))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2744c895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235469895)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xf216424819) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x15e6b5294)) (leaf 0x1ea2d459895)) (.fork (leaf 0xf21c434867) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d2394718a5)) (.fork (leaf 0x13a2344280d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10317b) (leaf 0x122894))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1822844e821) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2bb)) (leaf 0x202304588a1)) (.fork (leaf 0xe21bc34831) (leaf 0x11b886))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1422644a819) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021f43c861) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x7c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 43 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(start h 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb366aa82cd9a860b3669d82cd821e2fa214bc023052f0a6c14bc253052f0abc14bc2c3052f0ab414bc2c1052f009414bc297059b0b14166cd8b059b346c166cda5059b34c4166cdbf059b3514166cda1059b355c166cd87059b359c6bb402380460b361608d788047008c166c2ad1ad1008e161802380463562161c2af05870b0c6a442af855e0b361298d32855f0a6c157c2af1a410a6e165829b85363412165ccfd0597094467f42c5858a36b2009c01305970b04165c2ad0597008c165c2c30597094c165c2af05973704165cdc3059736b4165c02505973694165c2970597362c165cd79059735a4165cd5905973524165cd330597347c162cd11058b308c68942979b5a0a5e6be8297987235fa012cdad004b364c012cc3d1b29004e01280138586004e01180138582004e156801384a6004e14d80139b52004e6d580139b26004e6ca8013852e004e69980139a92004e6ac80139ad2004e6bc80139b16004e6c680139afe004e6bb80139ace004e6ab80139a8a004e698801380260b1668282c59a360b163758d12802733f4009c01319fd0a5e157829785360a5e68f82979a420a5e68982979a0a0a5e07e8cfe804b0a5c012c2c1004b0ab4012c023004b0b0c012c253004b0abc012c29b004b0a1c012cd8f004b3644012cd7d004b35e4012cd69004b3564012cd47004b3524012cd3b004b34cc012cd1f004b3484012cd11004b341c012c025058b33a467742c384a60b0e1618d3484a734a4129c2531a550a5e1608297852e35ea160cd6d0583000c6b74297855a0a5e14b8d6a855b3574156c2551abd0a5e0118297852e356a011c2cb00470b0c011cd4b00473534011cd3b004734d4011cd290047008c6954297852e0ab61658d4e852f0ab414bc2971a710ab616082ad855a349a160c2c505830b0468742c5859a0b161628cfa859b440c166d10119cd0b2e14b82cb858634da14bc2ad052f0a5c69242ad85820ab61568d0c85830b14160c2c119f10b1688082c5a1fe3392161c29705870abc6914297855a0a5e14b8d0a855b0b04156c2ad19ed0b0687f82c1a1fa338a157c297055f0a6c6844297855a0a5e14b8cf4855b43f4156d0fb19c10a6e14b829b850e33ca14bd0fb052f43e466f4287a1f20a1e87b8cdc84fb09f485c4283a16e09f65fd90b48017002c7be427b80163dea13cc00b1ef109c60058f7684db002c7ba426b9ee6002e5f98f7080130024005cc97001509a60048269992a002a003c009000f324c0054005800a001e646800684cf0014133cc8b000d098e00282639912001a12fc00904bf314c0054003800a000e61b800680030004001cc330005096e000825b9862000a12bc00104af30bc001425580020956616800284a70004129cc250005094600082519842000a127cbfd049f2fd4607424d97f609365f98c0c84972fd4125cbfd181509165f9824597f63022121cac500150906561800a847b2b040054233957e002a118cabd001508b655c800a84572adc00542299566002a113ca9b0015089654c800a842b2a5c0054213952a002a108ca930015083e547800a84172a3400542099512002a102ca870015080e541800a83ff29fc00541fd94fa002a0fdca7b001507b600581ed94f200220f4c00b03d329d400441e78016079e538800883c3282400341df940e001a0eeca05000d076e5018006839f280400341c593fe001a0e0c9fd000d06fe4fd8006837727e400341b793ee001a0d9c9df000d06c64ee8006835b276c00341a793b2001a0d2c9d7000d068e4ea800682ef27440034175939e001a0b9c9cd000d05c64e3800682df270c003416d9376001a0b5c9b9000d05a60038169936a00120b3c00702cf26cc0024165800e05964d6800482c726440014161931a000a0afc98b0005057641d800282b720e40014159906e000a0abc7950015052e3c9800a82931e4400541438f1e002a0a0c78d001504fe3af8002827b1abc003412d8d52001a095c6a7000d049e3528006824b1a8400341238d36000a090c6990005047e3358002823319a400141158cce000a083c6410005041631e8002820718ec00141018c72000a07fc637000503f631a800281f712ac00440f98952002206fc4a700110376252800881b7128c00440d389420022068c49f0011033e23d8008819b11dc00440cb88ea0022062c473001103062378008817b119c00440b988ca002205bc463001102d6230800881670024059c45d001502c600480b188b6002a057c009015f115c00540ad801202b622a800a81530024054c4530015029e1e88004814b0f3c00240a3879a0012050c3cb0009027e1e18004813b0e7c002409b873a001204cc39b0009025e1ca8004812b0e3c0024093871a0012048c38b0009022e1c2800481030e0c002407d800a01f61be800680f3001403cc379000d01d61ae800080e70d64000407186ae0002037c351000101b61a7800080d708a40004069844e0002033c225000101960ba800880c305cc004405b82e2002202cc16f0011015e0b6800880a705a4004404f82ce0022026c1430001012e0a08000808f04f40004043816e0012020c0b5000900fe0598004807b02c4002403b815a001201cc073000100de0388000806701bc000403180da0002011c06b0001008603480008037010c000401380820002006c03d0001) (ReplayFast.packedGroup 6 0x1436600850d8ade2fba283c5030a0f305c01a450397ce140e01d8503808200b209cc13917d114064d28bf889ff21b427fc87309fb0a445f743f587ea300216ec18105b913ce42984f390c213ce5f584f18302085a277cbf909df0c0c1a344e98a562ffa06dc21701b7088406dc05701b7036c12644e5825e2fa226fc4c5042d137660184dd96ae137646d84dd978e2ef2192c32517ed136e57984db95d6093a26bc52b1105135657f84d59602093a269cbf109a72f54269c853120d131e48a862c896b06145f544b3856e12ce15884b388ce12be4368bee895711ac29044a982fa12a60c3846a894f2f9c253cc1f005f00bc5f3430d97f20c365fb830d922e0c3224fc49f206112062409086894b127c81944a3893e40d2250c4812111127e815849f84ce40b2240d083090309a484244239002108a23ec50908fb14140dc447b87fe11ee1ea844a88f30ad423cc2b108f30adc23ccbef08f321b4456445388a6412223bc453209511d6229904c88e7416c239c41120b911c6851847189ca42921efc3df072511b6003846c88df13042d2446b89b211ae268824c88d3236c4854467919e2fba232c26308cb14a41c94437980610de2ed8437886e119626c824c88c7148c231cc5b0a3911862d28c0088bf159c2d4432986522fda22ec8d71215116e470890a88b316ac6004457800e115e265846c88ab283422aca150495114e8218453800a411221ccb3b17d90e36404838c81a7034c21cc0fb043d10de2ed843781ba177a21acc01086b285c215cae5171d08ee11d8bea884b2eec60144238ffe093a20ecbed083321b44444405819210163628401825e0ff60428be687f70dc422243f990da22221fbc07f07ef01dc60240919802024604883f58a5216921f8cc0307e32edc1f8c1cf17790fae066824c87bb29145dd43c9892a0f221eccae707b3131c5fc43d181b60f4607c852082a7054c5f443cf8a420f3e641851a824b049412543cd834e092a1e5ca3704950f261b8851a878f092c1e3c871078f1b4445643c596aa2eea1e1c4c1077f08e428c43b78c622f9a1d8c49717d50ea63d683a98f3a093a1d1cb9718010e860c58216873f15a41cfcb6918050e7610f839b83860e6e0e5824c8733043c1ccc27704410e5e5f7839796be0e5e39988ce872b02345fc43918da20e4635b870e871f1784601438d901e0e360e3838d849e0e36134824c87170ebc1c5c3a70489018e02e806380c60e2e5f3838b8d8a1c221c4c5df18050e1e3628882870b2fc41c2c785120d0e0e0a8838382aa0e064838bf086ff05445f8432d865a2fda1bed0f322090006000900486f700048014379800240021afc0011ffd0a5e14b8eb486bb0a5c759435b852e3ac21acc2971d5d0d5e14b8eac86ab0a5c755401380263902167c2cf1c590d4e1678e2a86a30b3c714434f859e389a1a6c2cf1c490b361668e04868b0b347014343859a380219ec2cd1bfd0cee1668dfc8047008c6f842c385863752157c2af1b3d0ce61578d9c85b70b6c6c1433785b63602160c2c11ae50cd61608d70855b0ab46b14333855a358214dc29b1aa50b461688d4086630b4469f425384a634ba197c2531a590b2e1658d0286570b2c6804287850e33c2190c28719dd0c7e87b8cda863b2fd449d431997ea186a188cbf50c310c3e5fd8542861b2fcc18842f397e60c3a178cbe705e300ac178cc1100590ba627c82e98b8a113a172c90b17e100d601a8be685c719245f34097888a025e04b844885c32fd4170cbe705c32fe4170c30712410b7e5ab8b9285bb08dc10b42d589ae0b5626f824c80033fe4000c0011ff50a5e753829784b63aa2011c2c300473764011c023052d0b0e15782c385860b52011c2c30047008c6d342af85b60abe1578d8485870abc161c2c31b110b6e6be82db9afe03265f480c981920b6e3648be685ab368c16acdb905ab36ec16ac0251b390abe15782d5858235d2157c2af05ab0ab46b242af85360abe1578d5485370b4414dc29b1a850b4669d82d19a7a023e0478be880270b3c009c0131c5d0b3e71082cf84be388a009c013059f008c167c2c3059f3874167ce0b059f0b4c167c2cf05a336f4168cda505a3369c168cd9505a3361c168c6e91afd0b3e16682cf80260b3e14d82cf855e0b3e15682cf85860b3e16082cf9c3a0b3e16982cf9c3e0b3e70282cf9bc20b3e6f882cf9bae0b3e16782d19a860b466aa82d185a20b566b282d59aea3622169ce0b05a73824169cc451b590b4614d82d1855e0b4615682d185820b4670482d19bae0b466ec82d19b8a0b466dc82d19b460b4616782d19a860b466aa82d19aca0b466ba82d19b0a0b466be82d182122fa2167cdc5059f3824167cd3b059f042c5f44013859a004e0098e06859b37e4166c2571bf5004e00982cd9bea378214bc2971b79008e161802380463632161c2c3059b0b046bb42c385860b361568d6685870abc161c2c31aad004e14d8012855f0a6c157c2af1a890a6e14d82cd84a634c214dc29b059b0b2c166c287059b346c166cd1d059b3444166cd13059b340c166ccef059b33a4166cc1919d5004e00982cd855e0b3616182cd80460b3616082cd855a0b366ee82cd852e0b366de82cd9bb60b366e282cd9a8a0b366ab82cd9ace0b366bb82cd9b1a0b366d382cd9b0e0b366c482cd9afa0b366ba82cd9aca)) (q (ReplayFast.packedGroup 6 0x14161b8850597ee14161bb8505848614162cb850584861416116850586ee14161b5850586e214165fb850597d2141612085058ae614161f485058b2a14160528505980214165fc8505943e14165078505990e1416119850589ca141661a85058a0a143e287857797ce15de0638577848a15de2ab8577881615de60185778afe15de66185688a1f2fe4287c9150a1f1a044c14505845a141612085058aee14162c385058a0a143e600850f8746143e21c850f896a1692282c5050a1f143c10d45a597da169606485a58ac2169604d85a581ae169612285a59116169606385a590e216962c485a597ce169629885a58c921c322bcc23917d5062e5f4818b86e2062e5fb818b86d6062e5fc818b86ee062e116818b8486062e154818b831615e65f38579922a15e64c18579811e15e634085798aee15e62608579843615e611c8bea854b2e342d2418b8486062e116818b86ee062e1b5818b86e2062e5fb818b97d2062e1f3818b82aa062e154818b8b2a062e0d3818b990e062e2b5818b8896062e2f6818b8bf6062e5f7818b9002062e407818b854a062e2f2818b8b2e062e5f8818b8476062e29a818b8b0e062e5f6818b9216062e064818b831615e22fdcbe90bf708cc2fdc2410bf703ac2fdc54f0bf7155c2fdc40b0bf7300c2fdc57f0bf7330c2b445ed97d217b65fc85ed84c617b629485ed818e17b61c985ed89ca17b618585ed811e260a177c2ef17e117065f785c191ae17022f2c5770bc9069e0d385ed8bda17ee5f785fb90da2fb22f6c43b0bdb2fa42f6c3af0bdb10c42f6c3a70bdb0dc42f6cbf70bdb0ddc2f6c22d0bdb090c2f6c54f0779179e0d8824a834f069c2f3c5e70bd917d686185f58a7a43122f6cbf10bdb2fa42f6c43b0bdb10c42f6c3710bdb2fdc2f6c36b0bdb0ddc2f6c22d0bdb090c2f6c5ed0beb0a742fac8d717dd17ce0bf85f3831211aa2f6cbe90bdb0ebc2f6c3a70bdb16542f6c54f0bdb235c5f745e7834e179e5f485e78876179e1d785e78862179e1d385e786e2179e5fb85e7990e179e1b585e786ee179e11685e78486179e15185e791f6179e2ca85e78a9e179e5f785e7847e179e47582ee854b0a942f3c5770bcf08fc2f2c4c10ab5069e1d781a78876069e21881a7874e069e1b881a797ee069e1bb81a78482069e5f481a7834e179623385e58a9e17922cacbe90b2b2fe42cac1330b2b04d42cac08f0b2b306c2ca45e58486179611683bc8bc32fa42f0c1370bc303242efc88b17d90ef65f483bd853a0ef62cb813283db439c87541a797d2069e1dd81a78876069e1de81a78862069e1b881a797ee069e1b581a797f2069e1b281a786ee069e11681a78486069e2e881a78b2e069e08f81a7827e069e5f481a7845a069e11981a78486069e12081a78266069e09b81a78546069e06481a797e2069e5f681a78f02069e44581a79216069e44381a79032069e0ac81a78aee069e11d81a78552069e25a81a79802069e2b981a7843a069e59c81a7941e069e28581a783da069e38681a7824e069e12581a7834e177e36c85d38362174e4c98c0683db08ec0f6c1ed0ba7079c2e9c6490ba71ecc2e9c8650ba71ed42e9cb6d10cd174607685d181ee0e2a2e1c53d0659170643684668b7f42ec2dfc4e9217916f64368198852709945ff419185262fba0c6c191031b06346024401910e100644484018192100665784008a03064c280c1a104990dbe1b785008b3b17fc2ce45b79b2616de36e8d9481831474060c0c10a31156e2ad821e8b2f02342cb449989322ffa2d7cc1b026516b65fc85ad930216b6663897e8b570f5c2d5c3e1048916a63168be6865b300c196cb490b410c9e193832d982e0cb22d3c25305a1168e1bc85a39f4a168e7f685a39f7e3f5a2d0cbbd1805167e305859d876a11122cccc050b3301440dc43239efe0c8e48f8f8086373e5c18dcf9906370c6c191c3231809165e5fc8597811e165e04285959306165648a8be68b1f0e9422343ad88920eb622283ad875a155a2bdc57b0add162e600858b87ce162e26085a88b131b442c4c6db049515ae116856b848215ae535856b94c215ae2b585728b0f08642c3cc65044116160478585811a15ba2c1c3a50b070eb42a7457f977e300a2b5c7830ad515ee5fc857b995a261a2bcc8b5111515de4078577839a2fba2b5cbf10ad70a942b5c23f0ad515d66018575977215d66618bbe8ae72e4c600456b97e215ae301856b94d215ae530856b98a215ae52d856b94d615ae116856b846615ae121856b848215ae177856b8ad615ce5f78573900215ce4078573898215ce10d8573811e15ce2b78573811a2fa22b7c98117f115ae158856b856615a65dc8c028ac703b409a455f972a30021a5cbf906970d241a5cc1f0695156e60e821a8aaf0ffc2abc4070489154e042855382fe085a23dc5eb08f515463c2855187ce04d22a7c0eb0a9f03cc122454d9336153654f8b348333235c457418f8332063e0c7824c8a8f16a4600454397e2150e3c289088a8325842a0c96b180d06de5fc81b7836e15060e2898680c71c24031c0630a83196c5fb453587ce139215bc2b70a6b238c5f84533811a04ba298c9e70a6327b4125452b91b6242228bcbe90a2f021c0984347868e2fe2289c05b049914465f48511810a14461f3812e8a1b1434288c575180514365ac850d96d2) (ReplayFast.packedGroup 6 0x23c343412382462ffa128c4a7006901161288044852b0a545f7428f851e2fba0bcc25f02f10a2e1458bee8bb7176c60146b391a62fba358c90917e11abe4868bf08d5b232c5f746ab919a2fba354cbb718051a9e5da8c02805b00b45f341b983722faa352c8d117dd1a8e4448bec8d43221c5f6469f971e3002187c25b061d1a764c28bf88d370014505469992fe2fe234bc26713c1095e4ab8bf6828b095c0a245dd8bba300a146c28d17dd17662ec8c028bc7178c601469593062fe2349c98717f109565c88c008157095405545618ac22ffa319c63317cd04ce0998be88d23220c5f64135826a2fa209bc13717d10d261a48bf88727098c1c9413182622fa2015c02b17cd1a3e12a869e8d17256c5fb468992aa2fda1c6c95917ed08ce4a98bf6842708cc10941d383a60e320abcbef02af052c0abc15711a102d610d80b5842e02d60e580b5838602d605a824c8d0b180c308c36b0a3116964be8bf8873f14341cfc39f17dd0d2e13189ca8143027c050c0a1069514f657c853d95f6301a109c2130c21096e29e85a48327064c5f5422f84b608ba1f1c3e30d070dac2224287850e345a302c6051d7519fe3028ebc8cfb181475f467b9e223c5233ccf111e2d19de7888f128ceb3ce479e46739e723cfa337cf391e750ace1598f4c8cdb0acc7a7466b85663d2a300c601204917ee2fd90548beb17d483f45ed8bda423a2f2c5e5212d16fe2df90be8aef15dc86345c38b86435a334c6051d81199e3028ec28ccb3c4478c46639e223c6a330cf111e39196679c8f408caf3ce47a146559e723d12328c2b31ea1193e1598f528c9b180481346478c0240a2322c5fb20ad19062fd90588c7f17d4840463d8bda424231dc5e5213118e63028ec48c6f0acc7aa46358b864362011c0231c7d18c62df90c08c5f15dc864401380263962316c8530c5b215428c46238b42188e2088bc08a7b14f45ff461f8392187e03d85868c3b2b6c30ecad70c3b0e5410b461b811a186e26682168523153c14843db97d20f6e1ed861b81e604d20b9cc0302e705cc30dc177177518663d786198f3e093a30bc037180918460a5824e8c132b5c5fc43fb82a20fea1bfcbed06ff21c41bfc6b711150c8660183218ace2fba169c9e508a904fe5f6813f90e204fa168c86d11150b3e3178be6859b09845ff42cb97a20dfa162c44d058b321c22540f781ee0912129c2c51b69004e0098023859e008e0118253855e094e16d82538582094e15682538536094e168825384a60b2e14382cb9a2e0b2e68982cb97d60b2e16582cd97ce0b3602f8d108597008c165c2af05970b6c165c2c105970ab4165c29b05970b44165c25305970a1c165cd170597344c165c64b1a21008e16580238586008e01182cd9c320b361698db48597008c165ce1b05970d14165cde11bd90b1616282cb804a0b2e19c8db6858b0b14165c2870597345c165c25305970b44165c29b05970ab4165c2c105970b6c165c0251b310a1e1658287850e0b3618f82cd99b20b3666b82cd86420b3667482cd982a33aa011c2cd0047008c6f046059d6e181611d8eb885671814159cbef05671824159cbf105673d24159c2b31e8d18163028611980618467a4861191da3d1a304cf490c13238c7a346059e92181615b8f468c03407c300c263204117ee5f485fba0a217ee1f4904e8beb41ec2fac00720f917b684685ed8932422a2f2d0930bcb002484a45c38b8617965f785e58bca17b660085eda1aa17b61cf90d28bcb434c2f2d0d50bcb170c2e9cb6117dd170e86a85c38a1a434a2dfd0bb0b7f16fc2e1cc010b8710e485e4577a18615de86285778aee16965a48c028aef17d45ff456b87ce15ae1f485728a1f0934287c46b0a1f120c28d45058d6a092a237c46b071d0a9627482a4825f2fa4097c133025f04bc237cc35077b11141dec449077b025c1dec08b077b0294122429f82222ffa116c19d045b065460241a79efe069e48b8f8083173e5c0c5cf99031724dc0c5c92b180d055614f846e827f1adc4434111990e04462b58111845a04461208111834e04465f4811182aa04460c581118ae604461f4811188960446282811185460446088813f853a04fe2bb8bee824731b42b04111848204460c58111845a04465f48111834e04460aa8111990e04462b581118ae604461f4811188960446282811182460446088813f854604fe5f8813f980204fe1d1813f887204fe1b5813f97f204fe50f813f941e04fe1b8813f97ee04fe1bb813f848604fe479813f827e0ef61de8bee827f2fb409fc233027f090409fcc87027f169409fc561027f170c09fcc6d027f21b409fc5891159048e5f48123834e048e0aa81238316048e64381238ad6048e1208123845a048e2b9812387d2048e22581238a0a048e151812397e2048e60081238746048e21c812386d6048e5fc8123943e048e507812386ca048e1bb81238466048e12181238a1e048e09b81239892048e5f781239016048e402812397da048e2bb8123824604fe479813f827e169624b8bea827f04fc2b0457f97de15fe395857f90ee119a09fcbef027f0cb409fc5c3027f31b409fc411027f21b409fc5c1027f22bc09fc8ad027f04fc2bfc72b0aff04142bfc5d3049515de22e8bf08a1f2fa4287c22d0a1f0dc4287cbf70a1f0ddc287c2430b2d14165f48505845a))) (q (q (ReplayFast.packedGroup 6 0x6ae19e81ab84b6063e274856080430614010c0d30043063c010c501004322c4010c8a900430524010c86d0043096c010cbef004306ac010458d97d6163662e81b8882701745f34067830a019e0698067831e019e280806797fe019e06480679162019e45480678292019e436806784b6019e5f780678ada019e14980678e1a019e0108067874e019e1da80678c62019e1718bf68043159c010cc0300430614010cbff004317fc010c3e700430e7c010c5610043112c010c44500431634010c06f0043087c010c21700430e74010c02100cf019c209c0850827020c209c19d08273014209cbe70827104c364c7af0d93136c2ba46c38c9208ca331c0c90cc70354331c05f0e19198604785a480bf017c330c64b17cd18e652285688c6302fc318c0c7048918be2ab86058716112a1e0c3c117fd17961e885e58962087a135c26b1fa916fe7c28f9c86773e147d142ad86760ab22d3cee50c710cde7728336865f0cbc766432b86563b322bbce611cf50b6e7308e80858338dc72442b39c6e393a136c2c105b509ae331826b8cc209ae135826d84da0ace15984018c62100631784018c0a0cbe197834f8bca0d3e14d85be867b10045f4429b8b4e0a6e2bb829b869e0a6e157833c850f0a1c14d46bf850e1afa129c28704a51a3614386c28cc70a1c3314661850e1982135c28704d509b6143826c85670a1c1594631850e18c2317c2870c5d18161438604865f0a1c19745e5850e17922dfc2870b7d169e14385a68aef0a1c2bb434f850e0d3a19ec28706790abe14382ae89430a1c25044a3850e128a32fc8f115611886528893c8b03294432f457d94a21a322a5ca510c4115265a7892288372db43da431788360c5a2a2c54b0a910c562c08314859315f42a242c38afa0b22129c25305851b0e1298dce86730ce416146c18672373a250c2530941128e19c84a28d7f0ce435f429b8536372a250c4a11ba1128e2518dd08d7f0a6c6e842af85360aba31ac63521c519ae31a90e084fb42ac13e4477a15219aa229c47721410d76229835c8d7b114c83340019fc20002334cfe10cd119fe7ef86688cfb3ebc7e3467b9f5a3f1a32ccfaf1f91002e0058f928c8f19647c943598c8e0d6232ac6470ca9191632286548cf33b7c77a46779dba3bd2300cedd1ded0a5e7468296868b3a343004013802639c2161c2c3068912862508db085370a6c6d844a38536128a33ad0e521d50c7e674831e8ce733ac18f448199d21202337cceb090111d623a909e86bb0d74834466d86ba418a1adc35b20bd0a6e14d8d9884a70a6c12944a18536128231ad0cf0c69170e86685c284fb42cc13e466ba16209f2141d0af050511de839847688a7405422940019fee0002334cff500010dee7f9837a8ccf3fc41bd43799fde0de2332cfed06f10d7e7f4835e8cc7198c7dc46618cc23e7a331c6611f3509ae1358f868cc309ac7c1400b9ede002a32ccf6d001509ee7b5827a8caf3da413d42799eca09e2138cf6104e109b632b826c855b3d74136426b855a09aa32bc2ad1ebd0d6679b83588cab3cd41ac43579e660d5a328cf3106ad0d5679783548c9f3cb41aa434d9e560d32326cf2906990ace32682b286773c9415942ad855a0cea326c2ad1e4d191e78786608c8b3c3433046419e16198a31fcf090cc518f678386648c773c1433246399e0619e231bcf010cf118c6318867a866f3bf433d42ad855a0cda318ceff055b0ab4771462f9dce0ab61568eca8c0b0ab476742979d460a5a300cea5052d0cd675083348bf73a7c19a43339d3a0cca2face9b06650cc674c83308bdb3a5c198432f8bda0cba195ce93065d0ab6156832a8bdb3a54156c2ad1cf1179673e82ad855a397a2dfce63055b0ab472345a79c960ab61568e348aef0ab471c43539c2a0d4a1a8ce1306a10d3e2bb834e85b7383c1a742ad855a0b6a2bbc2ad1c210d166f68344868737ac1a144a59bd20d0a19ec4a506790b066f2833c855b0ab416044a59bce0ab61568dc8855f0ab46e64253855e094a19cc33904a50ab61568dae894736cc156c2ad1b2d12861568d9a850f0a1c2d3437da1de0df224fd0f106f90c7e66b831e8903336418f427d84fa18ba141c2830aed09f613e863085070a0c2df447788ee18ea23ac4750bc911de23b863c88eb11d42f6447788ee128223ac475090111de83c863e88eb41dc2fa445388a619021aec35d0c890d6e1ad85fa88a7127c23a435d86ba11da1adc35b08a5127e24f904086bb0d7481f435b86b640f224fc60109450d761ae84a486b70d6c24f4601a03a191a1aed01b0c990d6e80c860084d73d6c13543598caa18da1abc6570c9d0d5632c8650869b19cc33642b38cea0aca19dc66b06773c8c33743379df619da14bc2970c710cd61ae866686670d6c334433186b219f2197c3570cfd0cae302832b9d220d5216dce0d06990b066f1833a85370a6c16d42ad855a0cda14dc29b05810ab6195833485370a6c156432b86660cae6a8832b86620cae68a832e863f0cac18fc31f19d9174e28685d287730ee435dc9f117ed1ae62748c00880310045f643bd80760ef2288c7850a2114d63c285348aa315445f4439998920e62174cc9b05d105560aa8c008c3b2b6430e452b8a562fc22a1c1510a8511f623e8bea88bb11745f843df84c60f7a1fcc3f917d91a1e24c8aac894f) (ReplayFast.packedGroup 6 0x5be190816f84c205be0b7818f85ca063e5e8818f9636063e048818f8466063e317818f8c92063e05f8be682df2fdc0b7c23b02df2c740b7c21702df08cc0b7c08505c5035e2b380d797de035e06480d7876a035e24e80d790da063a06ac78301ab2ffc06ac5ff01ab0df406ac10301ab133c06ad09b01ab20c406ace8f01ab080c06acf8101ab397406acbeb01ab061406ace3101ab008c06ac01301ab2fa406ac3e701ab1e1406ace0901ab41ac06acde101ab0e7c06ad0ad01ab08e406ac49701ab0c4406ac6f701ab1b3406ac21701ab186c06ac0d301ab146406ac52101ab2fdc06acfb101ab3be406ac08501ab043c06acfe301ab1b3c06ac37701ab16dc06ac32101ab2f9c06acdc501ab390c06ac58d01ab402406ac33901ab1e7c06ac64901ab1b0406ace5501ab035406bc26101af0d4c06bcd1301af129406bce6d01af36b406bcee101af3d5c06bce3d01af0d4406bc29701af0a1c06bce5101af38ec06bc26d01af39a406bce4d01af0b0406bce8901af399406bc2db01af17ec06bce8501af0ccc06bc5ed01af19e406bcedb01af3b5c06bcef101af3bb406bc63f01af18ec06bc35901af0d5c06bc64701af195c06bcf8f01af19f406bd0cb01af035c0b7c6f302df0ee40b7c1ab02df40dc0b7c2c502df21b40b7c87102df16ec0b7cbef02df3c840b7c53102df300c0b7c67502df0e740b7c64f02df29140b7c4d502df09a40b7c0cb02df09e40b7d05d02df15d40b7d0a502df18640b7cf9702df3e2c0b7cbc702df08ac0b7cfa902df3e940b7d0dd02df3f340b7cfc302df3efc0b7c66b02df19fc0b7cfdb02df3f5c0b7c16f08ed035e2ff80d78622035e5fc80d797d6035e24b80d78a32035e1bb80d797ee035e32480d7830a035e10b80d7811e035e29080d78406035e06480d7873e035e06b8229846608a634582298dae08a636d8229841608a634382298c3208a65578229845608a6566822984520c76310831d8d3a0c76230831d854a0c762ae831d8d420c76162831d90da0c7644d831d8b760c765f7831d98060c76353831d873a0c76524831d81960c721f1c08507c702341f1cbf907c72f9c1f1cacb0c3108665f48219811a086630d82198dd60862081c78502071e0c081cbe902070f9c081c10307c72ffc1f1c3b907c717fc1f1c44507c71bcc1f1cbeb07c706141f1c4c107c708e41f1c49707c70c441f1c6f707c70f8c373c3770dcf1b34373c3210dcf2fdc373c1ab0dcf279c373c86d0dcf21c4373cbef0dcf05ac373c2850dcf023c09946d98e661aaa35ec4db0d7b052419e42019f8608067df82019fb608067eb816f8cce05be332816fa02205be807816f8d7a05be336816fa0de114a081cbeb02072ffc081c4970205057e3778be882071e0c081c78502072fa4081c10302bf0c840afcbff02bf03240afcbeb02bf06140afc3e702bf0e7c0afc15f02df08040b7c6c902df2f2c0b7cc0302df15940b7c56702df2fbc0b7c5c102df21b40b7c6a502df063c0b7c82102df0e9c0b7c3b502df0e2c0b7c5d102df186c0b7c63102df2fdc0b7c00302df04cc0b7cbf902df2f9c0b7c99b02df1a840b7c08f02df19240b7c59502df1a2c0b7c5a502df035c0b7c1df02df06c40b7c16f04951b265ff86c997d61b2613082e484032ffc100c5ff04030324100cbe904030f9c100c39f040308dc100c2e504032f2c100cbd10403300c100c56704032fbc100c5c1040321b4100c18f04031744100c13304031a84100c2010d9313a4230418f97fe063e2ff818f8896063e2da818f831e1a820afcbff02bf17fc0afcbeb02bf06140afc3e702bf0e7c0afc3c302bf13040afc23902bf0c440afc37702bf0dac0afc6cd02bf14840afcbf702bf1b9c0afc0fb02bf1b240afc6f102bf1b5c0afc6db02bf08cc0afc68b02bf07fc0afc20b02bf057c36cc6870db32abc36cc6210db30c7436cc0cb0db3093436cc1c70db3070c36c432191ae0c8647083208def09745f546718ce2301a37ac4db18051bbe1b786ef93361bbe1ca812e8ddb236c5f746eb83c61bae14281328dcf1a54373c5970dc320bc10b46d997de1b5643686a48d9f015c367c24d0d9f120c367c0cd0a411b3610f86cd84461b363d583fc8d932fac364c6630d93035c364c1b90d931924364c0cd0d932f9c364c24d0d93306c364c0570445040e064810397d6040e0c281038f06040e5f4810387ce040e3c281039052040e11d81038c36040e26081038c06040e10b8103811e040e042810382061b261dc86c98e021b265ff86c9888a1b261db86c986221b261bb86c997ee1b262d286c993ce1b2615286c982d61b2609e833c82072fa4081c829020708ec081cbeb02070614081c4c10207085c081c08502072f9c081c7af02071e7c081c08f0207087c081c7830207180c081c0d30207186c081c3e702071e14081cbff02070c44081cbf702071924081c1030b3f2cac2cfcb3304650c461b8859e82072fac081cbff0207125c081cbe702070324081c51902071484081c37102070ddc081cbf702071a54081c64902070edc081c68b020708cc081c10306230464188c20b0623057c188c68706232abc188c54b06231884188c0d7062304ac188c6db06230c44364c31d0d930194364c0cb0499035e06480d781ae1c320b5c5a502d71a540b5c16b0d9306ec12541ab915a)) (q (ReplayFast.packedGroup 6 0x2fa4056c0ed0b8101ae3c1806b8f0a01ae5f4806b87ce01ae5ff806b862201ae5fb806b8bfe01ae010806b8a4e01ae25c806b88c201ae5f5806b830a01ae248806b88da01ae056806b815201ae003806b820601ae11c806b8d9a01ae1e1806b8a4201ae342806b842e01ae1b2806b86ee01ae03581ab811e06ae04281ab97ce06ae3cf81ab8c9206ae0d581f583ea08065c38201970a16920facbef03eb17fc0fac39f03eb07d4100cc0304031354100c8db040313ac100c32d040313b4100c56104030c54100c3af05e507d62ff81f58b7607d622581f5877207d611981f58d1607d610581f5822a0446088824e835701ac0d5c0ad035702a40d5c0070357159c0d5c2850357300c0d5c551035713540d5c095035713ac0d5c2f303570c5c27a419d8896067663d844882e70bf4236417197d205c61f381718f0a05c62d7855080cf17fc033c3e700cf0e7c033c32100cf1704033c2e500cf1744033c0ed00cf2f2c033cbd100cf300c033c3f500cd0086010817182e605c20cac213115d05ce3d581738a222f9a026c04d02e70384302417197d605c65f4817187ce05c63c28171804205c609a8171830a05c62888171898205c611c817197ce05c610f81718f5e05c61428171822a05c60e98bee82df06340b7c22d049901fe03f816f831a05be126816f833a05be0ca83f682db017c0dc411597de04561cf811586421b5206eca450495035606e8520812300c4048c00f1809019e650811480432fac010c18500431e0c010cbe900430f9c010c78500430e7c010c0d500430824010cbff004317fc010c1f500430244010cc0300432f2c010c201004320a4010c8f3004308ec010c61b0043034c010cbf9004305c4010cbf700430ed4010c49d0043019c010c44b00431bdc010c6f3004305b4010c173004300840b7c1ab02df05bc101c8710407136c101c639049505c65f48171922a05c6488817197ce05c660d8171826605c61108171814e05c614281718c6205c65f781718afe05c6133817183a605c636c824a80cf2fac033c20100cf20a4033c23b00cf23cc033c78300cf1e14033c0d500cf2ffc033c1f500cf0244033cc0300cf2f2c033c5ff00cf0824033cbe900cf0f9c033c39f00cf0ed4033c49d00cf112c033c06702e31b440b8c6db02e3080c0b8c4e902e305c4114c5610453092c114c25b07b9080e35e8203867a080e44d862280cf2fac033c18500cf198c033c0670b1908063c182018f0a080606a820197fe08060fa82018122080660182019796080619086c881231594048c78301231e14048c0d501232ffc048c5ff01232fac048c18501232fa4048c3e701230244100c829040308ec100c61b04032fe4100c20104072fdc101c20304532454114c62f0453031c5f342018f0608065f4820187ce08063c2831081231594048c78301231e14048c0d501232ffc048c1f5012317fc048cbeb01230614048cbe901230f9c048c20101232fdc048c203012318bc048c0c701232f9c048c7ab01232454048cbf90123186c048c4cd012308dc048c32101230244114cbd105c9080e5f48203817e080e01d820397ce080e0998203922a0e52100c78304031e14100cbff04032fa4100c3e7062107d62ff81f597d607d60c281f597d207d61f381f5898207d611c81f5892e07d608181f58d9a07d628c81f58a4207d63d581f581f607d636781f583ea08061ba820186ca0806035820197ce08062c682018266080605f8201818e08060248201814e080601b8201871608061228201980a080620482c4831f2fbc0c7c1d30d4905be5f5816f830a05be12f816f8f3e05be126816f97ce05be244816f80ba06e206ccfcd01b325a47e540c39f56030e7d380c38cfe080205dc0d90177030c05dc0bb022b155c22541038c06040e11c8103842e040e30d8103810a040e5fc810397ce040e48a810397ee035e1b880d78936146206acbeb01ab061406ac78301ab2fa406ac3e701ab1e0406ac78501ab1dbc06ac39f01ab040c06ac83101ab133c06acbff01ab17fc06ac0d501af05bc06bc3b901af1c0406bc44b01af111406bc36f01af035c08acc03022b2f2c08ac115031f23cc0c7c23b031f2c240c7c217031f16840c7cb4507c504566018115979604565f581158642045613082e481af028c06bc5ff01af133c06bc0c901af061406bcbe901af0f9c06bc39f01af159c06bc0d7022b0c8408ac407022b2fbc08ac261022b18c408ac115031f0b940c7cbd1031f11840c7c4e9031f21b419e411597ee04565f781159062045610181158476045658e8115909204563668115842e04561c6811583a60456047811587c604564998115925204563558115876e045608a8c0682df03540b7cbff02df040c0b7c4cf02df20c40b7cbeb02df06140b7cbe902df0e7c0b7c16f031f300c0c7cbcb031f063c114c8f3045308ec114cb090453085c114c5a104532d141f1418f81aa063e5f5818f8206063e5ff818f82de063e601818f9796063e3c1818f8bfe063e267818f9062063e0c2818f97d2063e1f3818f8f0a063e0c7822997ee08a60af8229864208a61728229846e08a610b8229810a08a61f1822997ce08a654f86c2831f2fa40c7c3e7062105be3c1816f8bfe05be267816f906205be0c2816f97d205be1f3816f8f0a05be2b2816f81ae05be5fb816f82be) (ReplayFast.packedGroup 6 0x3f34116cfcb045b0b24116c963180d04065f381018c8604063888101820208b20cdce450337066c721431d881a0c761b1844e862f31540dc4185830a0c5e0c083178d220c5e3628be6862b14bc179c2f908d90b8e36282e38c921c2216eca3b07950b3e062824c84570dc411540f59b8e03d607a8dc485933f34164c96f1f9500860108bec828705240a1c1430d490a960a482a5828222ba093c127079908b65f3822d859e08b6656863284570ddc115c36b045705c45fc4203811e1b820b8cbf702e319240b8c915046504463638504804313040104103874e040a053c0a908490086101802191e6008647f80218f0600865ff80218bfe008601080a797d2029e1f380a78f0a029e1cf80a7880a029e26b80a78222029e5f380a782e2029e28880a7818e029e05f80a7814e08ae033822b8c5e08ae1c5822b884a08ae12d822b8ac208ae62e8bea8223080c088cbff02230084088c78502231e0c088cbe902230f9c088c405022308ec088c31102232fdc088c5ff02231924088c15f022304cc088c12f02230ddc088c36b02232fe4088c915022308ac088c82b022320b4088c5a502230a94088422b843608ae142822b8bbe08ae4368bee845311fc114c48b0499080e101822997d208a61f3822997fe08a62ff8229804208a63c28229880a08a626b822988c208a65e8822997d608a6166822986420b9210cd05b043302a482e4213a14a084e26a90a284071e0c101c78504072fa4101c3e704072ffc101c31104072fdc101c02104071014101c20304270214109cbe7042719240af42038f06080e5f4820387ce080e5ff82038bfe080e01082038f0a080e202820389ae080e23082038762080e1cf82038a6a080e09982038076080e05382038716080e10082038ac2080e6018203978e080e19082038d22080e2ef82038af2080e1968203966e080e437820389aa14820afc08f02bf02340afc08502bd07d65fc80dd81ba2f9a0afc5a902bf24545fc411197d20446202869081bb192426340a9948e0372051c49301471224126406b80be01ae324832880cf0914033c38b00cf102c22540218f0600865f4802187ce00863c28021873e00865f58021830a0086010806797fe019e2ff80678a4e019e248806780d6019e03380a38f56028e42980a397ce028e0b880a3814e028e05480a38172028e05d80a397de028e10180a39806028e5e580a2817717fc05dc3e7017703ac05dc1ab01770e2c05dc0c708c902a605380a9892202a623680a988c202a618480a997a202a60d580a997de02a610180a99806028e46d80a384c20b92033c06b00cf0084033cbeb00cf2ffc033c49100cf149c033c78300cf17fc033c18500cf2fa4033c3e700cf1e14033c4c900cf11b4033c0a300cf05c4033c08500cf0c24033c0a700cf0b74033c4f300cf06ac03340a397d6028e0c280a38042028e5ff80a380d6028e05d80a397f2028e24880a38a4e028e26480a388da028e05480a3800e028e5f380a38f3e028a05dc78301772fa405dc3e7017717fc05dc5270177132405dc46101772f4405dc491017711b405dc7850177186c05dc3010177023405dc2190177218405dc237017714d405dc13301772fbc05dc2e5017700ec05dc0a70177236c05dc62f1805028e5f380a38f06028e5f480a387ce028e2ff80a388c2028e5e880a38f0a028e20280a395ae028e48f80a383ea028e5f780a3814602ee1b780bb868202ee0af80bb97ee02ee32480bb81760446601811189b6044626e8111822a04465a2811081771e0c05dc5ff01772fa405dc3e701771e1405dc39f0177159405dc0bb04070804101c5d10b81080622582018b6a158205dcbf701771e0c05dc5ff01772fa405dc3e701771e1405dc551017704cc05dc095017702ec100c08f040318bc100c5a50403000c100ca1f0403283c100c5310403092c100c2030d15057e1da815f833a057e2b0815f84b6057e2da815f8dea1372051cad7014717fc051cbe901470f9c051c59d01471114051c4490147025c051c12f01472fdc051c3b901470ebc051c3bb0147028c0afc24502bf023c0afc08d02bf057c100c64904031a2c100c70d0403000c100c5a5040306c4100ca1f0403283c12541f597ce07d648f81f58f0607d65f481f587ce07d62ff81f588c207d656b81f58f0a07d62b381f58ada07d610c81f583ea08061b7820186e208061008213850a084e11c821e84032f9c100cbf704031924100c91f04031e0c100c5ff04032fa4100c3e704031e14100c551040304cc100c0950403023c100c2f304031694100c3130403287c100ca0f04030b24100c20104270ee4109c3bb04270e2c109c68b0427000c109c24b040706c43864201889608062b082018246080604d830e83eb2b5c0fac5ff03eb2fa40fac3e703eb16740fac44503eb025c0fac12f03eb2fdc0fac3b903eb0ebc0fac3bb03eb0e2c0fac54f03eb023c0fac15f03eb19240fac70d03eb000c0fac59503eb16940fac68b03eb06ec0faca1f0bcd02b6182846c80d70084035cbeb00d72ffc035c49100d7149c035c78300d717fc035c18500d72fa4035c3e700d71e14035c39f00d712e4035c46d00d701ac056c7ab015b2f9c056c171015b0c24056c0a7015b06ac056c0ad03eb0e2c0fac103048906ae07581ab8a9e06ae1c581038896040e04d8560815b)))) (q (q (q (ReplayFast.packedGroup 6 0x12d4101476190e606423afcb5708cd16fe7dd85bf9f7a16fe2df8fb2840f12642b041f983f2081e10382338be614820d9c8d7036505d61c6817582ea08ca0d9c86d036518e630586388c23182c30841a785ee069e0d38bf88ebb0b8c5fb40b781b602de05b82168eb72fc43adc7830eb32fc43acc8d70d6107f60fe875992821d66127875996961a5a15bcc03056f0adc1c4475797e21d5e47086b08eab022410e475398021d4e22a869e8ea308ec3a8c2470701176660185d98712176664d85d88a3f147c28c41258366049609288b08e9f08ec3a7c62d0a3f326c28f47298e522fa23a6c25d17d51cee36785968b7f3ec42dfc59d0b7d1c9e7ec872786f61c9e39b85a88e0b093c382c71f0e0b052445845e7898e1caa207cbe9081f3014207c3f70e750ffe38283ff8b560ffe39383ff88920ffe1ff838a828b103c0a2412b8256179a3a5c58911551d262b58749883e1d262e983888e8b1d1409b474784ae1d1e66386888e8b2f9c3a2c2f10e8b00ac3a2c02d0e8b01543a2c031180916a638d85a98b521d0e807835c8e8330043a0cae50e7f283c2b946ab8c161aaa39ec13701ef03b407b473b81d204da39cc37b0e730d7439cd00f0e6f199439bc3790e6f15d47e94735844e1c7a398c23b0e63146c398c49b17d51cb61b884468e57235c395c58911611a0e6008683941e1a0a394c1370e5331242724727889a1c9e64884448e4b318441a440b8d52100e205840388061c96054872580060912391cbef0e472d5c35243878f560e1a1dfc4c5077d1c861308bfe8abb14142ae403f807e09120fdc20b03f707ec127471f840a1c7e0a0824e836722bc0d9c1b31161033e067871f819a0e3a373c37708891656836854588ea429a1a8c3510dcd114e73b8453900639d21aed01106bb0d74229c66d08a5105e7cc8417926a3e5a1e9c545082d02865fc80a181420f4a17bc59505ef0bdc5f34453a0de114a38ece450e3b131c72141d99cee076673a81d9900607660ec8bee8e3742b438dc47108ed1c667cc871992623e5a38bc86d11611c56386871590fe22b2389c0030b551c1e064870787fa1c1e1a086ef8dde04e2382c3a70e0b101c223470397de1c0e43683968df30f9427246ef87c2153a1e9c3d308911bae4708c02891712ec245c48b0a311afe28d86bf8a321afe25d846a8d0b137c342c21b0d0b013c060467987b2146207cc05701f115e625f86848ac7158c5f4455d935215764d384448803125c5f5434f87fe112a061c579018719e4061433d8aba0cf619e840085370cf414dc55d069d0a5e2ae8297867a0a6a009c013052d0d160098344850f0cf41434353867a1afa157c33d055d009619e802485671574159425384a60d4a346c33d0d1909ae2ae826b867a09aa1aec67906b90b062ae82c088a715e422944758af211d2336c6790cd90d6e33c835a865f0cf4197c55d065d1b9e2ae8e3a8dc3157471e40238046395a304c3e50c1318241f444eb934e13aa1f4c3e90dc30f9c34f44eb935213ae4cd84eb89d61112060c0c10a311b662c488ac8dab0adc36ac8e118051b3e4cd86cf933e1462355c36b0d551b3604386cd87de139228ec57b07d7259c1f5c95f180d03e607c83ea82e714740b9c17308d5120e26c848389061482364c04903711b0e0c086c397da1b0e1718be6891b3f34246c96d1f9500ce016803385e200ce0198c0482e712340b946c197ee1b0601a86c1805a1b0602f86c1922e08ca35ec17b0d7b060c126434b92220d2a355c4970a311a0e5af85728027008c009c0131cb9094e19e825384a637822bacfe30aeb15d47f24679a06e19e61dc90388af342742bcc3d92135008e011855d9c62157625a8e32867b0cf45f542f785ee15762ae8bf689871224261c57917dd0f6626183d987b23002251cf7f09470bfc7c0429185222fba250c54f051d11be2378c02804b128c012c0250941198e5f3866385ea00aa1b3c3670cc70f94222464387ca1a0a31cc4950c670dc428c451d8a3a18ce63e85208c431624386461597de185621186a489bb0adc26e453387de14ca25bc4b70c2b072c10d4605923e1692297c86f0ad90306060852f8a3a14be245852e8bef432c33545af85fe0c92167c519059f146c167c4bd059f12c4167436986d216be26285188b5340242d4c377200d16767cc859d98f23e5a2cacf7f0b2b0c1c7c0457f9da23ba22bcce770af3074c73a45759f9a15d663f8fca8adb300c2b6c24f0adb136c2b6cb450b411206240856d8c2a0c7a2aecf7f0abb24647c042df85be30022a8c40517dd14be07c824c89eb3ba427a407b80f614be07781388a232d74288cb53092114164cd84ea89eb18dc32644ed944e13b65f484eb87ca2fe2274c267049513764778c02898f1f4426344cf96a6093a0edce4503b71404721412783b6049a263c7cd049d124e48a85a48923300c248c2b117dd11962328bf085ef3dfc17bc2f71f01122673b8489839a39d2232c23f08cb17dc177440996ba102656683a2880b2fa4202c54f02690ff62028be887c7203c1f1c809049d0c9e1938bf687bb08e41eec49b0a490f3660183cd856e176a1e5c2b718050e565fb839586d20c92175c2eb07010dbe301836f89360dbe1b883c286831b141a0c3fd17d10cf6688833d80be344a19ccec7067321cc76442d5a14a0b5616a90a2845b) (ReplayFast.packedGroup 6 0x163e2f6858f9da2163e774858f8c6e163e1aa858f84f2163e7c5858f97de163e790858f81ea163e326858f850e163e138858f84da163e7c4858f8582163e7d3858f8aee163e7df858f8656163e7ee858f866e163e000858f855a163e19d858f9f760eb67ec873886f32fbc1bcc0eb09f90d161a283798b560eb21a2c4070b1d0ce6129833980260ce6011833985ee0ce60d383398f0a0ce674383398bf60ce676c83399de20ce630083398caa0ce632383399cba0ce672983399cd20ce674183398bea0ce676a83399dda0ce632083398ca20ce632b83399f1e0ce633e833985660ce673283399cfe0ce62f683399da20ce677483398c7a0ce6327833984f20ce67c583399f560ce67e1833997d60ce60cd83398c9a0ce613883399f120ce67d383399f7e0ce67ee833980020ce619183399f420ce62ba83399f760de20cdc2f703350c8e129832380460c8e00983238f0a0c8e0d3832385ee0c8e33b83239d0e0c8e2fd83239db20c8e77883238caa0c8e32383238cf60c8e72e83239ca60c8e73483239d060c8e2fa83239daa0c8e77683238c820c8e32883238cae0c8e7c783239f520c8e7e183238cd20c8e5f5832385660c8e73283239cfe0c8e2f683239da20c8e77483238c7a0c8e327832384f20c8e7c583239f4a0c8e7df83239fba0c8e333832386ba0c8e80783238cca0c8e7ec83239f760c8e7d083239f120c8e13883238c9a066e31b819b8b4e066e77c819b8656066e0cd8323858215da009c02300270d14009c32300272fbc009c0130673114c747432380460c8e24483448047094c011c0231cb90bde19c8bec834f069c17bcbf705ef0bdc191c32317f10d16743834488bf300422fc5eb08bd1ea61a387a985e21d561b0875586da3012044c4b501131d54044c0890f53317c1d0425384a615fe705857f82a63822251c78509472fb4251c33909473b84251ce7f09470ccc251ced509473bb4251c63b0947193c251c27909473e2c251c0c309473e24251c27109471934251c577094718dc251c3310afd0c8e19184a389462f9a10ac785042b3eac10acfc3042b19a410acbed042b0ce410acee1042b030c10acfdb042b3e2410ac667042b09c410ac35d042b193410ad00f042b18dc10ac665042b3ba410acfd7042b3b4410acfbf042b17b410acfa5042b39fc10acf99042b39dc10ace75042b08541f142d385a61d9a393cfbf0e4f3e84393cfdd0e4f3eec393c0010e4d1e9e38d866a8ebf2fbc3afc8e90ebd125624a87a787921e9e1b887a78ac21e9e2e284468f4b09845f547a38a6e11ba3d0cc010f432d742b9416582ca1e860b386208f370224342c4c50d0b0dac3424799854e1e660a8879987ce0ff200ec673003b0074337479785461e5e0a8879787ca0ff23cac73317dd1d0e362874397ce1d0e36587438d6e1d0e0648743810a1d0e1fe87438e8604e23c9c0eb0f27153c3c9c38b0f2314e42b0453f87ae14fe1f0853f810a14fe09c853f81d614fe13b853f8a9e14fe1c5853f8ab614fe2c3853f897a14fe258853f82fe14fe126853f88fe14fe29f85608f1f0ccc3c7c4891cfd16767d5859d9f8616767e2859d9f6216762ce8fa48c4314c4310478d84b615822cac66d0b2b0d6c2cad06f0b291e2e079878b8aae1e2e12287898a720e223a1c0ed0e870e5c3a1c4e90b5512465af849196aa1242265c4cb07350de67eb83799fa60de61bd837986f21d0a3c3c4ad0f0f12e41264785a0121e161bb90068eff2fc43bfc8d70d5d1df618183928abf30042afc55f0efb33341d14409881230023bdcfa10ef719943bdcfc11fad1ae65f886b9978e14aa331cc010cc72f4c34f40d59802035625680d581aa151a21cc4390d71104e20986628033006412644fb89f617723bcc3210a8d09065f7824191ae090643682418b82090612086b28e6300d4398cc170059148e2e28522813b0dc4398403f814a00fe04e803e85d7054c175c23b05d51dde2f58775880e112a3b9c10b0519162e301858a870f0e1c5f646d5840a1b561f286d587ce1b565fc842b885630022b2c4670acb1a942b2c7330acb077c2b2c1c10acb206c2b2c81d0acb145c2d640098012140216bc2d70acb08ec2b2c6d505c90f5660083d58aca0f561ea845887970b5c1e5c23b07970e041e5c6af079733141e542d982a60b6616c86b08edb2f4c3b6ca170ae51dae3a38bf68ed31b2c1a5465f8cbe1ee20a2c0e3028b051c0a2464b8c961da6362871089bf023426f46bf8d7e1da6235876999061482353cc030d4f1094353ccd30d4d08161028be8802b003c00ac01518091d9e2c4870e80130024263476597a60e0211bc23b046f08dc1c04763873608823a4cfb30e9316747d846e18dc22fba30acbef0c2b07a430acb5d0c291c162a78705848a1c165f7870581da1b865ab86e191b6119a276cb5b0b1111d65f8847585ca11d62b584758daa11d646b847591c211d62e9847588ea13b660184ed8a7213b620382b688eb2fbc23ac3e108eb15ac23ac54f0867174c27e43f189b60fc20d5c1ab17fd02ee05d8bfe87e710cc3a4427d88ea09f2011c0231cd9094e12986e0840b13b4102c3f31801054e3c2815382a62fc20fec94703f901fe03b807e809b08143824047808e0132081c10317fd1d3e429874e8e63214c39846cd8d9a2fa2299c2a90a650c5e18b8bea8407)) (q (ReplayFast.packedGroup 6 0xaae1d182ab826e0aae21c82ab90fe0aae37082ab8ba20aae07b82ab87260aae17d82ab86160aae5fb82ab93360aae0ba82ab8d160aae58782ab83460aae0d686a881db0e3c076c79901db0e3c076c15101db0ff4076c49101db0e3c076c0ed05570aac15acc03056b300415ac2b1056b2fbc15ac2b508f321b423cc4dd08f3054423cc6c508f32f9c23cc6cb08f31adc23cc0c908f3021423cc74308f304e423cc4b308f31acc23cc39708f32dbc23cc51108f3092c23cc12508f3162423cc26708f3052c23cc4790b7f16ac2dfc1770b7f08942dfc1ad0b7f01042dfc24f0b7f1a8c2dfc4b50b7f08242dfc1ff0b7f0e242dfc0350b7f2fac2dfc05f04ad12461c7849181da1246155849198061246158849197de124615a849190da1246600849195ae124626e849182a2124636584918d6e124634184918496124609284918b121246133849188f21246112849187fa12465f78491980212460648491840a12461f084918c1212463d08491966e12461278491868212460a584918272124607b86b285573004155cad705570e3c155c15105572f0c155c2ab09232fbc248cb57092315ac1fe42ab871e0aae60082ab95ae0aae0a882ab81da0aae155849187fa12465e1849189ba124636584918d6e124630484918ad6124643f84918922128e12584a38b12128a1c7c0ed071f2fc41c7c8e3071f0e3c2dfc3e70b7f16fc33bccbf0cef1abc33bc15307f918be09a862f87b618be075862e8b7f2fc42dfc8e30b7f0b641fe438f81da0e3e5f8838f91c60e3e362838f97ce0e3e365838f8d6e0e3e064838f98020e3e5e8838f85b20e3e358838f85ca0e3e374838f90a60e3e042838f87fa0e3e09c838f8afe0e3e304838f84ee0e3e43f838f966e0e3e3a1838f872e0e3e5ff838f871e092a2bfc23b0aff08842bfc18117d5128e5a388ac81db0d0407641a7834e128a10ac1a704290d760d385be86a315fc1a8433d8f0a0d7217bc2f7067b15fc19e429b8afe0a6a14bc57f052d09b62bf826c8017069c005426b834e09ae17b826b8afe09aa19dc1a70675191e0d38646865f15fc197c2f7065d0cae17b832a8027004c33bc2f70ced180617b8601802618023ecc2f71da11f5e0d38f888fab1e14806402380463a1a129c2531ca51f4e0118e888f9b0bdc76a47c785ee3b623e2c1a71f151f0e0d38f8e8f831e1480742ef8f0a4042165c2531ca103b617780ed81da0b2e06482cb85961f061f387c189ca1f060a987c182a21f065f887c1997e1f0619086ae88cb10e435142cb85de0b2e60082cb97a20b2e5e182cb859611962328c0285df0d04177c0ed05df0324177c2ef0f830f9c3e0c4e50f8305443e0cbf10f830c842a147bb82a21eee5f887bb90a60e0a177c0ed05df1b14177cbe705df0324177c2ef0f7708143ddc4e50f7704c43ddc1530f7705443ddcbf10f770e0c3ddc2eb0f77214c3ddcbeb0f7706043ddc2210f770a143ddc75917dd1e560be8795830e09321d5c3ab0f210bbe60082ef8ba60bbe56b857281db03b4177cbf105df0544177c7bb05df0bbc3cac23f17e1141e601850787c2141e3e185aa891f371c247c0f50f29121629b8485890a158217ec52705fb123c17ec2fd0a0f1324283c18908d90e265f383898082141a076cbff01db0324076c60b01db03b41c4cbcb07132f441c4ccbf071330041c4c3e707131e641c4c459071314a41c4c34107130f9c1c4c535071304c41c4c78b07132fbc1c4c8d70d5d03b630580ed8d8a03b606480ed81da0e263cc83898f820e261a0838987ce0e2629a838987121f1609887c588b21f1629487c58f161f163ac8bee8f830d043e0c0ed0f8303243e0c5350ead11d6024858c81db03b423ac26117d503b61a080ed980203b656b80ed8d6e03b636580ed8f8203b630580ed8d8a03b65f380ed819203b61c480ed82a603b637480ed89ca03b609c80ed8c1203b61f080ed90fe03b659b80ed8f1603b65f780ed8d0603b612580ed84ce03b62d580ed81da11d61c78475808611d21c7cbef071f08ec1c7c853071f23cc1c7c6b3071f2fac1c7c25d071f06041c7c8ad071f08841c7cb4b07c50e26601838997ce0e261c0838984760e26429838989e60e265f5838983020e2662e838984420e263ac838997de0e260de83898f8a0e26272838982620e260a78389828e0e263c58389875e0e26019838987260e2605c838987360e2629b856080671554019c09300670e3c019c389006701d401947c5989a1f1630487c587ae1f161f087c582721f1621c87928f831d5c3e0c1530f830d043e0c6cb0f831adc3e0c0c90f8313943e0c1390f8315ac3e0c6090f830f5c3e0c3e10f8321fc3e0478b98061e2e075878a8f87155c3c447c196aa1f0627487048ddf1bbc27247bf80be1c2a3decc010f7b2b5c3b647bb8c1e2ffa3dccfab0f7319640614053809e014e02981908f6b0fbc28b477b896a1a8a3a4cbe70e930bf43a4c18700551a9e60186a791d21a9e5a386a681871e14061cfab01873e9c061cfc501873f6c061c66701870004061c35d0187030c3a4d00f0e931d243bd47b19f421ec67dd83ad8f0a0eb239cc41917d9163e129858f8afe163e17b858f834e163e3c2858f9ca2163e734858f9d06163e2fa858f9daa163e776858f8c76163e1a9858f894a163e1a8858f9c9a163e732858f9cfe) (ReplayFast.packedGroup 6 0x1bfe41486ff97d61bfe37f87158db6151237fcbe70dff2fac37fc1810dff2fbc37fc02b0dff163437fc3090dff033c37fc6a30cef0e6c3b0454580ba151602f854597ee1516298870a8a5714ac2a2c4bd056914ae2df852b81621e8a1d8c55f076303041d8c6b707631b2c1d8cc0107632ecc1d8cb550763150c1d8c24b0763099c38340c197fe03065f880c19802030660180c1978e030628880c18a8a030621c80c190fe030606083b184760ec617283b1876214ae46d852b831e14ae0c48bee81833004060c54501832fc4060cc0301832f1c060c0c10a57179c295c52b0cef2d5c33bc1530cef15ac1fe45e79802179e43f85e78872179e5f885e7978e179e28885e78bce2fba098c1310271179e0c485e7831e0ec22dfc39b0b7f16fc2f3c17f0b0d063e5f8818f8246063e2b0818f84b6063e470818f8eae063e37488ac83131b140c4cbe7031302140c4c0c903130e9c0c4c3af03131c1c0c4c54f0263313409840c19802030659b80c190fe030621c80c181da030628880c18d8a03065f380c187b2030657280c196ee03062ad80c18aa6030604280c1842e03060c480c18182063e5f7818f91b6063a060c0c10bcf072c2f3c39b0bcf08a42f3c5210bcf03142f3c5610bcf0e9c2f3c43b0e0d15165f88545980215166018545978e151636585458d6e15162af854596ae15165aa854597de1516125854584ce15162a285e785d61c1a2a2cc030a8b30042a2cbf10a8b2f1c2a2c6c50a8b2f9c2a2c5450bcf0fa42f3cbf10bcf2f1c2f3c8e10bcf150c1fe45bf873616fe12685bf8962086a2a2c3d90a8b2b942a2c0850a8b085c2a2c18117d514463058bfe89bb21cc14844b3856212ba24cc48f1b890d3616d834d8bda0d363ec834d9dd20d3631b834d86aa0d3613c834d8f8a0d36061834d8fae0d36138834d8c9a0d361a684999e3e126619b8499891212462bb832a88f31cc45f343f387b20fce57283f38a420fce2f983f3810a085a1c7cbff071f18345f842b58312085a0fecb55094503b607681fd855207f607681fd854607f2155cc0105572d7c155ca0f04a9081e2c48207969622b20fecc0103fb03b40fecbf103fb2f440fec1fd040f054c103c29d040f1d645f741fd980207f65f881fd97a207f623c81fd97de07f60fe820791ae0b920fec6c503fb2f9c0fec08503fb1b2c0fec6b703fb30040fecad703fb2fc40fecbd103fb11e40fecbef03fb1a0c0fec24b03fb0aac0fec0c903fb08ec0fecbeb03fb06040fec1fd040f04dc103c207056b1bfc15ac6fd056b1bec15ac6e9056b1e0c15ac8f3056b0ad41c7c439071f2ffc1c7c5f1071f0e3c1f9cbf707e7266c1f9c3f3092306cc248c7150923096c248c1a5092306b4248c74709231a2c248cc5d0923052c248c5d10ac10fce12e8bfe856b2fc415ac0c9056b1b1415ac6b7056b0aac15ac479056b2fbc15ac6cb056b300415acad7056b2f4415ac683056b092c15acbe7056b021415acbeb056b060415ac23b056b07f415ac137056b081c15ac8f3056b1e0c15ac6e9056b1bec15ac409056b0ad41f9c1b307e721b41f9cbff07e710741f9c8ad07e717c41f9c14107e72d2c1f9c38f07e7093c1f9cbf707e7266c0ba42b597fe0ad612e8bea840f2fc4103cc01040f2f443ac41fd97d607f636581fd8d6e07f660081fd95ae07f65f881fd97a207f623c81fd97de07f634181fd849607f615581fd83fa081e362820797ce081e10282078c12081e16f82078f42081e21c820790fe081e59b8207856a081e5ff82078bce081e2f882078b1a081e46b82078eb2081e2c4820780ba081e02f8207915a081e37e820797ee081e12d8207835a081e3a3820787e6081a23cc29d01d90c2e19d830b9f820c2e1ae830b9fae0c2e39b830b9fa60c2e3e0830b86be0c2e336830b8faa0c2e837830b86b60c2e836827c856b09745ff42ab98020aae5f882ab97a20aae60182ab856a0aae5f782ab8a560aae46d82ab8dfa0aae37d82ab85560b9215ac29d01d907f65ff81fd8d8a07f65f381fd97e207f607681fd980207f65e881fd91c607f617281fd810a07f606481fd8d6207f637e81fd8df607f615581fd856a07f609b81fd8d9607f635b81fd95ae07f614e81fd97de07f634181fd849607f65f581fd830207f63c181fd8dd207f62f881fd861607f638b81fd90da07f645681fd84b607f60d281fd835a07f61c781fd97ee07f64cd81fd8e8e07f634581fd893207f60a581fd8ba207f62b081fd887207f620481fd883207f60a081fc82972fbc0a5c86d02971acc0a5c2410297052c0fe438f97ce0e3e02e838f87120e3e0ce838f80560e3e17d8556861709745f5417583fe05d6104817484fb09f4185c4710a890ad607682b597e20ad660082b597a20ad647182b585ca0ad614e82b58d620ad637482b58dfe0ad636582b58d6e0ad656b82b597de0ad634182b584960ad636282b597ce0ad65f582b583020ad637d82b58dfa0ad616b82b5840a0ad630482b58f420ad643f82b5966e0ad65ff82b5856a0c2e38a830b8bce0c2e0d6830b8b1a0c2e02e830b97ee0c2e5958746856b2ffc15ac25d17d50aae36582ab8d6e0aae07682ab98020aae56b82ab97a20aae14e82ab97de0aae34182ab84960aae13382ab8d8a0aae5f382ab810a0aae06482ab98060aae5ff82ab85be0aae5ab82ab840a))) (q (q (ReplayFast.packedGroup 6 0x71e0a981c78496071e0e382bf83660afe2c482bf832e0afe2a2858c838f138c0e3c53b038f0afc1c440f1896a0fe2074cbeb01d3141c074cbe701d33014074c4e301d31484074c4b101d312f4074c2c7084103965f580e58092039618b80e58b1a03960cf81b2805b03c4016c0e9005b00c4016c245005b0e2c016c6ff0059011e072804681c31b2c070c6b701c30ec4070cc0101c302d4070cae501c30aac070c24b01c3099c070c0ed01c32fc4070c50f01c30e84070cbc701c30304070c51101c31b14070cbe701c30324070c08501c30834070c70701c30ff4070c13101c30814070c3e101c316ac070c25501c303dc070c0e1038f010c0e3c041038f03a40e3c5d3038f00d40e3c1c705870b0c255c4b1095712f4255c1f7095711bc255c17909572fac255c6f7095714040d9446f88de12ae29b824c8587147c161c52105870dd4161c3650587138c161cc05058701245f541c797e2071e47181c790da071e35981c79042107205ac3b1016b0e8405ac0c1016b1adc05ac6cb016b03b405ac6c5016b2f9c05ac0c9016b02d40e3c085038f04c40e3c1c705870ff416143898daa146a189c553095508ce1e48233876a08ce1198638861b09c43eb42c385860c3624b8bea8587051c161c14f05870534161c15305872f9c161c08505871444161cc0105870fcc161c2ab0587092c161c2c3061b085c186c5e5061b0884186c4bd061b00dc186c421061b2fac163c6db0a890b0e25a8738838f2fc40e3cc01038f2f1c0e3c2c3038f071c163c49717d5071e1f081c7840a071e5f381c7810a071e28881c79802071e1f981c78556071e12a81c78496071e2e981c784ce071e38a81c781ee071e10b81c78442071e25e81c791ae071e37b81c790da071e2c481c78d66071e45681c7838e0b1e12d846e85871444161c2c3058f125c5f540fb8ab603ee2a980fb81f608a2161c04b05872fc4161c8e305870f84161cbe705870214161c79b05873004161c3f305870aac161c24b0587099c161c5ab05871c54161c21705870884161c3890587140c161c4bd058701a4161c30d05870c4c161c2c3058f0b1c37b4715896a1ce21d8c3b10b8d1bfe04985608b8f08e45f544e198ea178a1d8cbef076303b41d8c0c107631adc1d8c6cb07632fc41d8cc0107630e841d8cbc707632f4c1d8c6c5076303241d8c0b507630d041d8402f828e00be5f5802f97ce00be270802f89c600be2d9802e817b051c05ecbeb017b2f9c05ec4d1017b138405ec5c7005f0fdc017c049005f1634017c07f005f0034017c02f017b02f437fc0b90dff158437fc43b0a3d1436600850d941e143612a850d83ba16b21d8c50f07632fbc1d8c511076304c41d8c50d076116ee02486fe8a1b053c286c14d0a1b054c286c0e30a1b03bc286cc010a1b2b94286cbe70a1b1004286c2f10a1b14342ddc5710b770a142ddc2550b77283c2ddc20d0b77088c2ddc4bd0b772fac2ddc4210b7716242a242338b7608ce27c844e841b083411942f1829e0bc662682f181e60bc607582f187160bc607182f181de0bc6178878a8a1f125c5f542f197ce0bc62ee82f189c20bc627182f189b20bc62f982f1980a0bc6178850f8612143e049850f8736143e2b0850f85d2088a200cbe708030aec200c27708031004287cbeb0a1f0604287c2230a1f12c4287c4bd0a1f1084287c0490a1f3014283c4e10a0f0d9428d442197d610862c68421806a10860b7842180b610861b2850e876304c41d8c0f3076303ac1d8c38b0763038c1d8c0ef076330041d8cae5076314441d8cbe7076313941d8c3ff0763190c1d8c205076316ac1d8c37707630dc41d8c37507630d941d8c421076309541d8c267076314e41d8cbf70763174c1d8c24b0763141c1d8c5e3076307741d8c2bb07631a4c1d8cc050763245c1d8c5f305e102d65f880b5980202d61d080b5978e02d65e980b5818202d607680b58a2202d636280b597ce02d606480b5810a02d609880b5816a0ec61d8871588fe1c5663a87158ae21c56142871584361c562c38715897a1c560bf87158be61c562df871584521c5628d87158a6e1b5621685da88ff14ac23fc27708ff086c23fc58708ff12c423fc4bd08ff05fc23fc5f308ff16fc23fc22908ff146c23fc53708ff10b42f143b181920ec636283b197ce0ec604283b182620ec607583b198020ec638383b187fa0ec61ff83b18a720ec620383b1840a0ec612a83b18ba60ec629583b18bc60ec613b83b189f2086a05ac085016b0f6405ac3f3016b11fc05a43a197e20e861d883a187421b5611d86d591ae0b921d0c3b107430e8436ac6d50e2b0ff438ac1530eb10e8636283a197ce0e861d883a187421c561fe871582a61d621d0c08507430fa41d0c3d907430e8420e46ff8b1a1bfe00680348bbb146c2eec42d0bb90ec65f783b187621bfe60086ff8abe1bfe2e986ff97e21bfe28886ff8d8a1bfe5f386ff81921bfe04286ff82621bfe07586ff8dfe1c5616b871585d61c5628383fc8dff1bfc38ac49717d51bfe06486ff8d8a1bfe5f386ff810a1bfe09886ff97de1bfe1d886ff98021bfe2af86ff8ba61bfe06086ff8d6e1bfe36586ff81da1bfe5f886ff8a221bfe1f986ff8d3e1bfe1f486ff941e1bfe1fe86ff84961bfe0a986ff829a1bfe1c186ff8a861bfe13386ff91c61bfe2a786ff8a56) (ReplayFast.packedGroup 6 0x1e155800797e2001e02180079806001e600800797a6001e00c800797ee001e29880078c16001e5f38007810a001e2908007843a001e367800781a2001e5ae80078182001e5f58007800e0196235806580ca06a620e81a983fe1b02068cbf101a32fbc068c04301a3300c068c60b01a33004068cbd301a32f9c068c08501a30aac068c24b01a30954068c20501a304dc068c04701a306a4072401997ce006604280198c1600661e4801986e2006631c8019868a006623c801981a2006626c8019897a00620e3c6cb038f1adc0e3c02d038f0a740e3cbef038f02f40e3c2ab038f092c0e3c0ed038f182c0e3c6c5038f2f9c0e3cbf1038f010c0e3cc03038f07e40e3c507038f30040e3c0c9038f1a7c0e3c3e9038f10240e3ca17038f00540e3cbf7038f14c40e3c6f7038f01e40e3c41d038f235c0e3c86d038f1d640e3c589038f08240e3c1ff038f1bec0e3c8ad038f06b412b41a98a0e06a628f81a98a4206a610e81a986ea06a62718616802b2f9c00ac085002b182c00ac3c9002b18e400ac311002b11e400ac4e3002b12f400ac14f002b051c00ac01508d506262188136817b03b405ecbf1017b00b405ec29d017b2fbc05ec043017b300c05ec60b017b0f6405ec611017b3f8c05ec639017b3ec405ecbf7017b300405ecacd017b2b7c05ec473017b0df405ec1ed017b3b8405ec013017b3c7c05ece8f017b3d5c05ed0db017b378405ec6cb017b1adc05ed0cb017b19ac05ec0bd03132f4c0c4cb71031341ac0c4c0c1031303640c4cbeb031309740c4cef9031310740c4c71d0313235c0c4c645031339740c4c14303130b2c0c4c7030313191c0c4ce690313093c0c4cdc503131f4c0c4c41703131a340c4c5fb031319ec0c4c4a503131f1c0c4c67f03130d440c4cef1031339340c4c63f031339940c4c65103133a140c4c657031317d40c4c7c303131f340c4cfa903133bb40c4cfc3031318ec0c4cfdb0313193c0c4c667031309e40c4c5a903131f142d140c18496030603c86f6817b2fc405ecc01017b1b2c05ec6b7017b157c05ecb5f017b092c05ec74d00f306cc03cc41d00f321b403cc14100f303c412740439802010e5e3804396ae157a016cbff005b00b43d24031980200c65e3803191c200c60fe80318e82128a016cbff005b00b4018c49717d500b6016803184722faa016c341005900be5f5802f97ce00be2b0802f887600be214802f8a3600be268802f89c600be254802f817a00be01785d8805b03b4016cc01005b1444016c0c1005b00c4016c079005b0324016c131005b10e4016c87f005b2cdc016c189005b2fc4016c6cb005b1b14016c043005b054c016c02d0353096c0d4c53b0353235c0d4c77f0353150c0d4c8ad0353207c0d4c58903532dbc0d4c73311a900b60a3802d829e00b65f3802d841a00b6283802d8ac200b61d3802d887600b601681a98a3206a628d81a9897a06a627181a988d606a660281a9812206a601a81a980922faa021c0c9008704c4021c87f008710e4021c6cb00871b14021c1c700871394021c3d7008708a4021cbe700870834021c43900871584021c43100870e2c021c5190087146c021c043035301040d4c4bd035307dc0d4c46b035300d40d4c179035306a45f5418997e20626362818997ce062636581898192062604281898262062610d818982a6062635c81898312074e12d81d38a76074e46b81d38a86074e45681d397a6074e2c481d3872e074e14481d384fe0bc20c4c0c903131b140c4cbe7031302140c4c131031315840c4c18903a717440e9c43b03a710a40e9421b8192086e362821b97ce086e042821b8262086e365821b838e086e272821b843608a612d82298a7608a646b8229872e1b6210dc3e104370f5c10dc0850437158410dc3a70437174410dc4310437107c10dc70503a714640e9c51b03a712f40e9c5f303a708840e9c1d304371acc10dc6ad0437174c15b407980f2086e11c8bea80f30d0403cc6c500f32f9c03cc03100f310e403cc0c900f304c403cc0ed00f301e410dc50f0437144410dc0c104372fbc10dc0f304371e4c10dc0eb04370e2c10dc21b04533134114c39304531584114c53704530c24114c0ef0453051c114c14f0453141c114c20d04531004114c39b0453088c114c4b104532fac114c421045305bc114c04904533014114c4e3045d086e060821b8062086e288821b8a1e086e5f7821b8872071e0c481c78f221c1a03cc5c700f3032403cc6c500f32f9c03cc08500f304c403ccbef00f3062403cc03100f310e403cc0c100f303b403cc51100f3179c03cc079038f11fc0e3c285038f15c40e3c21b038f161c0e3c4bd038f05fc0e3c5bf038f08a407dc5370ac101e606480798d8a01e65f38079810a01e6098807981e601e6383807987fa01e629f807980f203ee29c80fb880e03ee29580fb8f2603ee2ed80fb89ee03ea078c8d7040d038614380e184da0ce205acd93016b1b7c6ca4031806202d611c8bea80630ec4018cc0100632fc4018c3a100632f1c018c0c100631adc018c6cb006303b4018c51100631b14018cbe700630324018c0b500632b94018c50f00630aac018c24b00630384018c15300630534018c14f0063051c018c50700630d04018c13100632fac018c0f100630394018c1c700633014018c031057f0b1c01a41c797d6)) (q (ReplayFast.packedGroup 6 0x56835801580ca0056125801581b200565078015806200567478015810a005611c8015853a00562fd8015802a02f678f80bd872e02f63e380bd9f6202f66e280bd9de202f614380bd8c7e02f613680bd8ca202f615980bd8cae02f673280bd8f8602f674280bd8bea02f63e680bd9dda02f607880bd9fc602f605e81998e360666335819983da06665e38199831e066616f81998a8606260c48678817b3d5c05ecef9017b18ec05ec64f017b09e405ec7c5017b3b8405ec013017b191405ec647017b19f405ece5d017b2fc405ec34d017b085405ec0bd03330b040ccc1990337069c0cdc7d11c8503c61b583be80633004018c18b00630364018d06b00633974018cde1006316dc018cbff0063182c018cbeb0063125c018c0e9006336b4018c35300631294018c3510063094c018ce6900631f4c018cbf10063235c018cef9006311cc018cf5700630df4018c0130063432c018d0db0063114c018c03101e33a0c078c1ed01e30cd4078c66b01e31f1c078c71b01e33bc4078c63f01e30d64078c64701e30a74078cf1f01e30e5c078c61501e31944078cdc501e31c74078c65701e30a1c078ce4d01e31f0c078c26d01e33994078c2c101e339fc078c57701e30ccc078c33101e31f34078c7d901e33bb4078cee901e318ec078c63701e3193c078c64d01e309e4078c27101e31f14078c7d701e33eac078c65901e3030c078cfe301e30dac1df406597fe0196305806597d6019624b8065821a01960d48065a0d6019672e80659bc201962db80658872019607480659b5a01961a98065894a01961a8806584a6019673480658fa601965f8806591ae019677c806588e601967ab806586fa01967708065802601968658065966e01960b3806584ce01960d980658db601960788065915a01960d3806584b601965a38065835a019674180658ac201960f680659f32019619a8065875e01961da80658cd601963e3806581c201965fb80659f62019638d80659de2019614380658c7e0196136806586b2019615980658c8e019673280658cf601960cd80659d1e019614e80659e3e01920d4cbf103532f4c3ad41a79cee069e1f18e7483372ffc0cdc3b503373ec40cdc3af03372fc40cdc8d703373d5c0cdcee103372cdc0cdc4530337108c0cdce7f033702140cdc33303371f340cdceed033718ec0cdc3570337195c0cdc7c30337066c0d3cf1f034f1a940d3c615034f1acc0d3cb6f034f1c740d3c24f034f03dc0d3c45d034f150c0d3c75b034f1d640d3c2c1034f1f2c0d3c7c9034f21440d3c137034f41ac0d3c76f034f08b40d3c3e5034f3f8c0d3419b84de066e624819b84e6066e2ec819b883e066e21485e083170a745f740d197ee03467d880d1831603420bac9ef02eb266453641578f061d9208ec5ed023b09c408ec7d909e9043612e8bfe81d309945ff401597fe00563058015876a005600a80e9823a1252072cbf701cb3ec4072c7190e4d001e5ff8007805a001e151800681c3371c070c0f71b89001e00380e184722faa068cfbf0f6102f672e80bd97d602f673f80bd8bda02f63ec80bd9dd202f631e80bd833602f632780bd8c9a02f613c80bd84e202f63e280bd8fae1ee2003cc01000f001c05ecae5017b02f4068c2ab01a300b4068c29d01a31b2c068c6b701a3092c068cbf101a32fac068cc0101a30974068c0d101c31eb420e40d180f2034646b80d190da1852060cc010183285c33140bd805a02f614e8bee816b182c05ac36b091501963468065894a01961a88065816a019638c80e080872fac021c5bb17cd00662f687d8802b2fac00ac60b002b2f9c00ac3c9002b017400ac4d1002b136400ac4a9002b1d2400ac035002b144c2c64007800e005624b8bea800f2fc4003c02d000f0a74003cbef000f010c003cc03000f11cc003c0ed000f182c003c37d000f07b4003cee1000f3c7c003c6c5000f2f9c003c085000f3a3c003cf57000f436c003cc01000f3784003c6cb000f1adc003c0c9000f141c003c1f9000f02f4003c2ab000f092c003c0b5000f071c003cbd3000f41ac003d0cb000f19ac003c71b000f001c00ac153002b313400ac14d002b053c00ac147002b043400ac015003336b400ccdc500332fdc00ccfb100330d4c00cc28700331c6400cc4a5003309b400cc35100330064032c1f100cb1314032ce7500cb3f8c191401997ee006638c80199f620066305801988e6006674780199eae00665f8801997ce006610e801981ca006619c801981d200660e88e76800f3004003cbf1000f2f4c003c29d000f2fbc003c2ab000f092c003c60b000f2f9c003c043000f300c003c1f9000f0064003cbf7000f14c4003c00700cb12c4032c4bd00cb0194060cb5d01832fac060c6f7018306cc060c07901831074060c8d7018321b4060c58901831404060c1ff018322b4060c58d018306b4060c65b0e8d019625e8065896201965f78065855601965f88065808601966018065803201965fb80658a6201963058065849601965f38065810a019612a8065840a019609b806597d6019637b806580ca03060d980c18a36030620e80c191ae030643680c18b1203060ab80c18a0203061bb80c188fa030607880c1915a030632d80c1835a03060ba80c18e8e03063d980c18cbe1a1a032c60b00cb13e4032c44500cb17442e0400797de) (q (ReplayFast.packedGroup 6 0x41ac0c4d0cb03132fac0c4c37d031343740c4d0ad031316740c4c669031307c40c4c45f031318cc0c4c521031314640c4c67503133ec40c4c365031319ac0c4c18903f311dc0fcc1f903ff099c0ffc24b03ff03640ffcfdb03ff199c0ffc33d03ff1f040ffc66503ff3f5c0ffcfbf03ff3e940ffcf9703ff032c0ffc79503ff02140ffc39b044507e606481f98a9e07e61a0813083e31304003418997d606265f38189a14a062616a818989ce06260be818883ab084c23b409b800e026e1f3809b8c06026e00a809b82aa2fba03ac56100eb113c03ac51b00eb02a403ac09b00eb01d40eac0c503ab10540eac3d3061d074e00381d387ce0ff20e8cbef03a3300c0e8c5670b15071e1e584fa83672fac0d9cbe70367141c0d9c51b036712a40d9c4e3031306240d9c3f7036701fc23a41a79806069e20281a7874e069e29c81a7880e069e22881a789f2178a0c7c291031f018414740778552001a032cdc500cb0384032c48f09d1015e2d680578ade015e34c805797ee015e1bb805680b303641254057876a015e02e85ae802b2fc400ac01500af300c02bcbc700af001c02bc6c500af2f9c02bc0c900af015c02cc08500b314d43ab40578552001a00ac01500af143c5ff402980ae00a602c8190802b001c00ac0ed002b1b1400ac0c9002b0f9c00ac01500530aa4014c3fd00532ffc014cbf100532f9c014c5e900530aa4014c4c100530194014c085005314d4014c23b00531abc014c131005300a403bc8d717dd01960428065856a0c4a014c4c100530aa4014c3e7005317a4014c567005316c4014c527005314a4014c313005300a4175401f847213c200acbff002b007c00acbef002b069c00ac065002b001c00ac3e7002b17a400ac18f002b01dc00ac1b3002b10e400a41b397e206ce2d881b380421d6200ac1c7002901de00f807797d601de0d38076831f2fbc0c7c007031f0f9c0c7cbf1031f03240c7c59b031f1bdc0c7c8d7031f063c0d9c7590367150c0d9c6e9036704d40d9c8ad0367096c0d9c561036700540d9c5d103672dec2e0418f800e063e37b818f9706005203bc00700ef2e0c03bc25d0029007e5f5801f8472007a014c3cb00532f1c3c5401f97fe007e076801f800e007e0d3801f80ca007e362801f8192007e0d9801f896a007e00f80298bd200a628380298ace00a65f5802987ce00a65f380298b6200a629080298a3e00a629380298a5200a6268802989c600a61ba8029805201de03b818f828e063e03f818f8d920fda03bc56700ef0f9c03bcbf100ef18bc03bc40500ef1e0c03bcbd300ef10bc03bc53900ef1ac403bc757056d00a6098802981c6062200fc4ad003f12e400fc59b003f17a400fc507003f159c00fcbeb003f2fc400fcbe7003f032400fc029003f053c00fc147003f007c03bc077031f01fc0c7c1b9031f01240c7cc05031f138c0c7c2bb031f146c0c7c5dd031f10ec0c7cbc7031d007e5f3801f8bd2007e014801f828e007e0a7801f97d6007e098801f803e07460c481d181de074614081d184ea074627181d182de08ba0d9c5e90367141c0d9c56703670f9c0d9cbf103672f9c0d9c465036716c40d9c4b9036712b40d9c6a303672e0c0d9c0290367054c0d9c14f0367150c0d9c7570367238c0d9c1b30bb9069e03281a7800e069e07681a78d8a069e06481a7834e07464368bee838f09745f541a797fe069e0e381a682f310ec2b0401f97ce007e2f4801f87ce007e2b3801f8b62007e25c801f895a007e014801f828e007e0a7801f97d6007e098801f81e6007e075801f81de007e3c9801f8716007e0b7801f87be007e2b0801f8a6e007e3c3801f8f2a007e0dc801f8312007e00f817983aa05e2014cbeb00530f9c014c4e5005304d4014c3db0053038c014c0eb00531e4c014c07f00530e2c014c02907bd071e2cd81c797d6071e1f381c78bd2071e11c81c797ce071e29081c78a3e071e1ba81c78366071e04284e483672fac0d9cbe7036712a40d9c4e30367141c0d9c147036702140c441a78ace069e1f381a78bd2069e26085b0805300a40d3c027037106260988189808606260778c0480f30d7c3ea402f805e04c2032c2a9000d00565f880158d4600563d6801597de005636580158d6e005646b80158c2a00561d48015802a01965af80658d4a019640c80658d5e0196374802d915a00b61128716802b01e41254007805a001e15180079802001e003801597fe005643f801588720056016801581da0056362801597ce005600a8065980601960428065853a01960328189892e2faa032cbf100cb2f1c032cbef00cb236c032c2e500cb08ec032c6b900cb054c032c6e100cb2ffc032c60b00cb0324032c18f00cb0e9c032c3af00cb1744032c18900c9066e600819b96aa1d020ccc7a703d9062e62682e8817b1314308406597de01965e3806591b601965ab80658dc201962a180658ad61cf2018c2790f89005623980159eae00565f8801581da00566008015800e00565ff80158c1600561be8015a19600567708015966e005643f80159102005621c8015805a005686d80159bc20056362801597ce005636580158d6e0056064801597d6005672e8015892e005607480159b5a005608680159df200562db8015831600561a9801591ae0056252801586a2005612980159cd200563e980158352) (ReplayFast.packedGroup 6 0x496362812597ce0496003812597f20496043812597d604960c08125882604965fb812597e2049660081258d6e0496365812580660496076812597a20496601812587ca04963ac812582a6049637e81258df6049637481258e52049609b8125824a052e1bb814b82aa052e46b814b90da052e172814b8e06052e38b814b915a052e125814b834a052e0d6814b84ce052e344814b8d16052e58e814b954a052e0a58177860e05de17081778ba205de07b8177872605de2a48177887205de5188177945a1a7a0aac25d17d504962f8812597ce0496043812597d604960c08125882604965f8812597a204961ff81258a060496183812591ae04962cf82e481db2fe4076c4c501db1aac5f540b5978e11a2019cbef00672fc4019cc0100671b14019cbe70067001c019cbf90067021c019c0c900670f94019c7290067054c019c033016b2f1c3ab403397de00ce362803397ce00ce003803397f200ce0438033819200ce1f280338e5200ce5f88033980200ce60180338be200ce07680338a2e00ce079803381d600ce1c58033806602d617580b597a602d61b580b5889e02d62ab80b598ca13ba019cbef00672f9c019c3e50067145c019c0f3006703ac019c38b0067300c019c5f10067021c019c7290067051c019c14f00672fc4019c0b500671a14019cbd100670e14019cbeb006715fc019c18100670a14019c1bd00671e2c019c0330ef902d65f780b597ce02d61f280b58be202d604380b58e5202d60a380b5829e02d65f880b581ce02d605a81258a1e04961b581258d7e049605981b281db0a745f740e797a21eea072c3eb0b5903560718c0480c3300c030c4b900c312b42374015851e005603084fc800f001c00ac7990029026e0ca85a0802b005404dc50f17fd02660bf80998386161a03bc53700ef14e403bc39b094100be5f7802f8a9e063a00ac077002b00bc00ac007002b180c00ac3e7002b005404ccbf10133026404dc09b01ab151c06ac0210ead026e1548006813301dc04cc02f0133001c04cc60301330f9c04cc01501332fc404ccc030133024404ccbef0133026404dc547013700843ac40998552001a048c3e701230a8422f40778982001a017c02f17fd007e122801f8aae007e1d2844e802f021400f401197ce004633780118ce600460088017802e301203ac33b00eb3f0403ac35d00eb3f7403a401d803a2f9a012cbe7004b1a34012c02500ef371c03bcdc500ef19cc03bc0e7012101665fb80598b3a0166856805988e2016623b80599f4e0166061805981ca016203ac001075900be003802f8d8a00be5f3802f805e01d60428075855201d62608075803e2faa039ccc50d5d015e294878a805f01dc017c007005f0f9c017c02f00af054c1fe402f97d600be11c802f819200be362802f8d6e00be365802f81da00be003802f802a00be03b802f80e600be02b802f97d600be301802f87ce00be5f8802f81aa00be0178075887201d629380758dee01d6436807591ae01d61fc80758ef601d63578075903201d635280758d6601d60f08075849601d62c48075824a01d645680758a0201d60bb80758b1a01d614987be805f0f9c017c603005f015c017cbf1005f2f9c017c459005f0e7c017c6f7005f21b4017c8d7005f1704017c6af005f00bc03acbcd00eb128c03ac00500eb159403ac73300eb2fdc03ac13500eb0dc403ac3b500eb08cc03ac14700e900be46b802f90da00be22c802f97ce00be601802f87aa00be04c802f97ee00be2b2802f805e026e2c4809b875e026e3c688ac8133027404cc3b5013316cc2b0402f980600be2e0802f91ae00be436802f97ce00be2b2802f849600be2c4802f84ce00be456802f848a00be07b802f84b600be017856280af2fc402bc057013308ec04cc8d70d5d015e5f580578c06015e1f3805797e2015e5f380578af2015e06a80578132015e21c80578a4e015e29480578dee015e436805791ae015e20c80578d5e015e41380579032015e412805780ae026e601809b8ace026e04d845e80af128c02bcb6700af235402bc1df00af070402b409b9806026e0d3809b829e026e0a3809b8366026e216809b89f2026e2aa85e281330f9c04cc60302a901ce5f5807380ee01ce0768073800e01ce301807387ce01ce00a807397e201ce362807397ce01ce064807397de01ce0e88073998a01ce5e680738d5e01ce11d807381aa01ce0e98073828e01ce04d80738a4e01ce2948073831201ce5fb807386e201ce04e8073876a01ce02e8073864e01ce227807380e602660658099813207c63ca81f18a9e07c60dc81f180fe04c20c4cf5703131b140c4cbe703132fc40c4c0c903131adc0c4c6cb031303b40c4c007031300540c4c077031307440c4ccc503131abc0c4c23b03130f9c0c4c603031303540c4c09b0313149c0c4c6f703133be40c4cf2103133b840c4c013031319140c4c647031339740c4cde103132fbc0c4c0f503131a340c4c4a503130d440c4c253031339a40c4c7d3031308640c4cbcd0313074c0c4c14d031336b40c4c5b703130a1c0c4c26d03130acc0c4ce6503133a140c4c33503131f1c0c4c78f03131f340c4cef3031318fc0c4c6510313195c0c4c7c303133bb40c4c63b0313193c0c4c27903131f140c4cfab031319640c4c5290313051c0c4c14f031315e40c4cfe30313)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78632b87c280132fac004c8a900131c34004c00902d9075e2408be683a71c340e9ccb90e2107462e9829083671dc40d9c6d30e1d0476732811c800319a4000c001036715d47ed41ad8ec206b6624828a82ef17e40bbc177180506a619d81a986ba06a67e081a99fb206a67e981a98e6e06a61af81a98f8206a63ea8594834f116c5f8411d8fae047673f811c834b123406141a38046068e2fd81a38f8e068e77881a38026068e31f81a386b2068e32381a38596068e34681a3894a068e1a881a39c9a068e73581a39d06068e2fa81a38f9a068e77681a38c76068e32781a384f2068e3e281a39f56068e32c81a39cca068e73f81a38bda068e3ec81a39dd2068e31b81a38c9a068e13881a38fae068e7d381a38186068e7e281a380ea068e15681a3866e068e19581a38aee068e16081a384da068e14381a39b26068e6ca81a38dc6068e372822c832f2b340cbcadf049d0656180839a831f0e4c202403985f200e20c4c29d031303bc0c4c1c9052905fe33084e480f301e48364137826a04de613813682ef181c0bbcc0102ef2f1c1c740a58736029612680a58ae20642021c26d0085027e04f80a5814a04d20abc00717d90556085828e829739140a5c0091c850496252835081bf08d411740cb922a032e50780cb8d26032e0ee85728193329c38540ab8c9a02ae73280ab8c6e02ae73f80ab80323ba2050c08509e502664708c0280f301e41ad409797e2025e47086b0810f075c126407395ca1db2038cc0300e315a4038c6a900e32d54038cb47049501a61eb834e80af26743474055810a0262025c1971809010e160804389220cda020c351008312946f040378cca1f02019c26d0581001e5ff80078066001e362800797ce001e003803797f200de0438037819200de02b8037854600ce0198037800e00de5fc8037819200de0398037806e01065f8804191c6010616c8532806f01cc01bc071006f00cc01bcbf1006f238c01bc6c5006f2f9c01bc007006f2fe401bc087006f1b2c01bc6b7006f032401bcc01006f1ac401bc2e5006f0b5c01bc2d9006f1e0c01bc049006f214c01bcbeb006f0f9401bc29d006f060401bc137006f010c01bc04b006f037c01bc21d006f01a401bc03700831ea4020c30300831d54020cbf900832fac020cbe70083021c020c1810083010c020c04100ab2fbc02ac3e500ab04dc02ac055012f323c04bcbef012f300c04bcb57012f113404bc0a9012f1c0c04bc6a7049501565fc805597d601565f38055810e01560c0805580860156020805587ca015609b805580aa025e601809797f2025e1f2809797ce025e04b80a1814202ae436870480832f9c020c18100830f94020c087008317c4020c04100ab0db406540418be201065f380418082015602a80aa81bf001c06fc4c517f1032e1b0814a80e701c4039c03300e72fc4039c8e300e71b14039cbe700e7001c039cbf900e7021c039c0c900e72f44039ccbf00e73004039c2a900e70124357407197d601c6003807197f201c61b580718c1601c624b83be8093054c024405782a21be2024c3e509c900ce0198049800e01263cb8bf8808b300c022c5670f11010609b8041808e01065f38041889201061ff8041881a01060208045881e0116024803480730ecc1c94033800e00ce5fc8033806600e6362803997ce00e601c804597d6011626680458552005a01fcbf1007f1e0c01fcbcd0ead00e60198039824a00e62ff8039800e00e65fc803987de00e65f8803997d600e601c803f8f0600fe073803f8d5600fe3a8803f847600fe5e9803f8d5e00fe154877880732fac01cc6c500732f9c01cc00700732fe401cc0c9007300e401fc2a900ad00e62ff803997f200e61f7803997e200e65f38039810e00e6355803986d600e611d803989de00e601c803f82a600fe039803f8d5e00fe190803f91ae00fe5f7803f854200fe3c587b480732fe401ccbe70073021c01cc36b00730d1c01cc3050073118c01cc349007301c401cc0df007313bc01cc6ab0073092401cc235007304dc01cc6430073028401cc4490073011c01cc039007f0e2c01fc03f008b05bc022cc05008b0104022c049008b00d4022c0450197032c3ca4125806604960038125897e2fe2073c15517e1015e5f8805790a6015e043805787de015e09280578bfe015e36680578f6a015e29a805781ce015e35780578642015e46b805788b2015e02b8bee80e72fc4039c15300e701cc1c241558f06134a092cbf1024b214c092cbcb024b1eec092c2e5024b1ca437640338066049611c8bea81db055c5f840b5816a2fc2019cbf100673004019c0c900671b14019c6b700671b2c019c007006700cc076c0ed024b2f44092cbe7024b2fe4092c087024b0f94092c12502ab1ae40aac8db02ab2d5c0aac15302ab1bf40aac6fb02ab1ba40aac78302ab1e040aac76f02ab0b940aac72902ab04dc0aacbeb02ab06040aac41302ab05540bbc70302ef092c0bbcb4702ef1a9c0bbc5a102ef068c0bbcb1502ef2c3c344414b97ce052e0c0814b810e052e09b814b808e052e0a581778e8a05de19f821c82ab2d5c0aac3e502ab17c40aac86d02ab1d7c0aac70302ab17440aac72f02ab092c0aac44b02ab2d1c0aac0a902ab188c0aac8b302ab1a5c0aac1070a7904966008125806604960d481248297011c30b41258192) (ReplayFast.packedGroup 6 0x4e408cc5d10233153c08cc13b02330cd408ccbef0233090408cc8f302331a0c08cc275023321b408cc24b0233162408cc167009901265f580498092046624b8bfe80932fac024cbf700931574024c31700932fb4024c00700932f44024cbff00930834024c0490233023c08cc08d0233021408cc59702332fe408ccbe70233037408cc6490233245408cc5a502330edc08cc1bb0233287c08cc11902c309740b0c16502c316240b0c24b02c31c440b0c13f02c321c40b0c61302c31dbc0b0c78102c310e40b0c56102c3096c0b0c8ad02c31d2c0b0c8dd02c323cc0b0cc0702c315040b0c161032b153438f404997ee01265ff8049863e012621c80498ac201262728049832a012654f8048832b096c0cac25d032b09840cacbd1032b0b840cac3e1032b04e40cac5d3032b2fb40cacb39032b2cdc0cac007032b0cd40cac13b032b23cc0cac195056b09d415ac37f056b177c15acbef056b21bc15ac54f056b093c15ac2670569065659c8195966e065643e8195854a0656456819589da093a09dc1a7027708b409dc33305c901265f6804997fe01265fb8049862e012618f8049887201262b0804984b6012659c804984ba01261308049841a01262ae804997a2012611c8049809204ee5fc813b827606565f381958302065610b819584420656272819597ce06560c0819597a2065611c819584b6065618f819584ba0656130819585c206561f081958ba606561918195827206562e9819597da065659b819597ee06560038195866a06564798195832a0c9e02f832799620c9e378832780560c9e05c8008832b2fb40cacb39032b2fdc0cac007032b05940cac195064f21f419343358d620cd63ab83358eb20cce47183318f162fba193c8f3064f22bc193c8ad064f1bcc193c589064f1dac193cb5b0e690c8e0d38323845a0c8e172832398060c8e25e832391c601da0cac5d3032b2fb40cac007032b09d40cac37f032b2fbc0cac24b032b09dc0cacb550f1504ee5fc813b97ee04ee5f6813b8c9204ee0b8813b922a04ee272813b871a04ee102813b85c204ee2bd813b83ba04ee11e813b8b1204ee298813b86fe04ee438813b8c3204ee11388aa80932fb4024c0070093012409dc13b032b0f940cac757032b1d640cacc03032b2fbc0cac539032b14dc0cac54f032b0c4c0cac393032b0654110431f97a20c7e30484e486371c3c18dccb10e21083656b820d97f2083218bcbeb062f09945ff4313896a0c4e35e83138bbe0c4e25b84ae846321cc2ef4211842208c2187ca1f04dd0c1e0ee857a83c70b5c0f1430590da1a82118c2310c31078e27281e383c61d8206bc23901ad0c0e5fc83038d02124a180c8d70d5d0bc650f82f18d8e0d2a177c9170d290b861f282e197f20b865e882e195ae15aa164c523089d03465ff80d1876a03461b880d1859e1582000cbf700031674000c00101a33ec4068cfa701a3030c068cfbf01a30b24068cfdd01a10b7e36882df8d6a1c4216cc49317cd0a2e16c8bea84d702d46014199804216c20bbc19902ed07b60f6817680f319d40bb40378a3600de1458518801b008c006cef1001b18fc006c651001b0784006ce5d001b0d4c006c287001b0a04006c253001b3a0c006c285001b3bb4006c63b001b193c006c031001b3eac006cfc3001b09b4006ce65001b39fc006c019001b3ba4006c637001b1934006c30d001b3e9c006cfbf001b3f74006c1f1001b004c006c645001b191c006c659001b0004006cbeb001b0c6c006cc05001b3e84006c051001b3eec006c1b9001b3f64006c3ad001b067c006c00d006f00dc03cce4500f30c7c03cc66d00f309ac03cd06f00f1037e5f580df8936037e1ee80df8962037e0f980df82de037e06f859885b305bc2cc40a381460b6660282d980a20b660dc82d982de0b6600d82d981720ca216acb5705ab236c212428b897a11aa09dc3e50277023409d417786fa05de0bb849e83b33a0c14540879cee021e73a808783b2021a088c11104350b2e1f782cb897e16c213ec20504fb0fbc2b7407980f209f2163c33b06b9086e3c1821a85871ccc09941998332300a0e2c1db006503265fc80c99342032650b80c994da03262bd80c9838a0322160cbf90583268428e40c98ece03262c480c8857f0eac5ff407780ee2fba15dcc03057711ac15dc4e1086d07e612d81f98a7207e660181f991c207e215bc3c10d750ad65ad824a851f0e6c2c3428b8fa60a3a011c02305150ace3e9828a84a7094c73442ab859639a2136c26d05650a4e1bd82ee84f709ec3e1428f866a1f1a145c5fb0f8d0a2619987cc850b17d43e6428186860d4207bcbe901ef03dc09a41ab81e606aa05dc0f3017509fe24a8bfe814b02945f742798bde11ba030cc9900c1081e2868bf882cf059c103422d845a2fc2106c20d17d109d61688bec80e701cc600427384ba2ffa0b2c16902c909c62428bfe84df27b43b442578552162a0f3c1e70c29091625a87b2846708ec432418983122fba09bc13717d102460488c00826304c45f44145857a0512117c8e305b108b646b82e48453131c0dc422591ae0b9210ed05b043b100c82e421b83a6086e384821b93d6162210cc3310fb1083604686f88413045c14741ff96aa1cfa0fccc0303f31b440fcc58903f30b741e241a58426069612781a5834a11da0f8c66705dd)) (q (ReplayFast.packedGroup 6 0x6e401ccbf70073072c01cc1c30073042c01cc78b0073033c01cc0b7007300e412640a997de02a614e811a80a3182c028c04900a32f44028c60900a32fbc028c29d00a30144054c3110005019e2eb806789b6019a028cbed00a32fbc028c00700a31a84028c87300a3182c028c04900a30614028c16100a32f44028c60900a30a74028c2b100a308ec028cc5d00a304fc028c0a900a3300c028c29900a304bc028c22100a3085c028c24100a3072c028c1bd00a30724028c4fd00a30de4028c3bd00a303cc028c0e300a31e2c028c1d100a30e2c028c37700a3098c028c0c700a30254028c06f00a32f9c028c05102d72fdc0b5c64902d705940b5c24b02d701ac0b5c4cd02d71a7c0b5c1bf074501ae5fc806b941e01ae1838b9a80a32fb4028c18500a3001c028c36700a30dcc028c28b00a32fe4028cc0500a31324028c05100d71a7c035c58d00d7283c035c01b00d7092c035c32900d701ac0b2412f856a04be373812f8622043e046810f97f2043e042810f97ce043e047810f97da043e003810f97ee043e08c810f8c92043e48a810f82ca05aa054c26101532fbc054c29d01532f44054c097015302a4087c5d3021f00841d140a997da02a600380a98d4202a602480a997de02a615880a982c202a65e880a991c202a609f80a9847602a643980a9841a02a60a480a98c1602a60c280a98c1202a614e80a98152043e097810f8a16085a033c07100cf098c033c067021f1aa4087c569021f2d1426740a997de02a614e80a997da02a604280a9821e02a65f380a989fa02a63d780a989b602a615a80a9889602a622280a98bae02a659580a9862202a611580a997ee02a64f68071815201c215ac3b5056b0ee408c42b197da0ac65f782b190e60ac630582b180920ac60c282b197a20ac630482b1853a0ac613082b185ca0ac647182b1834e0ac660182b185320ac627e82b1877a0ac608782b184720ac628582168533174c14cc56707450a56471829585620b92120c29d04830e640994225811a089611082258996085a106cbed041b001c348411b8212046e08d820d89fa083610b820d8ba608362c983a283a30a740e8c44b03a306740e8c38b03a30ee40e8c119037505861328bea80932ffc024c60b009104e61708139822610ca073c2e101cf0f840e8404990a601265e88049870601265f580498092039e13080e68093214c024cbd10093012409cc26108b90126130804990a601265f6804997a2012610680498f5601265f3804997de01260b08049827201263048049889601260248225834e0896601822580d208962038194841b2fb4106c139041b001c34841f597da07d600381f5811e07d604681f5810a07d20b0cbeb02c309840b0cbd102c30584106c85308b904e609c820d84c22faa09cc139041b214c106cbd108b904e6429813997a204e61c18139827208361308bea83df099c0f7cbed03df2ce40f7c43903df048c0f7c56103df040c0f7c2bf03df096c0f7c2e103df300c0f7cb55078d057e04281668273214c09ccbed02732f4409cc2e502732fbc09cc4390273012409cc13902bf2fdc0afc15f03df1eac0f7cbeb03df2f9c0f7c49d03df02140f7c1e702cf06ec0ca415f82ce057e5f6815f81ce057e09c815f97ee057e429815f97a2057e003815f85ca057e21c815f8092057e56c815f8bbe057e0af8bea83cf0afc37541bb87ae06ee079813282bf2fb40afcbef02bf21cc0afc36702bf2fe40afc8e302bf12740afc56102bf23840afcc0302bf01a40afc53902bf06540afcbe702bf1a040afc72502bf0a540afc76102bf03ac0afc5ab040104e65f6813981ce04e6429813997a204e6003813985ca04e60b3813997de04e621c8139809204e656c813997d604e60748139892e04e62b0813991c204e6601813980d204e629c81398a6e04e60ca813997ce04e63d581398c9204e60af8139837604e609c81e78dde079e0898310832b02140ca41bb97da06ee07381bb90a606ee5e881bb85ca06ee21c81bb91c206ee60181bb80d206ee00381bb91c606ee1c081bb97de06ee02481bb95b206ee2ef81bb912206ee09d81bb8e0206ee0dd81e797ce079e0af81e78272079e37781e78a9e079e08981e7812a079e10081e78ec2079e0f781e783ee079e236839a837702140cac6310ddd04ee5f6813b800e04ee08c813b8e1a04ee377813b8c9204ea0b3c85302cf2f440b3c38302c32fbc0b0c3b502c32fdc0b0c9f102c301240b0cad902c30eec0b0c3a702c30ebc0b0c11902c3153c09c40998ac202662da8098827304e40b0c13302c308140b0c50502c30f940b0c3d702c30c0c09dc63117cd04ae5f6812b88ba04ae46b812b854e04ae14c812b83ce04ae127812b805a04ae2c4812b96be04ae2e0812b838215ca024cbff00932fac024c04902570a745f7404990a601265e8804984c20892001cbff00072fdc001c31700070124001c9f100070464001c00317d504665fb811997da04660038119811e04660468119810a04665fc811997ce046656b8119933604663248119922a04662cb81198e1a04662d28119876e046634581198376046650f812a80070c7c001c4e500072fb4001cb3900070974001c26100070e9c001c3af0007001c001cbd100070f94001c2e100070f9c001c5ab00072fe4001c5d300072ddc001c0030233) (ReplayFast.packedGroup 6 0x6323800185ca0006239800183da000643e8001896a00068658001966e000621c8001a0d60006074800180d200066d68001811600065fb80019f62000627580018cfa000624b8001821a00062b080019df2000612d80018a7200062db800191ba000631d8001832a000614380018c9e00065f3800184da000601880019cca00062ce80019cfe000600c80019dd2000631b80018c9a000618680019f4e00067df80019fba000611c800189be00065fc80019fc60006000809983e2026604c80a38a9a028e30c80a3891a028e04f80a38aee028e19580a3866e028e15680a38616028e33580a3a1b6028e1f380a38982066204fc239013f36b404fc5b7013f0a1c04fc033013f0a5c04fc14b013f075c04fc4bd013f043c10b409997ee02665fc8099922a02663248099962202660b88099871a0266379809982c6026610880999156026634a8099820e19c2045cbd1011700e4045cbff011710e4045c06701172fbc045c07b0117300c045c29d01170a54045c49d01171584045c23901170c44045c37101170b84045c3e10117111c045c5d300fb01dc03ec5c500fb12f4292407b97a201ee5ff807b84c2069a037cc5d0ac1019e3058bfe80770a7401dc085007706ec318400d97d600365f6800d97de0036003800d8bbe0036439800d9dc2003601c800da19600365ff800d966e003621c800d80920036244800d81ea003614e800d9e420036835800d9d1e00365e8800d81460036054800d9df200362db800d86fe0036437800d80de0036471800d85ae003601d800d800600361da800d893a00361b3800d859a0036132800d8ac2003608d800d9fc600367ab800d9b5a00366f0800d8dde00360af800d80f60036041800d83ea00367d9800d80ce0036170800d87ce003608b800d8ba6003686d800d851a00360de800d83d6003603e800d980600360f6800d88e6003615e800d8b960036335800d801a022e1b1844680fb2fb403ecbff00fb0ed403ec86f00fb2ce403ecb3700fb136c03ec5cf00fb01c403ec371088d019e0ce8067880a019e2e58067813e019e03e8066807700e401dcbed00772ffc01dcb3900772fbc01dc29d007700ec045c3bb01170ed4045c08b01330ee404cc3a701330ad404ccbf70133153c04cc1bb0133057c04ac133012b04ec04acbe7012b081404ac2e1012b0f9404ac505012b0c1c2c4403b97da00ee037803b800e00ee2ef803b807200ee051803b815200ee437803b86fe00ee439803b97fe00ee04a803b892e00ee5fb803b89d600ee5f6803b83ea00ee471803b807200ee5ff803b967200ee59b803b887200ee5f7803b853a00ee5e8803b8ac200ee074803b84b600ee0dd803b80760266102809985c202661f28099813202de5aa80b783ba02de60180b78af602de29c80b782be2f9a04ccbf701330a7404ccbed0133162404cc3c7013314c404cc267027500ee01d844a812b238c04acbed012b2ffc04acb39012b2cdc04ac439012b2f4404ac49d012b158404ac095013304a404cc19d0133172c04ccc030133136c0384095809202565f78095887202565f6809597a20256471809597fe025624e80958ac2025616b8095966e025659c8095853a02560dd8095812a02661708099822602662e98099851a02660e58099813202de60180b784e202de35e80b7873602de25e82168133136c04cc5cf013301c43964095833a00ee099803b8b9600ee01d806780ce300a037cbed00df001c037c5df00df028c037c37f00df2fbc037c87300df2ffc037c04900df0a74037c06f012b2fdc04ac003012b07d404ac139012b025404cc08b01330e9c04cc54f02650256024809597de025614e809597da025643980958272025601c809597fe0256130809590de025600380959672025659b8095887202565e8809589d60256225809584ca025662e8095813202562b08095820602560c88095852202560e58095818e025604a80b797ce02de32480b782ca02de12580b7816e032e07180cb9806032e29b80cb8d7a032e1cd80cb842e032e22b80cb8992032e0658bf881c7096c071c5cd01c723841f840b797de02de0e180b798ba02de11d80b7835e02de0f280b7834e02de23680b7980602de29b80a480df2fb4037cbef00df001c037c5df00df21cc037c18900df0a74037c03900df2ffc037c0a300df21bc037cb3700df10e4037cbd100df0ed4037c49d00df02dc037c11b00df039c037c19d00df1114037c06f01c70264071c37301c704bc071c4fd01c70644071c1e301c70a44071c0e302c3072c0b0c1bd02c307ac0b0c39302c30be4145412f97de04be14e86ee82372ffc08dc3b5023710e408dc1e703dd02662b0809997a202662e980998132046e100811b8dea0cb205bcbef016f0a7405bcbff016f04e418840a984ba2ffa051c60b17fd01465fb805197d601460a78051828e01465f78051853a01460c4805189fa01460c88051821601462c18051839601460de8051842e014618e80a280732ffc01ccbeb0073058401ccbed0073001c01cc60b0073014401cc6a10073054401ccbed00732f4401cc543007308bc01cc2eb0073054c01cc0490073061401cc0070073182401ccbef00730a7401cc873007302a401ccc5d0073025c01cc8910073300c01cc71100731c3c01cc2990073017c01cccb100731d8401cc4fd0073))) (q (q (ReplayFast.packedGroup 6 0x401ec067007b21b401ec8d7007b014401ecbeb007b182c01ec06f007b096c01ec8ad007b01ec01ec4b5007b2ce401ecb37007b217c01ec849007b08ec01ec049007b2f4401ec03d012b300c04ac6d7012b162404ac6d3012b14dc04acb5f012b15ac04ac445012b112c04ac377012b104404ac09501332fe404cc08d013301f404cc703026502565af8095941e02561f580958b0a0256161869a80df10e4037407b80f602565f680958002025643685de80f7001c5f6406784ba2faa028cbeb00a32f44028c00100a3098411640398c1e00e62f8826a80030124000cbd100032fb4000cbef00030a74000c00100732b5c01ccac900732b4c01ccbf90073023401cc03900a30bac028c61d00a312dc028cbeb00a312d4028c6bd00a3001c028c5df00a309a4028c86f049d00e6000803995ae00e65fc803987ca00e6046803997de00e601c805197fe014614e8051874e01461d780518a9e04ca01cc00100732b5c01ccbf90073190c01cc00100732fbc01cc29d007300e4028c4b500a3145430e4039800200e65ff803982ae00e65698039959200e65e8803997da00e62f88039980600e647080398d2200e62ef803996ee14ba000c04900032f44000cbed00032ffc000c0010073054c01cc2eb0073053401cc54300732fac01cc0070073019c01cc03900a30ed4028c3b900a310a4028cbf700a31b0c028c06300a31634028c55900a32384028c3cd00a3033404a403980ce00e65f68039800200e60a68039800e00e65f5803997a200e62a1803985d600e60a98039807201465ff805188720146024805180a201ee5fb807b863601ee03d8099896a026647080999806026604a8099890e03ea04acbef012b2fdc04ac153012b2fb404ac007012b0c6c04ac6d1012b0a7404ac07d012b2fe404ac99b012b043c04ac221012b085c04ac4bd073501ee5f6807b800e01ee44885de80a3019c028c00100a32fac028cbd100a3150c028c14f00a3051c028cc4d00a308bc028c2eb00a300e4028cbff00a310e4028c04900a32fbc028c49d00a31584028c8e100a3300c028c27100a3014403dc4b500f5022e5f7808b853a022e2b3808b8b62022e264808b8736022e0aa822080f70c7403dc29d00f7187c03dc37100f7113c03dc5c500f7149403dc4bd00f7037c147405180ce0146000805197da01465e880518a86014601c8051887201465f5805191c20146601805184e201460038051845e01465f78051853a01462ef805190e601460288069830601a60bd80a480a30004028c14d00a3054c028cbed00a3001c028cbd100a3150c028c06700a300e4028c43900a32ffc028cbeb00a31274028c89100a31c44028c70f00a332c4028c05f00a308bc028c04900a321cc028c18900a33134028c8e100a3300c028c31d00a31584028c14f00a3051c028c2eb00a31634028c18d00a30144034c5b500d30dc422740678c162ffa000cbeb00030124000cbef00030a74000c06700032fb4000c03900032ffc000cb3900030004034c3bb00d30ed4034c3b900d30e9c034c3af00d30ad4034c00300d3153c006cbf7001b0a74006c03b001b06ec04a400197fe000662e800180ce000603d800197ee00062758001809200065f78001853a000600180018002003672e800d807200365f6800d801a01a643e806997fe01a659c8069966e01a621c806981d201a62b08069824601a612d806984c201a601e80699eae01a6601806983da01a6034808b8a6e022e29c808b8c62022e6f0808b97ee022e5f3808b97de022e25a808b8476022e03e808b97f2022e48a808b9fc6022e790808b9d1e022e244808b8046022e5f6808b9dc2022e778808b9df2022e31f808b8ca2022e0f0808b81ea022e346808b9b5a022e2db808b850e022e140808b84a6022e741808b850a022e776808b8c76022e327808b8062022e2ce808b966e022e324808b9f62022e300808b8caa022e323808b8cfa022e239808b90fa022e865808b9672022e21c808b853a022e835808b84da022e732808b9cfe022e00c808b9dd2022e31b808b8c9a022e186808b9f4e022e7df808b9fba022e0f8808b9656022e04f808b871a022e2bb808b8656022e19b808b855a022e03a808b8116026618580998cd6026686d809987ce026626080998ace16c2045c48d01170364045c6190117089c3a5407d853a089203dc00100f708ec03dc06700f700e403dcbed00f7003403dc87d00f72ffc03dcb3900f72cdc03dc43900f7127403dc56100f7048c03dc03d00f7300c03dcbef00f70a7403dc31100f70dc403dc2e100f70f8403dc44700f7174c03dc5cb00f900f612d803d97a200f6470803d854a00f6456803d8da200f62c4803d83fa00f6071803d8ad6112a000c04900032fbc000c29d0003019c000cbff00032f44000c07b0003300c000c2950003000401ec3bb007b0ed401ec3a7007b0ebc01ec2b5007b000c01ec54f007b06ec01ec133007b0e2c01ec03d01cd0006024800197de000614e800197da000601c800197fe0006033800197a20006006800180f60006601800184c200067ab80019e42000674780018912000601180019dc2000677880019cba000607a80018d1a00066f08001824a000612980019d06000614280019dda000632080018ca200060f08001870200063c080018ede000630080018caa) (ReplayFast.packedGroup 6 0x1f629b807d80fa022e5fb808b811602360c0808d80ba0236050808d811a0266042807a811b02e4046c4410649022e5fc808b80fa022e5fb808b97da022e5ff808b97a2022e000808b8006022e21f808b97d6022e037808b84ba022e0a9808b85ce022e04b808b9806022e29c808b8a6e022e1c0808b90be022e358808b91be022e46e808b84ca022e62e808b800e022e12d808b942e022e56b808b801a022e5f7808b9672022e59b808b8092022e5f3808b8192022e4f2808b813e022e080808b86fe022e160824a80fb2fb403ecbff00fb2f4403ec00100fb000c03ec43f00fb2fac03ec06f00fb054c03ec2e700fb025c03ecc0300fb14dc03ec26500fb001c03eca1700fb08bc03ec2eb00fb003403ecb3900fb10e403ec04900fb27bc03ec6c300fb05d403ec76700fb313403ec1cf00fb022c3de406d90de01b63cf85de80770a7401dc08d007712dc01d404597de01160c180458cee019a01dc6bd00f9000e5f580038002000e001803b97fe00ee130803b807e00ee2f78c028037189400dc6270b49000e024800397a2000e5f5800397da000e0008003801a000e5f780038f06000e11b8003800e000e5ff80038872000e1308003807e000e60180038006006e00d803b807601161da82708077023401dc29d00772fb401dc31300f9006e024801b801a006e5f7801b853a006e5f6801b8002006e5f5801b97fe006e130801b84ba006e01f801b9806006e62e801b8872006e001801b857e006e5e8801b8f06006e1c0801b90be006e358801b91c6006e46e801b91be006e132801b846e006e003801b9672006e59b801b97f2006e56b801b9342006e50b801b876a006e022801b80de006e138801b84b6006e04c801b93ca006e04f801b86fe006e2ef801b8496006e439801b9122006e034801b8312006e0e9801b80be006e0dc801b803600ee042803b8b0a00ee08083ea80370a7400dcbed0037085c00dc221003701ec00dc03b003706f400dc0b9003715cc00dc32500370ca400dc5d3003701b400dc01b014713fc051c37301a9027e5fc809f9342027e5f6809f800e027e43e809f813e028e04780a3810a028e2d280a397ce028e31380a383a6028e08880a38dae0b0204fc4b5013f2fb404fc007013f1e0c04fc045013f08dc04fc29d013f085c04fc07b013f132404fc573013f027c051cbe7014715ec051c1dd014708f4051c58901471d2c051c64b0451027e04f80a38c56028e31485a4813f017404fcbed013f001c04fc749013f18c404fc005013f086c04fc74b013f050404fc0ff013f091404fc65d013f16043db4099800202665fc809995ae02663c1809997da02660038099801a02665f78099853a026659c809997a202663b3809981920266002809997ce065204ac217012b12f4147404597f201164f7804582ea011638480458ece01164a681b680070124001c00d00072fbc001c29d00072fb4001c00100072fac001cbff00070984001c03f0007300c001c78300072f44001c6b10007238c001c265000708dc001c00700072ce4001cbf70007000c022c9a7008b27bc022c6c3008b1d9c022c2e3008b1874022c005008b2834022cbe7008b29b4022c0c7008b02fc022c631008b155c022c1cf008b01142b9408982a60226173875880f70a743b14067896a177a006cbff001b2fac006c261001900f625a82d0801b0004006cbd10eb500065e8800180020036006803d91ae150a006cbff001b0004006cbed001b001c006c00d060900ee154803b842e00ee26480da801b00345f5403980761ca2006cbed001b2ce4006c007001b0004006c00d00732d7401ccb5f007300e401ec5df007b097401ec72b007b235c01ec589007b00b438f4039800200e64368bec801b0004006cbd1001b0974006c261001b08b4006c759001b2c8c006cbed001b00e4006c3b9001b0ed4006cc8f001b0eec006c007001b0004006c2d1001b21b4006c8d7001b0b84006cb39001b2cdc006c03d001b0464006cbf7001b0ebc006c3a7001b2f44006c00d00cf1704033c6a500cf050c033c5d100cf04cc033c13700cf0aa4033c57300cf0704033c58900cf00b4033c70d00cf093c033c64900cf0a7c033cbe700cf02fc1ff400d82320032028c25b00a314ec028c8ad00a31b6c1e3403d807a01465f68051800e01461828000807b2fb401ec001007b300c01ecb57007b0b8401ec8db007b00e401ec3b9007b0ed401ec3bb007b046401ec3af007b0e9c01ecc8f007b2f4401ecb37007b2ce401ec03d00a321f4028cbeb00a30144033c4db00cf15b4033c56900cf2b24033c40300cf1124033c26100cf1d64033c29f00cf1c8c006c54f001b003439440518286014614e80518a9e04ca01ecbed007b000401ec00705a100e601e803995ae00e65fc80398c8600e6000803991ae00e656b803997f200e65698039959200e61ec8039809200e65e8803997da00e60ab80398be200e601c80519806014611d805196ae01462b6805185a201463cf8051828601460448be6807b000401ecbed007b00f4028c05100cf21b43504051800e2fb201ec60b007b2fac01ec001007b2f4401ecbed007b2ce401ec067007b235c01ec86d007b01bc01ec25b007b22b401ec03d00a30aa4028c29d00a3014403dcb5f0b1101465f680518ae601462e080518382162201ecbed007b)) (q (ReplayFast.packedGroup 6 0x2660f68099811a02665f3809981ba02663248099811e02663868099826602662c480998862026633c81fe811b0a74046c08502cd022e1368de080fb11cc03ec3b500fb2fdc03ec3a700fb0ee403ecbeb00fb097403ecef900fb098403ece5d00fb000403ec0f100fb2fe403ec23900fb000c03ecbef00fb0a7403ecbed00fb432c03ecb3900fb2cdc03ec43900fb001c03ecee100fb436c03ed06b00fb12d403ec87d00fb014403ec78100fb1dbc03ecde100fb012403ec17700fb238403ec07d01170014045c1ff01170654045c3d901172b34045c67901172f9c045c6cf01172454045c649011708ac045c06d011707ec345407d874e022a024c4b500933d5c024cf2100932fbc024c48900933a3c024c02300933bc4024c63f00931944024c1e1009303d4024c68d009336b4024c5b700930a1c024c2810093094c024ce8300930a14024ceed009318ec024c64f009300c4024cbf700931674024cfb10093004c024c6550093191c024cfab00931964024cbf9009308e4024c29d0093012403ec58f00fb391403ece4300fb052c03ec71d00fb056c03ec1a100fb1f3c03ec4bd00fb2b3403ec54100fb1cec04a40518472014614e80518bca014630f80518a0e01465f68051800e0146171805180c60146387805197ce01460dc80518dba014600b805180aa01460a28051897a014601b805186ea05ba024c4b500933d5c024c02300933bc4024c63f00931944024c1e100933f8c024cbf9009308e4024c2e500930e04024c8dd0093237c024c78100933784024c1a300933914024ce430093052c024c71d00931f3c024c4bd009311b4024cacd00931504024c20300931b3c177403b8d02037200dd05b0037417400dca450037291c1e3400d96720036436805080072fac001c26500072fac001c00d00073974001cbed0007001c001c001000703c4001cfe300072fe4001c2390007436c001d0ad00070974001c26100070c14001c08900073d5c001cb3700072ce4001c8d7000721b4001c27500071d64001d0cb000720a4001ce8f00070124001c01b000701f4001cc03000701e4001c66b000700ec001c06f0007096c001c8ad0007026c001c00305a900ee77c803b9dc200ee6d6803b8b6e00ee1a9803b808200ee129803b856600ee778803b8c7e00ee244803b9d0600ee142803b9dda00ee31d803b86ae00ee0f0803b802600ee1ac803b8c8e00ee6f0803b81ea00ee143803b84da00ee732803b9cfe00ee00c803b9dd200ee31b803b86aa00ee018803b9f5600ee32c803b97da00ee436803b800e00ee1d3803b875e00ee10e803b8076022e2c4808b8946022e389804c80770a7401dcde100773b8401dd06b00772fb401dc005007700ec045c195011711dc045cbe7011701b4109407d853a01f65f6807d91ae01f6024807d800e01f601e807d90da01f6000807d81e201f65fc807d847201f603e808b8d06022e507808b87b2022e1f9808b8cf2022e06b808b843e022e101808b97ce022e1bb808b97ee022e0e6808b922a022e34e808b83be235203ecbed00fb235c03ec04900fb21b403ecb3900fb162403ec72b00fb00b403ec14100fb065c03ec56b00fb013403ec05100dd01365f6804d800e01361dc804d874e01361da804d97ee0136386804d8c9201365f3804d810a00e201dc6830077036401dcacd00770d3401dc71d0065006e46b801b8092006e3b7801b8f02006e436801b9672006e59b801b8b82006e352801b8286006e01d801b823e006e0ac801b8136006e119801b84b6006e433801b80de006e20d801b80360912024c86d00932ce4024cb5d00932d7c024c589009300b4026403b8ede00ee3c0803b90da00ee46b803b967200ee59b803b8b8200ee352803b828600ee08f803b82b200ee119803b90ce00ee20d803b848a00ee00d803b80de00ee12d803b80a200ee2de803b915a00ee341803b8de600ee0cb803b8cf200ee107822a80370ee400dc3b500372fdc00dc9150037192400dc70d0037162400dc6d700371a0c00dcc070037065c00dc995003724a4345400d84c208b2001c12711a900065ff800197d60006132800197a20006006800197d6000600180018002006e01d801b8036012611b804997da01260c280498c3a012603e80498bfe1a7a00dcbeb0037098400dcbed00372f4400dc0490037003400dcbeb0037000c00dc00700371a8400dc03b003708dc00dc1850037187400dc6910037000400dc6b10037238c00dc07d00371a7c00dcb9b0037186c00dc5d3003722e400dcbf900372fbc00dc9a10037224400dc01b01170c6c5fb407d97da01f6003807d941a01f650a807d827e0b4a00dc49d00371ac400dcbed0037001c00dc2370037025c00dc8910037074c00dc05f0037006c03ec1b900fb2f9c03ec0cf00fb021403ec2fd00f500ee5e8803b854600ee14e803b8eb22fba006c7830001000e000800380060036221800d97a20036001800d85d60036024800d801a00ee5f7803b80fa00ee0a9803b97fe00ee045803b97d600ee037803b8076023629b808d9806023617380968117000c045c43f000101f6001807d800201f6221807d97fe01f65e8807d800201f6001807d97f201f621f807d97d601f6037807d85d601f60a9807d809201f6006807d97de01f614e807d85ce01f662e807d870201f604b807d9806) (ReplayFast.packedGroup 6 0x1361da804d97ee01361d3804d877201365fc804d97da0136259804d806e013615c804d8d6201361bb804d88620136046804d809a02765f3809d8de2027636d809d9136027648a809d85e20276115809d878e0276345809d80d60276105819681372fbc04dc4fd013709e404dc78b01370c2404dc3e1013714b404dc0c707250266000809986e202662b080998702026611c8099813a02663a78099831609fa03ec8e100fb066c1e34077908601de46e82e48037006c03bc00100ef2fac03bc0f100ef2fe403bc23900ef2fb403bcb3900ef2cdc03bc43900ef001c03bc00300ef2fbc03bc25d00ef098403bc05100ef158403bc25b00ef01dc03ecc0300fb066c03ec09700fb069c03ec8e100fb162403ec3c700fb054c03ec82900fb20ac03ec8ad00fb05a403ec26700fb023403ec0dd00fb21bc03ecbf700fb0dc403ec3c900fb111c03ec4d500e101de0288077800201de11c80778a7201de03b807d97ee01f606b807d84fe01f60c583c880ef2fe403bcbed00ef001c03bc03b00ef023403bc15300ef150c03bc38300ef0c6c03bc89100ef20a42ef405197f2014614e805197da01460038051877201461d38051875e01461da80518a9e01465fb8051807601460428051811a0146098805182a601463188051800a1d9a01dcbe700771eac01d401b9cba006e000801b97d6006e11c801b81e2006e5f6801ba196006e59c801b966e006e21c801b8006006e5f7801ba1b6006e835801b84c2006e00d805182a601466268051812e0146601805188e6014602880778ac201de29b8077813201de06b807785d20f22028c3b900a30ed4028cbf700931b0c028401b97d6006e12e801b84c2006e72e801b8002006e11c801b81e2006e5f6801ba196006e59c801b966e006e21c801b8006006e86d801ba0d6006e03e801b8ac2006e12d801b80ee006e601801b80f2006e470801b8cd6006e00d80498092026e1b8809b8622026e068809b8792026e223809b87c2026e12f809b89aa102a024cf5700933c84024cee100932fbc024c48900933a3c024c02300933bc4024cef9009318fc024c65100930784024c0f500931a34024cdad009316dc024c28700930a04024c25300933a0c024c28500933bb4024c63b0093193c024c03100933eac024cbed00933784024c26d00933994024ce7f00930064024cee9009318dc024c64d00930c34024cfa700933f14024c01300931954024c64700931964024cfe300932fe4024c00700930004024d0ad00933ec4024c0490137177c04dc86f0137084c04dc1a5013711dc04dc1e901371c742c7404991c2012604b80499df201260008049a15a0126024809b854a075203bc56100ef000403bc23900ef03c403bcbef00ef0a7403bd0cb00ef41ac03bc47300ef14dc03bc27f00ef026403bc5b900ef172403bc5cd00ef173c03bc52100ef112c03bc4bd00ef0f8403b409984c202667ab80999e420266770809997de026624480999d1e026601180999de2026612e80999df2026631f80998ca202660f080998026026632a80998c8e026607a80998d1a02666d680998b6e026614380998502026612980999d06026614280999dda026631d80998c9e026601880999f56026632c80999fc602665fc8099800202660f6809982ee026633580998132026e1bf809b8116026e08e805881332fdc04ccf5701333c8404ccbef0133122404cce8f0133008c04ccef1013318fc04cc6510133078404cc0130133195404cc647013303d404cc68d013336b404cc5b701330a1c04cc2810133094c04cce8301330a1404cceed013318ec04cc64f013300c404ccfab0133196404ccfe301332fe404cc001013308e404cc29d01332fb404cc007013312d404cc0950133021404ccbe70133192404cc04901331ac404cc31b01330b7c04cc89f0133016404cce4501330c3404cce4d015501263c080498ede01266f0804880fb2fac03ec26100fb3d5c03ec00300fb3c8403ecee100fb2fbc03ec48900fb3a3c03ec02300fb3bc403ec25d00fb3be403ec63f00fb194403ec1e100fb004c03ec65500fb191c03ece5d00fb03d403ec68d00fb36b403ec5b700fb0a1c03ec28100fb094c03ece8300fb0a1403eceed00fb18ec03ec64f00fb00c403ecfab00fb196403ec00100fb03c403ecbf900fb2fb403ed0cb00fb2ce403ecb3700fb001c03ed0db00fb41ac03ed0ad00fb0ee403ec3a700fb0ebc03ec3b500fb2fdc03ecfb100fb167403ec07d0133300c04cc0790133087404cc66b0133378404cc08d01332f9c04cc649013301b404cc70d0133084c04cc589013311dc04cc1ff0133163c04ccacd0e3901f61da807d97ee01f6001807d97de01f61d3807d875e01f62a7807d877201f65f5807d84c201f67ab807d9e4201f6770807d891201f6747807d804601f6778807d84ba01f677c807d8c7e01f6328807d83c201f6009807d8caa01f6323807d9cba01f607a807d8d1a01f66d6807d8b6e01f6143807d850201f6129807d9d0601f6142807d9dda01f631d807d8c9e01f6018807d9f5601f632c807d800201f6078807d9fc601f65fc807d847201f614e807d97da01f6865807d967201f6003807da1b601f6835807d88e601f603e809986fe026604580999cca026673f80998032026677480998c6e02663268099861a026602c80998cd6)))) (q (q (q (ReplayFast.packedGroup 6 0x20c025c01900973ba4025c63700970d54025c03100973eac025c65900970d34025c0330097390c025c19f0095025643680959df202567f180958472025674780959e3e0256352809588ce02563278095805a025601880958af602567d5809586ee025632c8095859e02561a68095815e025605981c480fb2fb403ec00700fb09d403ec86d00fb2fac03ec0f100fb3f8c03ec23900fb397403ed06b00fb2f9c03ec24500fb021403ec7b700fb152c03ec08b00fb3c7c03ec6a500fb119c03ec11f00fb378403ec07d012b3ec404ac0d1012b017404ac1930371022e14e809480933a3c024ce5d00932f1c024cc0300932fb4024cbeb00930434024c5b7009336b4024c35300930104024c25300930acc024cef10093004c024cef9009318fc024c3590093235c024cb6f00932e04024cb7f00932ce4024cb3700930004024c0f100933f8c024cbf9009308e4024c007009311cc024d06b00930ee4024c3a700930ebc024c3b500930384024cbf700933ec4024c2870093022c024cde10093012404dc26d0137192404dc2e30137399404dc70d0137241404dce850137162404dcf5701370a1404dc0d90137191c04dceed013718ec04dc3570137078404dc67d01370d3404dc0330137052c04dc71d013712f404dc96501371b3c2bd404997ce01265f5804981e201265f6804981360126024809d82a6023204dc86d01371a9404dc4670137050c04dc11f0137091404dc02d01371edc04dc5ad013715f4253408b8ca6022e3c0870880fb3b8403ece8f00fb16dc03ec35300fb010403ec25300fb0acc03ecef100fb004c03ecef900fb18fc03ec35900fb0a1c03ec26d00fb399403ece8500fb0a1403eceed00fb18ec03ec35700fb002c03ec64f00fb09ec03ec67d00fb00c403ec21500fb0d3403ec8ad00fb0a5c03ec6d100fb0c64337402d90da00b60ef802d848600b62c4802d805a093a008c02300233bc4008c2ab00233a0c008c28500233bb4008c64100231944008c1e10023004c008c6550023191c008c0f500231a34008c28700230a04008ce4d00233994008ce7f00230064008cee9002318f4008c64f002300c4008cfab00231964008c473002341ac008c033002315dc008c32b0023169c008c64d00230c34008cfa700233f14008c07500230ab4008c33700230bdc008cef90023004403ec259028901361e4804d85d218e200dc133003704c400dc3d70c61000e001801b81d22faa001cbeb00070984001c0030037006c026cbed009b001c026c691009b1a84026cbeb009b013403ec00100fb03c403ecbf900fb157c03ec23900fb2fbc03ec08b00fb0e1c03ec82900fb10ac03ecbe700fb0e0c03ec2e500fb287c03ec09b00fb023403ecc0300fb099c03ecbb100fb097403e408b8006022e00d808b97da022e003808b8d22022e350808b97d6022e026808b8002022e078808b97f2022e2af808b8ba6022e11c808b97de022e14e808b90e6022e25a808b81160276601809d96aa02765a9809d813a02865f380a18c32028613480a1812a028604780a1813e028606b80a186e202861ec80a183e602861f480a1851a02860858444813f2f9c04fcbf7013f245404fc649013f0edc04fc13d013f14c404fc70d013f0bc42c4409d8abe02765aa809d853a0276042809d802e02761ec809d8d3e02761f4809d943e027609f809d812e0276125809d82a60276133803881173d5c045c0030117006c045cbed0117001c045c69101171a84045cbeb01170134045c001011703c4045cbf90117157c045c5d3011708e4045cbef011721cc045c4b501170274045cbf70117022c04fcb55013f2ecc04fc543013f04fc04fc531013f026c04fcbe7013f192404fc2f10c41026e14e809b87e6026e046809b87d21dd2045cbed01170004045c0030117006c045c00701171a44045c4b501172fbc045c6a1011721cc045cbeb011703c4045cbf90117157c045c5d301170274045c23901170a74045c5e501170134045c08b01372f9c04dc0850137015404dc3f30137161c04dc09b013f0fa404fc22f013f09dc099409d847202765f7809d853a027606b809d879202761ec809d897a027626c809d87d202761cd809d812a02763b98310811707b4045ce5d011711cc045ce8f0117006c045c00101172fac045c0f101172fe4045cfe30117000c045cbef01171224045c0f501173c84045d0db011741ac045cfb101172fdc045cee10117004c045c02301173bc4045c6550117191c045cdad01171a34045c25d01173be4045c5b7011704fc045c63f01170a1c045c65101170a04045c08b013b078404ec253013b399404ec67d013b3a0c04ece7f013b0a1404ec019013b3bb404ecee9013b18ec04ec637013b193c04ec64d013b00c404ec30d013b027404fc9ed013f01642fb409d97ee0276178809d80b217da026cbed009b0004026c0f1009b2fe4026c55f009b174c026c239009b2fbc026c29d009b0524026c873009b0ee4026c3a7009b0ebc026c3b5009b153c026c291009b0a34026c8e3009b08bc026c1c3009b013404ecc03013b2d5404ecb53013b098404ecbf7013b0a7404ec4b5013b2fb404ec007013b0b9404ec829013b023404ecbe7013b245404ec649013b0bc404ec619013b1c3404ec269013b04b404ec095013b092c04ec1f3013b06c404ec6cf0d15) (ReplayFast.packedGroup 6 0x7e095801f91ae006640c86a48023000c008c3e70023180c008cbed00230aa4008c4c100232084008c5b10023159c08a400d80060036154800d887200361f3800d80020036301800d898200362d8800d8ace00365f7800d97da0036440800d971a00365c5800d96f6003659c800d966e003625a800d97d6003624b800d847200361e1800d802e0036086800d842e00361bb800d97ce00362c2800d80da0036190800d8b82003601681148007000c006c60b17fd000e001800d97d6003624b8bfe80072ffc001c003001b03a45f5400397da000e0068003800e000e00180118022006635080198032007e5f7801f90e6007e348801f896a007e5f5801f870e007e5f3801f978e007e601801f8002007e418801f810a007e078801f8472007e14e801f97f2007e01c801f84c6007e187801f943e007e5fb801f84aa007e1b8801f81ae007e02e801f8ba6007e01b801f83ee007e0dc801f851a007e02d801f81e6007e075801f88f2007e089801e8073000401ccbed0073001c01cc00d0073000c01cc01100732fac01cc0f100732fe401cc23900730e1c01ccbe70073021401cc691007320bc01cc8310073006401ccbef007312d401ccbc70073300c01cc051007304fc01cc0390087010c024cbf700930dc4024c05d009300dc024c1b900930c94024c05b0093024c024c479009302fc024c55700930ffc024cc4d089d010e5f68043800e010e10380438b12010e12580438a62010e387804384ce027201cc085007320c401ccbed0073001c01cc0010073158401cc043007314e401cc0410073081401cca0f007300e4024cbf700931624024c153009314c4387401997da00660068019800e006600180198022006643686a080232f1c008cc03002310e4008c01100330064024c561009314e4024cbef00932e04024cb7f00932fb4024cb390093001c024c0010093010c024c5df00930124025cbf900972fac025c23900970984025c04100972fdc025c03b00970234025c15300970c6c025c89100971b5c025c6d300971624025c6af0097210c025c851009720ac072404987ca01261b58049898a0b22021c561008714e4021cbed0087001c021c001008720bc021c7ab008720a4021cbeb00872f9c021c0f1008708e4021c26100872fe4021c04100872fdc021c5ad00870234021c15300870c6c021c6af00871b5c021c6d300871624021c8dd00870fac021c65300ad010613f8041989a013200ccbed00332ce400c4023830e008a005c01300173c84005c64500172fbc005c0f500171a34005c28700170a04005c25300170acc005cef1001718fc005c6510017002c020c1e1008319f4020c26d00833994020ce8500830a14020ceed008318ec020c64f008300c4020c59d0b1d008e25d80ac80332fbc00cc0010033014400cc0f117d500465b7801197da004659c8011887200460038011978e0046601801180020046436801191ae004616880118f5600464148011904200465f5801197ce0046352801181e20046130801180a2004618080118ac200460a980118a720232006c00d002309945f5400d800600365e3800da1b60036865800d800200360bb800d98060036770800d97da00366d6800d800e00365f5800d9cba003600680118d2200463508011830a0046011801197de004679080118b6e00466f0801184c200467ab801181ea00463468011850e0046140801184e6004677c80118912004607880119fc600465fc80119d1e00462398011a0d600465f68011802200663d78018802308e4008c29d00231794008c4890023141c008ce8f00232f9c008c08500230154008c0170023161c008c037002312f4008c1bd00230dd4008c1db00230984008cf570021008e4368bec801b0004006cbeb001b03c4006cfe3001b2fe4006ce5d001b36b4006ce8f001b2f1c006cc03001b11cc006cee1001b41ac006cbed001b2cdc006c10d001b3be4006c5b7001b0d4c006c00d00472fbc011cf21004703d4011c48900470a1c011c28100471c84011cf570047378400cc02300333bc400cc63f0033194400cc25300333a0c00cc28500333bb400cc63b0033193c00cc27b0033004c00cc6450033002c00cc03100333eac00cc659003309b400cce65003339fc00cc01900833ba4020c63700831934020c30d00833e9c020c0c300833f14020c07500831234020c2ad00831c74021403d853a00f611c803d980600f6042803d830200f602a803d802e00f6045803d806e00f625e803d8a6e00f615d803d884e1582006cdad001b2f1c006cc03001b2fb4006cbeb001b0434006c5b7001b0d4c006cb6f001b2e04006cb7f001b2ce4006cb37001b10e4006c001001b03c4006cbf9001b3974006c007001b11cc006cee1001b21b4006c03d001b235c006c275001b0104006c049001b1c84006c06f001b3d5c006c25b001b14dc006c00d009716f4025c8ad00970a94025c49900970364025c10500970a1c025c07d00973784025cbed009721b4025c25b009722b4025c6dd00973a3c025c25300970acc025cef10097004c025cef9009718fc025c3590097191c025c2390097141c025c0f100973f8c025c473009741ac025c26d00973994025ce8500970a14025ceed009718ec025c35700970784025c09500970a74025c4890097187c025c1450097022c025ce7f0097)) (q (ReplayFast.packedGroup 6 0xe6003803987ce00e630180398072010601d804197ee01061da804187f6012a01cc027007300e4020c8e10a85009e5f68027801a009e00380278d22009e60180278006009e000802797da009e00880278a1e009e2bc802797f2009e0068027800e009e26b80278c06009e0138041807600de5fb8037876a00de0208560804f2fac013cc03004f2fb4013c50f004f000c013c3e7004f0034013c007004f009c01bc0370087164c021c0390087054c021c151008708bc021c54300871d64021c061008705f4021c029008706e4021c05f0087177c021c8910e2100e60018039971a00e65f68039804e00e60088039800200e628780398af200e65fc803995ca00e60068039800e00e626b803987ce00e63018039862200e65fb8039805a00e613a8bee806f135c01bc603006f16c401bc567006f0b445f7402f8982000a013c2a9000500465f68011801a00460018011800e004626b801187ce004630180118552004626080118332004600880278476009e11f838080230004008c0030023180c008cbed00230034008c0070023135c008c2a900230f9c008c4c100230664008c5b1002318e4008cbf700232fac008c4970023005c008c52100232f9c008c04900230b8c008cc0300230ee4008c5b30ac100365f5800d8022003600680278476009e12381a6801b0034013cbed004f001c013c003004f009c017c529005f166c017c011005f010c017c001005f00e4017cbeb005f125c017c7ab005f2f9c017c7ad005f1e74017c3e7005f180c017c579005f18cc017c521005f2fe4017cbf7005f1354017c30f005f00bc01bc047006f238401bc13f006f150c01bc071006f0b1401bc3a7006d00be5f6802f800600be000802f97d600be24b802f801a00be301802f804e00be2cd802f8a4200be293802f8b2200be294802f802200be003802f808600be1f3802f8baa00be235802f860a00be470802f805e01362a1804d874e1dda013cbeb004f08e401340378a9e006a013c039004f0004013c003004f0f9c013cbed004f2fac013c497004f010c013c037004f2fe4013cae5004f0044013c007004f1eac013cbe7004f0034013c603004f009c026c8e1009b150c026c311009b2fdc026c047009b2fb4026cbf9009b0c3c026c543009b0f9c026c103009b00b4026c01b009b2df4026c54f009b0ebc026c561009b112c026c25b009b04fc05340278022009e013804d82a601360a8809680230044601402797da009e00180278c06009e1f38027801a009e0218027800e009e0268027895a009e25c8026808f0c145f7402797da009e00080278006009e1f380278072009e5f58027892e009e0218027801a009e3d5802797ce009e30180278a0e009e0038027896a009e08180278036009e0238027860a009e5f780278356009e05d8027818e009e3778027804e014603f81b8809b16c4026c567009b0c145f7401197da00460038011808600460008011807200465f580118f5600465f38011801a004625a80118006004630180118982004611c8011810a0046241801184460046008804d8a4e0136350804d873612ba021c2a9000500e601c804384ca2faa01cc0390087000c021c00100871304021c2a900870034021c4b500870f9c021c60300872fb4021c00700872fac021c497008708e4021c0f100870dbc021c3c30087005c021c20300872fe4021c37700872f9c021c79f00870124021c52700871a84021c043009b027c026c269009b065c03540498c0601260cc80498e421d5a01cc039009309945f54039980600e60018039800200e62608039855200e60068039896a00e61f380398c0600e65f68039800e00e65f58039892e00e611c803986de00e61e18039802e00e624180398a4200e65fb803997ce00e602180398a4e00e62d880398b6600e60bc803880872fac021c23900871304021c39d00870c145f740398b6200e60cc8039840200e61dc82e2801b000c006c3e7001b2fb4006c439001b2e2c006cb8d001b21f4006c00d0073300c01cc03900872fac021c49700870124021c043009b2fdc025c3110097054c3ab404984c22faa021c0010087000c021cbed00872fac021c60300870124021c03700872fe4021c7ab00872f9c021c043009700b4025c1530ead012615380498542010e5f7804391b6010e05a804390321c8a01cc00300732e3401ccb8b0073000401ccbeb0033130400cc2a90033180c00cc497003308e400cc0f100330dbc00cc3c30033005c00cc20300332fe400ccbf700330ddc16c400d88720036001800d87ce0036000800d8c060036006801997d6006624b8019806e00665fc8019803200e65fb8039876a00e61668039862200e60a98098806f08e42bc4019801a00665f58019892e00661308019800600665f6801997d600663018019821a006621c801981d2006600f80198f5600665f3801990fa00664408019971a00665c5801996f6006659c801980ee006600c80378ace00de1658037805a00de0a98037870600de2a18037863600de4288037904a00de46f80378b1200de36b80e4805b0f9c016c103005b006c016c1ab005b02ec016c081005b031c016c917005b1b9c0bf401b826a006e60d801a80332fbc00cc8d70033006422e401f97da007e3ce801f90fa007e5c5801f96f6007e59c801f966e007e150801f97de) (ReplayFast.packedGroup 6 0x7600e8025859a1ac200ecbed003b061400ec001003b130400ec497003b148400ec2a9003b001c00ec8e3003b0c8400ec8d7003b238400ecbef003b300c00ec1c3003b11ac00ec527003b0c5400ec1e7003b1374350401b8c721d7200cc0010033130400cc51900330ddc00cc52100330aa400cc01700332f9c00cc00300331e0c00ccbed0033001c00ccbd3003310e400ccb8b00332e3400cc43d0033158400cc7210033031400cc6b100331d6c00cc8e300330c8400ccbef0033011400cc2cb0033085c00cc39d003311b400ccbf90033023c302401397da004e26b801391c6004e190801383ce004e46b80138b62004e1f6801384620a42007c00f0027000c009cbed0027001c009c00100272ffc008cbeb0023125c008c78300232f4c008c0bd00232fe4008ca1700230304008c55f00230f64008c63900232fdc008c9ef00230c3c008c1750023073c3b3400f97fe003e305800f97fe003e000800f97d6003e24b800f801e00465fc801186d60efa007cbeb001f0024007c00d001f2fdc007cbff001f0004007c497001f10e4007c0d1001f05ec007cbff001f0004007c497001f10e4007c003001f1e0c007cbd3001f0b34007c3b5001f0344007c371001f0f24007c6b1001f1d6c007c03f001f1584007c0af001f02c4007c8e3001f2fbc007cc03001f1714007c07b001f070c007c5b3001f0824228400d97da00365ff800d8002003624b800d8006003650b800d9672003621c800d8f060036003800d97a600364f7800d82ea003618d800d85c600361c8800d8ece0036093800d97ce003616e800d839e003601e85c08013000c004c78300132f4c004c2a300130a74004c6b10013235c5f7400397fe000e001800981d22faa001c0110007000c004c00d00132e0c004cbc70013180c004cbed0013001c004c009001f003c009c52900271644009c6a10027004c00cc15300330f2c00cc86d00330cc427f401397da004e00c80138006004e00680139706004e0078013870e004e5f38013800e004e35080138a52004e0088013978e004e601801387ce004e009801b88f6006e3bb801b8c62006e436855080272fb4009c0190027000c009c00d00272e0c009c00f00270e1c009cbe70027001c009c6a1002714a4009c01100270f9c009c3a7002721b4009cbef0027153c00d400f8012003e11d800f8032003e5f6800f800e003e008800f801a003e5e3800f9806003e001800f9706003e1f3800f8c06003e5f5800f848e003e124800f846a003e009800f8b26003e00e800f82a6003e0a3800f8796003e0e3800f8602003e030800f881a003e5f7800f80a6003e00a800f8216003e084800f81de003e0da800f870e003e602800f806a003e0078be6803b000c00ec603003b003400ecbc7003b300c00ec019003b2fb400ec50f003b0f9c00ecb83003b004400ec007003b002400ec013003b12fc00ecbf9003b142400ecb87003b2dd400ecb85003b0c4400ec103003b2fdc00ec445003b0ffc00ec03b003b0ebc00ec0bf003b03dc00ec02d0b81004e2d880138ace004e1828bee80130064004c00100132fb4004c50f0013001c004cdad00130034004cbc70013300c004c471001311cc004c1ed0013432c004c00300132e1c004cb830013180c004d06b001342b4004c5790013141c004cbf900133f8c004c0270013166c004c5290013149c004c4d700133b84004c38700131a84004c6390013147c004c521001312d4004c7ad0013004c004cbeb00133974004cbf700133ec4004c3750013138c004c4d100131364004c46b00131bdc004c26f0013076c004c02500130074004cef900130aac004c5b7001304fc004c86d00130abc004cde100130194004cbef00133c84004c281001300cc004c26d00130a6c004c2610013021c004c6450013399c004c2db00133d5c004c1d900133a0c004c32f0013191c004c28900130864004cef100130cdc004ceeb00133bb4004c63f00130ab4004c63d001318dc004c6510013193c004c64d00130784004c03100130c34004c67d00131674004cfa700130164004c2c700133efc004c63500133f64004cfdd0013170c004c29300130a0c004c1a900131234004c0d900130ea4004c5310013092c004c58900131d9c004cb4b001323e400440278002009e2878027801a009e5e380279806009e00180278c06009e01b80278006009e5f68027800e009e00680279706009e34880278006009e00080278032009e5f680278a1e009e2bc802797f2009e00680279706009e5c3802784de009e0038027804e00be0a9802f863600be2c4802f8dae00be369802f82a200be5c2802f8d4200be448802f8d5e00be421802f90a200be41280e4804f000c013c001004f0064013cbed004f143c013c579004f2fe4013c007004f0044013c00d004f2e1c013cb85004f2e0c013c3e7004f180c013c311004f2fdc013c03b004f00b4013c30517dd00665f68019800e00660018019801a00665c38019970a00665c18019800200665f5801980321a42008c2a900050036006801181d22faa006cbed001b000c006c00d0023001c008c011004f08ec013c2a9004f0f9c013c4d7004f180c013c02f004f0664013c7a5070100465f68011801a004600380118d220046013801180060046000801197da004600880398a1e00e62bc803997f2))) (q (q (ReplayFast.packedGroup 6 0x26601800984e200263c180098d6200262b08009845e00261758009800e0026004800d8bbe0036448800d83a6003602f800d97da00365f7800d90e600365fb800d97d6003624b800d8792003631c800d804a00362d981ac8013000c004cbeb00130b34004c009001b2f4c006c783001b20a41c04009800200260018009887200265f68009800a00265e9800997d600260078009811200265f7800993de00265fb8009856e00261668009807e0026601800984e2002624b80098ac20026117800985d600260038009853a002600680098bbe0026439800980d20026045800982160022006c001001b000c006c005001b10e4006cbeb001b0b34006c03f001b2f4c006c00f001b0bac006c497001b0224006cbef001b27bc006cbf7001b0adc006cc03001b09c4006c29d001b1584006c22f001b12d4006c08b001b042c004c0d100130f24004c5b3002900160018005801e00162218005801e00160a8800597d6001624b800597da0016001800597a6001600380058f060016007800585d6001600c80058e1e001636d80058722001622a80058012001659c80058ece0016002800d83660036384800d81fa0036031800d87020036358800d912200362ef800d8f560036413800d904a003600f800d97ce003600e800d8ae600365fc800d839e00360ee800d887e0036220800d82ea003634c800d864a003617f8bf68013003c004c1510013000c004cbd300132fb4004c00f00130bac004cbeb00130024006c007001b1e0c006c70f001b1b6c006c391001b1154006cb39001b1d9c006c1b3001b1c24006c0fd001b018c006c001001b0e04006c6b1001b0574006c121001b08cc006c891001b21a4006c5df001b019c006c581001b137c006cbf9001b0034009c3eb00272fdc009c65d00270dc4009c62700271894009c6790d31003e001800f801e004e11d8013847e03b2007c01b001f003c009c5fd17fd003e5ff800f8036003e00780138006004e3c1801397da004e003801397a6004e00980238046009e34880278006009e4f7802797ee009e5f580278002009e5f680278a1e009e3c18027800e009e5e98027896a009e3d5802797ce009e02e802784c2009e18280278372009e358802797de009e471802791c2009e19080278542009e31c802780520182011c70f00472fac011c26100471ac4011c8910d41004e5f580138002004e5f68013801e004e28780138036004e00180138f06004e003801397a6004e21c80138046004e15b801393de004e166801397ee004e35880138eb6004e01f801383ce004e47180138642004e5f780139806004e150801384e2004e0138013802600ae2ef802b8f0e00ae448802b80a600ae014802b82da074a013cbef004f0a84013cbed004f12d4013c7ab004f009c015cbe700570054015c78702e5008e5f680238006008e5e98023800e008e3c18023801e008e00c80238036008e59c802397d6008e38780238e12008e03180238366008e3b3802381fa008e00f80238bbe008e448802384c21ac200fcb8b003f10e400fcbeb003f143c00fc003003f1e0c00fcbd3003f12d400fc01f004706e4011c26100470e04011c6b1004701dc011c75b004700fc011c85100472094011c8e300470c84011c0cf00470b2c011c02900472fe4011c78700470fac011c62d004716c4011c37704f9006e5ff801b8036008e00180238c1a008e2f78023807e300a00dcbff00372fac00dc00f0037000c00dcbd30037143c00dc01b004710d4011cbf90047008c015c2b7005727bc015c02b005b0e1c5f3402397d6008e130802397da008e00380238006008e3c180238e1e008e5e980238702008e35880238722008e36d80239122008e3a98023904e223200dc0010037003c00dc50f0037000c00dc01b00472fe4011c023005b27bc016c36917ed00ae5fb802b80ba00ae17a839480472fb4011c0030047001c011c78300472ce4011cbeb00471c3c011c06300471d9c011c00500470984011c00300471e0c011cbed0047001c011cbd300471ac4011c89100470074011c7ab0bbd0076000801d97da0076287801d879e0076001801d807e0076601801d89a2007626c801d97a6007659c801d887200765f5801d97ce00763ca801d804600760dc801d849a007602d801d84a2007605f801d8c6200761c5801d83f201ba00dc00300372f4c00dc7830037003c00dc50f003710e400dcbeb003701cc00dc5d30037006c00ec2b7003b27bc00ec2cd003b2fdc00ec381003b1ac400ec75b003b00fc00ec1e7003b238c00ecc03003b09c400e40278a9e009e07980279892009e5f68027896a009e3d5802797ce009e02e80278c62009e17d80278056009e08b818e804b0f44012cbf7004b0dc4012c3c9004b0c94012c0b9004b0934012c0f9004b013c0dc401d97de007621c801d97da0076003801d80120076414801d808a00762ef801d90e600763b0801d852200760fb801d85e60e6a00dc00f00372fb400dc00300372f4c00dc00700371e0c00dcbeb00371c3c00dc2cd00370e0400dc6b10037224400dc8290bbd006612e8bea801f003c00cc019003717f45ff401980020066007801989820066154801997d6006600b801997ce006600180198f0600665e9801997da00665ff8019892e006600c801b830a006e10f801b803600764f7801d97ee) (ReplayFast.packedGroup 4 0x5c004cbf700133ec4004c0210013034c004cbe700133b84004c7af00131e7c004c2e300132ffc004d0cb001327b4004c00900170fd4005c6f70017076c005c4c300170984005cef900173d5c005c5b700170044005c00f0017300c005c0790017084c005c21d001719ac005c4770017002c6f0400d800a0036000800d9802003600680139796004e6018013898200460008011980200461f3801197da004600380118bd60046048801188c200460078bee801b2ffc006cbeb001b0984006c00d0023025c008c00500230004008cc010023008412b400d80020036600800d98060036006801197de00462b38256801f10e4182400d801a003e3ac800f97fe003e1308bea801b0004006cc01001b0014006c02104ad002660080098bfe00262938460800b0004002c2a91801000e60080038982000e154846080032ffc000cbeb00030994000cbff0003000c000c00f00030004002c2ed000b17bc002c03f180500060028001800200265f58009892e00260018009801e002622083c2800b0004002c0050013000c004cbd300132fb4004c00f00130bac004c007002100160018005801e00162218005800200160018005887200165f68005800a00265e9800997d600260078009811200261668009892e00264f7800997ee002615b8009807e)) (q (ReplayFast.packedGroup 3 0x1c001c00100073004001c0030013003c004cbef0013159c004c03f1805000e00080039802000e1f38002800b2fb4002c001000b3004002c007000b0014004c00900170f9c005cbff001717fc001400988721a42002c009000b20a4002c001000b3004002c257000b002c002c8e1000b0004002cc01000b0014006cbeb001b0084006c6af001b09845ff400b800a002e000800b9802002e601800b89820042004c005001312d4004ce5d00132fac004c00100133004004c3e7001341ac004cbed0013001c004cdad00134374004ce8f00130034004d0ad00130dbc004c603001308e4004c4c10013095c004c0030013) (q (ReplayFast.packedGroup 1 0x4001c26517d5000600080039802000e00180058bfe2ffa001c003000b2ffc002c26117d5000e00080038006001612b8c0080070014001cbed0007) (ReplayFast.packedGroup 0 0x17d200065f580018002000e1308bfe80032fc4000cbff0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000000000000118001001200000000020002000000000210200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000000000000118001001200000000020002000000000210200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000000000000118001001200000000020002000000000210200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 57, 97, 113, 153, 156, 168, 183, 184, 188, 248] 0x100000000000000118001001200000000020002000000000210200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
